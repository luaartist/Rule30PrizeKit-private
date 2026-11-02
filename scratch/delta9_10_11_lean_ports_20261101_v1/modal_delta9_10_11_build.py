#!/usr/bin/env python3
"""
Parallel Modal builder & olean cacher for Delta = 8, 9, 10, 11 Lean 4 checkers.
Uses the prebuilt Lean v4.35.0 toolchain on volume `rule30-lean-work`
(`/work/lean-toolchain-v4.35.0/bin/lean`) and stores `.olean`, `.ilean`,
`.source.sha256`, and `.build.stdout.log` in `/work/build/` for instant
subsequent `import` and `#print axioms` audits.
"""
import hashlib
from pathlib import Path
import modal

VOLUME_NAME = "rule30-lean-work"
TOOLCHAIN = "leanprover/lean4:v4.35.0"

app = modal.App("rule30-lean-check")

image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("curl", "git", "ca-certificates", "build-essential", "libgmp-dev")
    .run_commands(
        "curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none",
        f"/root/.elan/bin/elan toolchain install {TOOLCHAIN}",
        f"/root/.elan/bin/elan default {TOOLCHAIN}",
        "/root/.elan/bin/lean --version",
    )
    .env({"PATH": "/root/.elan/bin:/usr/local/bin:/usr/bin:/bin"})
)

volume = modal.Volume.from_name(VOLUME_NAME, create_if_missing=True)


@app.function(image=image, volumes={"/work": volume}, timeout=3600, cpu=8.0, memory=16384)
def upload_and_build_olean(name: str, content: str) -> dict:
    import resource
    import subprocess
    import time
    from pathlib import Path

    volume.reload()
    src = Path("/work") / name
    src.write_text(content, encoding="utf-8")

    lean_bin = "/work/lean-toolchain-v4.35.0/bin/lean"
    if not Path(lean_bin).exists():
        lean_bin = "/root/.elan/bin/lean"

    build = Path("/work/build")
    build.mkdir(exist_ok=True)
    module = src.stem
    sha = hashlib.sha256(content.encode("utf-8")).hexdigest()

    start = time.time()
    proc = subprocess.run(
        [
            lean_bin,
            "-o",
            str(build / f"{module}.olean"),
            "-i",
            str(build / f"{module}.ilean"),
            str(src),
        ],
        capture_output=True,
        text=True,
        cwd="/work",
    )
    elapsed = time.time() - start
    peak_kb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss

    (build / f"{module}.source.sha256").write_text(sha + "\n", encoding="utf-8")
    (build / f"{module}.build.stdout.log").write_text(proc.stdout, encoding="utf-8")
    (build / f"{module}.build.stderr.log").write_text(proc.stderr, encoding="utf-8")
    (Path("/work") / f"{name}.modal.stdout.log").write_text(proc.stdout, encoding="utf-8")
    (Path("/work") / f"{name}.modal.stderr.log").write_text(proc.stderr, encoding="utf-8")
    volume.commit()

    return {
        "name": name,
        "module": module,
        "ok": proc.returncode == 0,
        "exit": proc.returncode,
        "elapsed_s": round(elapsed, 1),
        "peak_rss_mb": round(peak_kb / 1024, 1),
        "source_sha256": sha,
        "stdout": proc.stdout,
        "stderr": proc.stderr,
    }


@app.function(image=image, volumes={"/work": volume}, timeout=600, cpu=4.0, memory=8192)
def quick_audit_all() -> dict:
    import os
    import subprocess
    import time
    from pathlib import Path

    volume.reload()
    lean_bin = "/work/lean-toolchain-v4.35.0/bin/lean"
    if not Path(lean_bin).exists():
        lean_bin = "/root/.elan/bin/lean"

    audit = Path("/work/build/AuditAllSlices.lean")
    audit.write_text(
        "import Rule30DeltaSliceCertificateChecker\n"
        "import Rule30Delta7SliceCertificateChecker\n"
        "import Rule30Delta8SliceCertificateChecker\n"
        "import Rule30Delta9SliceCertificateChecker\n"
        "import Rule30Delta10SliceCertificateChecker\n"
        "import Rule30Delta11SliceCertificateChecker\n"
        "open WolframRule30CertificateSoundness\n"
        "#print axioms delta5_slice_complete_exclusion\n"
        "#print axioms delta7_slice_complete_exclusion\n"
        "#print axioms delta8_slice_complete_exclusion\n"
        "#print axioms delta9_slice_complete_exclusion\n"
        "#print axioms delta10_slice_complete_exclusion\n"
        "#print axioms delta11_slice_complete_exclusion\n",
        encoding="utf-8",
    )
    env = dict(os.environ)
    env["LEAN_PATH"] = "/work/build"
    start = time.time()
    proc = subprocess.run(
        [lean_bin, str(audit)],
        capture_output=True,
        text=True,
        cwd="/work/build",
        env=env,
    )
    return {
        "ok": proc.returncode == 0,
        "exit": proc.returncode,
        "elapsed_s": round(time.time() - start, 2),
        "stdout": proc.stdout.strip(),
        "stderr": proc.stderr.strip(),
    }


@app.local_entrypoint()
def main(audit_only: bool = False):
    here = Path(__file__).resolve().parent
    repo = here.parent.parent
    if audit_only:
        res = quick_audit_all.remote()
        print(res)
        return

    targets = [
        ("Rule30Delta8SliceCertificateChecker.lean", repo / "Rule30Delta8SliceCertificateChecker.lean"),
        ("Rule30Delta9SliceCertificateChecker.lean", here / "Rule30Delta9SliceCertificateChecker.lean"),
        ("Rule30Delta10SliceCertificateChecker.lean", here / "Rule30Delta10SliceCertificateChecker.lean"),
        ("Rule30Delta11SliceCertificateChecker.lean", here / "Rule30Delta11SliceCertificateChecker.lean"),
    ]
    calls = []
    for name, path in targets:
        content = path.read_text(encoding="utf-8")
        print(f"Spawning Modal build_olean for {name} ({len(content.splitlines())} lines)...")
        calls.append((name, upload_and_build_olean.spawn(name, content)))

    for name, call in calls:
        res = call.get()
        print(f"=== {name}: ok={res['ok']} exit={res['exit']} elapsed={res['elapsed_s']}s rss={res['peak_rss_mb']}MB ===")
        print(res["stdout"])
        if res["stderr"]:
            print("STDERR:", res["stderr"])

    print("=== Running instant quick_audit_all across prebuilt .olean files (Delta = 5, 7, 8, 9, 10, 11) ===")
    audit_res = quick_audit_all.remote()
    print(f"quick_audit_all: ok={audit_res['ok']} elapsed={audit_res['elapsed_s']}s")
    print(audit_res["stdout"])
    if audit_res["stderr"]:
        print("AUDIT STDERR:", audit_res["stderr"])
