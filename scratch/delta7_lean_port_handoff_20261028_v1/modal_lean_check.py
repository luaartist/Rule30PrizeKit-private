#!/usr/bin/env python3
"""Modal Lean checker for the Delta=7 port (scratch-only work product).

Purpose: have a Modal image with the exact Lean toolchain
(leanprover/lean4:v4.35.0, matching local `lake env lean`) and a persistent
volume (`rule30-lean-work`) on hand, so heavy kernel checks can run remotely
without setup delay. Upload a .lean file to the volume, then run lean_check.

Usage:
  modal volume create rule30-lean-work            (once)
  modal volume put rule30-lean-work Delta7PortScratch.lean /Delta7PortScratch.lean
  modal run modal_lean_check.py --name Delta7PortScratch.lean
  modal volume get rule30-lean-work /Delta7PortScratch.lean.modal.stdout.log -

Notes: heartbeats are deterministic -- Modal does NOT raise the local
maxHeartbeats limit; it only changes wall-clock/memory headroom. No file here
proves anything by itself; the local scratch compile remains the record.
"""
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
def lean_check(name: str = "Delta7PortScratch.lean") -> dict:
    import resource
    import subprocess
    import time
    from pathlib import Path

    src = Path("/work") / name
    if not src.exists():
        return {"ok": False, "error": f"{src} not found in volume", "files": sorted(p.name for p in Path('/work').iterdir())}
    lean_bin = "/work/lean-toolchain-v4.35.0/bin/lean"
    if not Path(lean_bin).exists():
        lean_bin = "/root/.elan/bin/lean"
    start = time.time()
    proc = subprocess.run(
        [lean_bin, str(src)],
        capture_output=True, text=True, cwd="/work",
    )
    elapsed = time.time() - start
    peak_kb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    (Path("/work") / f"{name}.modal.stdout.log").write_text(proc.stdout, encoding="utf-8")
    (Path("/work") / f"{name}.modal.stderr.log").write_text(proc.stderr, encoding="utf-8")
    (Path("/work") / f"{name}.modal.meta.txt").write_text(
        f"exit={proc.returncode} elapsed_s={elapsed:.1f} peak_rss_kb={peak_kb} toolchain={TOOLCHAIN}\n",
        encoding="utf-8")
    volume.commit()
    return {
        "ok": proc.returncode == 0,
        "exit": proc.returncode,
        "elapsed_s": round(elapsed, 1),
        "peak_rss_mb": round(peak_kb / 1024, 1),
        "stdout_tail": proc.stdout[-3000:],
        "stderr_tail": proc.stderr[-3000:],
    }


@app.function(image=image, volumes={"/work": volume}, timeout=600, cpu=2.0, memory=4096)
def smoke() -> dict:
    import subprocess
    from pathlib import Path

    ver = subprocess.run(["/root/.elan/bin/lean", "--version"], capture_output=True, text=True)
    Path("/work/smoke.lean").write_text(
        "theorem smoke_arith : 2 + 2 = 4 := rfl\n#eval (40 + 2 : Nat)\n#print axioms smoke_arith\n",
        encoding="utf-8")
    volume.commit()
    chk = subprocess.run(["/root/.elan/bin/lean", "/work/smoke.lean"], capture_output=True, text=True)
    return {"version": ver.stdout.strip(), "smoke_exit": chk.returncode,
            "smoke_stdout": chk.stdout.strip(), "smoke_stderr": chk.stderr.strip()}


@app.function(image=image, volumes={"/work": volume}, timeout=1800, cpu=4.0, memory=8192)
def bootstrap_volume_toolchain() -> dict:
    """Copy the prebuilt Linux Lean toolchain from the image into the volume
    once, server-side, so the volume itself carries a ready Lean base at
    /work/lean-toolchain-v4.35.0/bin/lean (no reinstall on later runs)."""
    import shutil
    import subprocess
    from pathlib import Path

    dst = Path("/work/lean-toolchain-v4.35.0")
    if (dst / "bin" / "lean").exists():
        ver = subprocess.run([str(dst / "bin" / "lean"), "--version"],
                             capture_output=True, text=True)
        return {"status": "already present", "version": ver.stdout.strip()}
    srcs = sorted(Path("/root/.elan/toolchains").glob("*4.35.0*"))
    if not srcs:
        return {"status": "error", "error": "toolchain dir not found in image"}
    src = srcs[0]
    shutil.copytree(src, dst)
    volume.commit()
    ver = subprocess.run([str(dst / "bin" / "lean"), "--version"],
                         capture_output=True, text=True)
    total = sum(p.stat().st_size for p in dst.rglob("*") if p.is_file())
    return {"status": "copied", "from": str(src), "to": str(dst),
            "size_mb": round(total / 1e6, 1), "version": ver.stdout.strip()}


@app.function(image=image, volumes={"/work": volume}, timeout=3600, cpu=8.0, memory=16384)
def build_olean(name: str = "Delta7PortScratch.lean") -> dict:
    """Compile /work/<name> once and store .olean/.ilean build artifacts in
    /work/build/ so later runs can `import` the module for rapid audits.
    Records the source SHA-256 the olean was built from."""
    import hashlib
    import resource
    import subprocess
    import time
    from pathlib import Path

    src = Path("/work") / name
    if not src.exists():
        return {"ok": False, "error": f"{src} not found in volume"}
    lean_bin = "/work/lean-toolchain-v4.35.0/bin/lean"
    if not Path(lean_bin).exists():
        lean_bin = "/root/.elan/bin/lean"
    build = Path("/work/build")
    build.mkdir(exist_ok=True)
    module = src.stem
    sha = hashlib.sha256(src.read_bytes()).hexdigest()
    start = time.time()
    proc = subprocess.run(
        [lean_bin, "-o", str(build / f"{module}.olean"),
         "-i", str(build / f"{module}.ilean"), str(src)],
        capture_output=True, text=True, cwd="/work")
    elapsed = time.time() - start
    (build / f"{module}.source.sha256").write_text(sha + "\n", encoding="utf-8")
    (build / f"{module}.build.stdout.log").write_text(proc.stdout, encoding="utf-8")
    (build / f"{module}.build.stderr.log").write_text(proc.stderr, encoding="utf-8")
    volume.commit()
    return {"ok": proc.returncode == 0, "exit": proc.returncode,
            "elapsed_s": round(elapsed, 1),
            "peak_rss_mb": round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024, 1),
            "module": module, "source_sha256": sha,
            "stdout_tail": proc.stdout[-2000:], "stderr_tail": proc.stderr[-2000:]}


@app.function(image=image, volumes={"/work": volume}, timeout=900, cpu=4.0, memory=8192)
def quick_audit(module: str = "Delta7PortScratch") -> dict:
    """Rapid-start check: import the prebuilt olean (no recompile of the big
    file) and re-run the #print axioms audit in seconds."""
    import os
    import subprocess
    import time
    from pathlib import Path

    lean_bin = "/work/lean-toolchain-v4.35.0/bin/lean"
    if not Path(lean_bin).exists():
        lean_bin = "/root/.elan/bin/lean"
    audit = Path("/work/build/Audit.lean")
    audit.write_text(
        f"import {module}\n"
        "open WolframRule30CertificateSoundness\n"
        "#print axioms delta7_slice_complete_exclusion\n"
        "#print axioms delta7_branch_a_complete_exclusion\n"
        "#print axioms delta7_forestF_sem_valid\n"
        "#print axioms delta7_forestT_sem_valid\n",
        encoding="utf-8")
    env = dict(os.environ)
    env["LEAN_PATH"] = "/work/build"
    start = time.time()
    proc = subprocess.run([lean_bin, str(audit)], capture_output=True, text=True,
                          cwd="/work/build", env=env)
    return {"ok": proc.returncode == 0, "exit": proc.returncode,
            "elapsed_s": round(time.time() - start, 1),
            "stdout": proc.stdout.strip(), "stderr": proc.stderr.strip()}


@app.local_entrypoint()
def main(name: str = "Delta7PortScratch.lean", smoke_only: bool = False,
         bootstrap: bool = False, build: bool = False, audit: bool = False):
    if bootstrap:
        print(bootstrap_volume_toolchain.remote())
    elif build:
        print(build_olean.remote(name))
    elif audit:
        print(quick_audit.remote())
    elif smoke_only:
        print(smoke.remote())
    else:
        print(lean_check.remote(name))
