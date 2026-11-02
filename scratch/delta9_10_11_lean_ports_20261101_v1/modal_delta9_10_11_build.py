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


def _run_lean_verbose(
    cmd: list[str],
    cwd: str = "/work",
    env: dict | None = None,
    heartbeat_sec: float = 5.0,
    label: str = "lean",
) -> tuple[int, float, int, str, str]:
    import resource
    import subprocess
    import threading
    import time
    from pathlib import Path

    print(f"[{label}:START] cmd={' '.join(cmd)} cwd={cwd}", flush=True)
    start = time.time()
    proc = subprocess.Popen(
        cmd,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        bufsize=1,
    )
    stdout_lines: list[str] = []
    stderr_lines: list[str] = []

    def _reader(pipe, sink: list[str], stream_tag: str):
        try:
            for line in iter(pipe.readline, ""):
                sink.append(line)
                print(f"[{label}:{stream_tag}] {line.rstrip()}", flush=True)
        finally:
            pipe.close()

    t_out = threading.Thread(target=_reader, args=(proc.stdout, stdout_lines, "OUT"), daemon=True)
    t_err = threading.Thread(target=_reader, args=(proc.stderr, stderr_lines, "ERR"), daemon=True)
    t_out.start()
    t_err.start()

    last_cpu_ticks: int | None = None
    last_check_time: float = start

    while proc.poll() is None:
        time.sleep(heartbeat_sec)
        if proc.poll() is not None:
            break
        now = time.time()
        elapsed = now - start
        dt = max(now - last_check_time, 1e-3)
        try:
            stat_parts = Path(f"/proc/{proc.pid}/stat").read_text().split()
            utime_ticks = int(stat_parts[13])
            stime_ticks = int(stat_parts[14])
            total_ticks = utime_ticks + stime_ticks
            status_map = {}
            for sline in Path(f"/proc/{proc.pid}/status").read_text().splitlines():
                if ":" in sline:
                    k, v = sline.split(":", 1)
                    status_map[k.strip()] = v.strip()
            cores_active = (
                (total_ticks - last_cpu_ticks) / 100.0 / dt
                if last_cpu_ticks is not None
                else (total_ticks / 100.0 / max(elapsed, 1e-3))
            )
            last_cpu_ticks = total_ticks
            last_check_time = now
            print(
                f"[{label}:HEARTBEAT +{elapsed:6.1f}s] pid={proc.pid} "
                f"state={status_map.get('State', '?')} "
                f"threads={status_map.get('Threads', '?')} "
                f"active_cores={cores_active:.2f} "
                f"cpu_user={utime_ticks / 100.0:.1f}s "
                f"cpu_sys={stime_ticks / 100.0:.1f}s "
                f"rss={status_map.get('VmRSS', '?')}",
                flush=True,
            )
        except Exception as exc:
            print(f"[{label}:HEARTBEAT +{elapsed:6.1f}s] pid={proc.pid} running ({exc})", flush=True)

    rc = proc.wait()
    t_out.join(timeout=5.0)
    t_err.join(timeout=5.0)
    elapsed = time.time() - start
    peak_kb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    stdout_str = "".join(stdout_lines)
    stderr_str = "".join(stderr_lines)
    print(
        f"[{label}:DONE] exit={rc} elapsed={elapsed:.1f}s peak_rss={peak_kb / 1024.0:.1f}MB",
        flush=True,
    )
    return rc, elapsed, peak_kb, stdout_str, stderr_str


@app.function(image=image, volumes={"/work": volume}, timeout=3600, cpu=8.0, memory=16384)
def upload_and_build_olean(name: str, content: str, heartbeat_sec: float = 5.0) -> dict:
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
    print(
        f"[upload_and_build_olean:INFO] module={module} bytes={len(content)} sha256={sha}",
        flush=True,
    )

    rc, elapsed, peak_kb, stdout_str, stderr_str = _run_lean_verbose(
        [
            lean_bin,
            "-o",
            str(build / f"{module}.olean"),
            "-i",
            str(build / f"{module}.ilean"),
            str(src),
        ],
        cwd="/work",
        heartbeat_sec=heartbeat_sec,
        label=f"build_olean:{module}",
    )

    (build / f"{module}.source.sha256").write_text(sha + "\n", encoding="utf-8")
    (build / f"{module}.build.stdout.log").write_text(stdout_str, encoding="utf-8")
    (build / f"{module}.build.stderr.log").write_text(stderr_str, encoding="utf-8")
    (Path("/work") / f"{name}.modal.stdout.log").write_text(stdout_str, encoding="utf-8")
    (Path("/work") / f"{name}.modal.stderr.log").write_text(stderr_str, encoding="utf-8")
    volume.commit()

    return {
        "name": name,
        "module": module,
        "ok": rc == 0,
        "exit": rc,
        "elapsed_s": round(elapsed, 1),
        "peak_rss_mb": round(peak_kb / 1024, 1),
        "source_sha256": sha,
        "stdout": stdout_str,
        "stderr": stderr_str,
    }


@app.function(image=image, volumes={"/work": volume}, timeout=600, cpu=4.0, memory=8192)
def quick_audit_all() -> dict:
    import os
    import time
    from pathlib import Path

    volume.reload()
    lean_bin = "/work/lean-toolchain-v4.35.0/bin/lean"
    if not Path(lean_bin).exists():
        lean_bin = "/root/.elan/bin/lean"

    env = dict(os.environ)
    env["LEAN_PATH"] = "/work/build"
    slices = [
        ("Rule30DeltaSliceCertificateChecker", "delta5"),
        ("Rule30Delta7SliceCertificateChecker", "delta7"),
        ("Rule30Delta8SliceCertificateChecker", "delta8"),
        ("Rule30Delta9SliceCertificateChecker", "delta9"),
        ("Rule30Delta10SliceCertificateChecker", "delta10"),
        ("Rule30Delta11SliceCertificateChecker", "delta11"),
    ]
    start = time.time()
    all_ok = True
    stdout_blocks = []
    stderr_blocks = []
    for module, prefix in slices:
        olean_path = Path(f"/work/build/{module}.olean")
        if not olean_path.exists():
            stdout_blocks.append(f"=== {module}: MISSING {olean_path} ===")
            continue
        audit = Path(f"/work/build/Audit_{module}.lean")
        audit.write_text(
            f"import {module}\n"
            "open WolframRule30CertificateSoundness\n"
            f"#print axioms {prefix}_slice_complete_exclusion\n"
            f"#print axioms {prefix}_branch_a_complete_exclusion\n",
            encoding="utf-8",
        )
        rc, el, _rss, out_s, err_s = _run_lean_verbose(
            [lean_bin, str(audit)],
            cwd="/work/build",
            env=env,
            heartbeat_sec=2.0,
            label=f"audit:{module}",
        )
        if rc != 0:
            all_ok = False
        stdout_blocks.append(f"=== {module} ({el:.2f}s, exit={rc}) ===\n{out_s.strip()}")
        if err_s.strip():
            stderr_blocks.append(f"=== {module} STDERR ===\n{err_s.strip()}")

    return {
        "ok": all_ok,
        "exit": 0 if all_ok else 1,
        "elapsed_s": round(time.time() - start, 2),
        "stdout": "\n".join(stdout_blocks),
        "stderr": "\n".join(stderr_blocks),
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
