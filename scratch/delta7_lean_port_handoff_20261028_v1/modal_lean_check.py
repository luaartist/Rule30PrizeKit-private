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


def _run_lean_verbose(
    cmd: list[str],
    cwd: str = "/work",
    env: dict | None = None,
    heartbeat_sec: float = 5.0,
    label: str = "lean",
) -> tuple[int, float, int, str, str]:
    """Run a Lean command with live stdout/stderr streaming and periodic
    /proc/<pid> CPU/thread/RSS telemetry heartbeats printed to Modal logs."""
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
def lean_check(
    name: str = "Delta7PortScratch.lean",
    source_text: str | None = None,
    heartbeat_sec: float = 5.0,
) -> dict:
    import hashlib
    from pathlib import Path

    src = Path("/work") / name
    if source_text is not None:
        src.write_text(source_text, encoding="utf-8")
        volume.commit()
    elif not src.exists():
        return {"ok": False, "error": f"{src} not found in volume", "files": sorted(p.name for p in Path('/work').iterdir())}
    lean_bin = "/work/lean-toolchain-v4.35.0/bin/lean"
    if not Path(lean_bin).exists():
        lean_bin = "/root/.elan/bin/lean"
    sha = hashlib.sha256(src.read_bytes()).hexdigest()
    print(
        f"[lean_check:INFO] file={src} bytes={src.stat().st_size} sha256={sha} toolchain={lean_bin}",
        flush=True,
    )
    rc, elapsed, peak_kb, stdout_str, stderr_str = _run_lean_verbose(
        [lean_bin, str(src)],
        cwd="/work",
        heartbeat_sec=heartbeat_sec,
        label=f"lean_check:{name}",
    )
    (Path("/work") / f"{name}.modal.stdout.log").write_text(stdout_str, encoding="utf-8")
    (Path("/work") / f"{name}.modal.stderr.log").write_text(stderr_str, encoding="utf-8")
    (Path("/work") / f"{name}.modal.meta.txt").write_text(
        f"exit={rc} elapsed_s={elapsed:.1f} peak_rss_kb={peak_kb} sha256={sha} toolchain={TOOLCHAIN}\n",
        encoding="utf-8")
    volume.commit()
    return {
        "ok": rc == 0,
        "exit": rc,
        "elapsed_s": round(elapsed, 1),
        "peak_rss_mb": round(peak_kb / 1024, 1),
        "source_sha256": sha,
        "stdout_tail": stdout_str[-3000:],
        "stderr_tail": stderr_str[-3000:],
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
def build_olean(
    name: str = "Delta7PortScratch.lean",
    source_text: str | None = None,
    heartbeat_sec: float = 5.0,
) -> dict:
    """Compile /work/<name> once and store .olean/.ilean build artifacts in
    /work/build/ so later runs can `import` the module for rapid audits.
    Records the source SHA-256 the olean was built from and streams live
    telemetry heartbeats every `heartbeat_sec` seconds."""
    import hashlib
    from pathlib import Path

    src = Path("/work") / name
    if source_text is not None:
        src.write_text(source_text, encoding="utf-8")
        volume.commit()
    elif not src.exists():
        return {"ok": False, "error": f"{src} not found in volume"}
    lean_bin = "/work/lean-toolchain-v4.35.0/bin/lean"
    if not Path(lean_bin).exists():
        lean_bin = "/root/.elan/bin/lean"
    build = Path("/work/build")
    build.mkdir(exist_ok=True)
    module = src.stem
    sha = hashlib.sha256(src.read_bytes()).hexdigest()
    print(
        f"[build_olean:INFO] module={module} file={src} bytes={src.stat().st_size} sha256={sha} toolchain={lean_bin}",
        flush=True,
    )
    rc, elapsed, peak_kb, stdout_str, stderr_str = _run_lean_verbose(
        [lean_bin, "-o", str(build / f"{module}.olean"),
         "-i", str(build / f"{module}.ilean"), str(src)],
        cwd="/work",
        heartbeat_sec=heartbeat_sec,
        label=f"build_olean:{module}",
    )
    (build / f"{module}.source.sha256").write_text(sha + "\n", encoding="utf-8")
    (build / f"{module}.build.stdout.log").write_text(stdout_str, encoding="utf-8")
    (build / f"{module}.build.stderr.log").write_text(stderr_str, encoding="utf-8")
    volume.commit()
    return {"ok": rc == 0, "exit": rc,
            "elapsed_s": round(elapsed, 1),
            "peak_rss_mb": round(peak_kb / 1024, 1),
            "module": module, "source_sha256": sha,
            "stdout_tail": stdout_str[-2000:], "stderr_tail": stderr_str[-2000:]}


@app.function(image=image, volumes={"/work": volume}, timeout=900, cpu=4.0, memory=8192)
def quick_audit(module: str = "Delta7PortScratch") -> dict:
    """Rapid-start check: import the prebuilt olean (no recompile of the big
    file) and re-run the #print axioms audit in seconds."""
    import os
    import re
    from pathlib import Path

    module = Path(module).stem
    lean_bin = "/work/lean-toolchain-v4.35.0/bin/lean"
    if not Path(lean_bin).exists():
        lean_bin = "/root/.elan/bin/lean"
    m = re.search(r"Delta(\d+)", module)
    delta_num = m.group(1) if m else "7"
    audit = Path(f"/work/build/Audit_{module}.lean")
    audit.write_text(
        f"import {module}\n"
        "open WolframRule30CertificateSoundness\n"
        f"#print axioms delta{delta_num}_slice_complete_exclusion\n"
        f"#print axioms delta{delta_num}_branch_a_complete_exclusion\n",
        encoding="utf-8")
    env = dict(os.environ)
    env["LEAN_PATH"] = "/work/build"
    rc, elapsed, peak_kb, stdout_str, stderr_str = _run_lean_verbose(
        [lean_bin, str(audit)],
        cwd="/work/build",
        env=env,
        heartbeat_sec=2.0,
        label=f"quick_audit:{module}",
    )
    return {"ok": rc == 0, "exit": rc,
            "elapsed_s": round(elapsed, 1),
            "peak_rss_mb": round(peak_kb / 1024, 1),
            "module": module,
            "stdout": stdout_str.strip(), "stderr": stderr_str.strip()}


@app.local_entrypoint()
def main(name: str = "Delta7PortScratch.lean", smoke_only: bool = False,
         bootstrap: bool = False, build: bool = False, audit: bool = False,
         heartbeat_sec: float = 5.0):
    from pathlib import Path

    repo_root = Path(__file__).resolve().parents[2]
    local_candidates = [Path(name), repo_root / name, Path(__file__).resolve().parent / name]
    source_text = None
    for cand in local_candidates:
        if cand.is_file():
            source_text = cand.read_text(encoding="utf-8")
            print(f"[local-sync] Uploading {cand} ({len(source_text)} chars) -> /work/{Path(name).name}")
            name = Path(name).name
            break

    if bootstrap:
        print(bootstrap_volume_toolchain.remote())
    elif build:
        print(build_olean.remote(name, source_text=source_text, heartbeat_sec=heartbeat_sec))
    elif audit:
        print(quick_audit.remote(Path(name).stem))
    elif smoke_only:
        print(smoke.remote())
    else:
        print(lean_check.remote(name, source_text=source_text, heartbeat_sec=heartbeat_sec))
