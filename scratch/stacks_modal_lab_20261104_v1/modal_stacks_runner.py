"""
Isolated 64 GB Modal Laboratory Runner for `AxiomMath/Stacks` + `Mathlib`
(`leanprover/lean4:v4.34.0-rc2`).

Key Design:
1. Completely isolated from the fast core-only `Rule30PrizeKit-private` runner (`modal_lean_runner.py`).
2. Clones `AxiomMath/Stacks` and runs `lake exe cache get` directly inside the Modal image layer
   (datacenter network speed, ZERO 62,986-file upload from Windows).
3. Mounts a persistent Modal Volume (`axiommath-stacks-build-vol`) to cache compiled `StacksCore`
   `.olean` artifacts across invocations so incremental probes run in seconds.

Usage (PowerShell):
  $env:PYTHONUTF8="1"; $env:PYTHONIOENCODING="utf-8"; $env:PYTHONUNBUFFERED="1"
  & "C:\\Users\\walla\\AppData\\Local\\Programs\\Python\\Python312\\Scripts\\modal.exe" run `
    Rule30PrizeKit-private/scratch/stacks_modal_lab_20261104_v1/modal_stacks_runner.py `
    --target "Rule30StacksLabSmoke.lean"
"""

from __future__ import annotations

import subprocess
import sys
import time
from pathlib import Path
import modal

_THIS_FILE = Path(__file__).resolve()
LAB_DIR = _THIS_FILE.parent
STACKS_TOOLCHAIN = "leanprover/lean4:v4.34.0-rc2"

app = modal.App("rule30-axiommath-stacks-64gb-lab")

# Persistent volume for incrementally compiled StacksCore / StacksFrontier .olean artifacts
stacks_cache_vol = modal.Volume.from_name("axiommath-stacks-build-vol", create_if_missing=True)

stacks_image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("curl", "git", "ca-certificates", "build-essential", "zstd", "rsync", "lz4")
    .run_commands(
        "curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | "
        f"sh -s -- -y --default-toolchain {STACKS_TOOLCHAIN}",
        "/root/.elan/bin/lean --version",
        "/root/.elan/bin/lake --version",
    )
    .env({"PATH": "/root/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"})
    .run_commands(
        "git clone --depth 1 https://github.com/AxiomMath/Stacks.git /workspace/Stacks",
        "cd /workspace/Stacks && /root/.elan/bin/lake exe cache get",
    )
    .add_local_dir(
        str(LAB_DIR),
        remote_path="/workspace/Stacks/Rule30Probes",
        ignore=["__pycache__", ".lake"],
    )
)


@app.function(
    image=stacks_image,
    cpu=16.0,
    memory=65536,  # 64 GB RAM
    timeout=600,   # Hard 10-minute ceiling with live 5s heartbeat
    volumes={"/cache/stacks_build": stacks_cache_vol},
)
def run_stacks_probe_on_modal(
    target: str = "Rule30StacksLabSmoke.lean",
    build_target: str = "",
    memory_mb: int = 65536,
    threads: int = 16,
    timeout_sec: int = 540,
) -> dict:
    import threading

    stacks_dir = Path("/workspace/Stacks")
    t0 = time.time()

    if build_target:
        cmd = ["lake", "build", build_target]
    else:
        probe_path = (stacks_dir / "Rule30Probes" / target).resolve()
        cmd = ["lake", "env", "lean", f"--memory={memory_mb}", f"--threads={threads}", str(probe_path)]

    print(f"[Modal Stacks Lab] Starting: {' '.join(cmd)} (cwd={stacks_dir})", flush=True)

    proc = subprocess.Popen(
        cmd,
        cwd=str(stacks_dir),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        bufsize=1,
    )

    out_lines: list[str] = []
    err_lines: list[str] = []

    def _reader(stream, sink: list[str], prefix: str) -> None:
        for line in iter(stream.readline, ""):
            sink.append(line)
            print(f"[{prefix}] {line}", end="", flush=True)
        stream.close()

    t_out = threading.Thread(target=_reader, args=(proc.stdout, out_lines, "STDOUT"), daemon=True)
    t_err = threading.Thread(target=_reader, args=(proc.stderr, err_lines, "STDERR"), daemon=True)
    t_out.start()
    t_err.start()

    while proc.poll() is None:
        elapsed = round(time.time() - t0, 1)
        if elapsed > timeout_sec:
            proc.kill()
            print(f"[Modal Stacks Lab] KILLED after {elapsed}s timeout ({timeout_sec}s limit)", flush=True)
            break
        print(f"[Modal Stacks Heartbeat] {build_target or target} running... elapsed={elapsed}s", flush=True)
        time.sleep(5.0)

    t_out.join(timeout=5.0)
    t_err.join(timeout=5.0)
    lean_sec = round(time.time() - t0, 2)
    stacks_cache_vol.commit()
    print(f"[Modal Stacks Lab] Finished in {lean_sec}s (exit={proc.returncode})", flush=True)

    return {
        "target": build_target or target,
        "exit_code": proc.returncode if proc.returncode is not None else 124,
        "lean_sec": lean_sec,
        "stdout": "".join(out_lines),
        "stderr": "".join(err_lines),
    }


@app.local_entrypoint()
def main(
    target: str = "Rule30StacksLabSmoke.lean",
    build_target: str = "",
    memory_mb: int = 65536,
    threads: int = 16,
):
    print(
        f"Launching Isolated Modal Stacks/Mathlib Lab (64 GB RAM = {memory_mb} MB, {threads} vCPUs) "
        f"for {build_target or target}...",
        flush=True,
    )
    res = run_stacks_probe_on_modal.remote(
        target=target,
        build_target=build_target,
        memory_mb=memory_mb,
        threads=threads,
    )
    print(
        f"=== STACKS LAB TARGET: {res['target']} | EXIT:{res['exit_code']} | LEAN_SEC:{res['lean_sec']} ===",
        flush=True,
    )
    if res["stdout"]:
        sys.stdout.buffer.write(res["stdout"].encode("utf-8", errors="replace") + b"\n")
    if res["stderr"]:
        sys.stdout.buffer.write(res["stderr"].encode("utf-8", errors="replace") + b"\n")
    sys.stdout.flush()
    if res["exit_code"] != 0:
        raise SystemExit(1)

