"""
Modal Cloud Lean 4 Builder (64 GB RAM / 16 CPUs) for Rule30PrizeKit-private.

Bakes both `elan` + `leanprover/lean4:v4.35.0` AND the pre-compiled `.lake/build`
artifacts of `lean/` directly into the Modal Docker image layer so container runs
start immediately with zero dependency rebuild overhead.

Usage (PowerShell):
  $env:PYTHONUTF8="1"; $env:PYTHONIOENCODING="utf-8"
  & "C:\\Users\\walla\\AppData\\Local\\Programs\\Python\\Python312\\Scripts\\modal.exe" run `
    scratch/subdiag_inversion_20261103_v1/modal_lean_runner.py `
    --target "../scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7Sync29.lean"
"""

from __future__ import annotations

import subprocess
import sys
import time
from pathlib import Path
import modal

_THIS_FILE = Path(__file__).resolve()
REPO_ROOT = _THIS_FILE.parents[2] if len(_THIS_FILE.parents) > 2 else Path("/workspace/Rule30PrizeKit-private")
LEAN_TOOLCHAIN = "leanprover/lean4:v4.35.0"

app = modal.App("rule30-lean4-64gb-builder")

# Pre-baked container image with elan + leanprover/lean4:v4.35.0 AND prebuilt `lean/.lake`
lean_image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("curl", "git", "ca-certificates", "build-essential", "zstd", "rsync")
    .run_commands(
        "curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | "
        f"sh -s -- -y --default-toolchain {LEAN_TOOLCHAIN}",
        "/root/.elan/bin/lean --version",
        "/root/.elan/bin/lake --version",
    )
    .env({"PATH": "/root/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"})
    .add_local_dir(
        str(REPO_ROOT / "lean"),
        remote_path="/workspace/Rule30PrizeKit-private/lean",
        ignore=[".lake", ".git", "__pycache__"],
        copy=True,
    )
    .run_commands(
        "cd /workspace/Rule30PrizeKit-private/lean && "
        "/root/.elan/bin/lake build Ruliology.CellularAutomata.Rule30PeriodTwoSideways"
    )
    .add_local_dir(
        str(REPO_ROOT / "scratch" / "general_period_proof_20261030_v1"),
        remote_path="/workspace/Rule30PrizeKit-private/scratch/general_period_proof_20261030_v1",
        ignore=[".lake", ".git", "__pycache__"],
        copy=True,
    )
    .add_local_dir(
        str(REPO_ROOT / "scratch" / "placeholder_theoretical_branches_20261101_v1"),
        remote_path="/workspace/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1",
        ignore=[".lake", ".git", "__pycache__", "*.db"],
        copy=True,
    )
    .run_commands(
        "cd /workspace/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1 && "
        "/root/.elan/bin/lake build ErrorConnector_Section3_GeneralPeriodAndBlockTree"
    )
    .add_local_dir(
        str(REPO_ROOT / "scratch" / "subdiag_inversion_20261103_v1"),
        remote_path="/workspace/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1",
        ignore=[".lake", ".git", "__pycache__"],
    )
    .add_local_dir(
        str(REPO_ROOT / "scratch" / "slack_horizon_sharpness_20261103_v1"),
        remote_path="/workspace/Rule30PrizeKit-private/scratch/slack_horizon_sharpness_20261103_v1",
        ignore=[".lake", ".git", "__pycache__"],
    )
    .add_local_dir(
        str(REPO_ROOT / "scratch" / "window_shop_hypotheses_20261103_v1"),
        remote_path="/workspace/Rule30PrizeKit-private/scratch/window_shop_hypotheses_20261103_v1",
        ignore=[".lake", ".git", "__pycache__"],
    )
    .add_local_dir(
        str(REPO_ROOT / "scratch" / "sideways_reset_words_20261104_v1"),
        remote_path="/workspace/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1",
        ignore=[".lake", ".git", "__pycache__"],
    )
    .add_local_dir(
        str(REPO_ROOT / "scratch" / "finite_band_trapezoid_sync_20261104_v1"),
        remote_path="/workspace/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1",
        ignore=[".lake", ".git", "__pycache__"],
    )
    .add_local_dir(
        str(REPO_ROOT / "scratch" / "center_wire_and_gate_closure_20261104_v1"),
        remote_path="/workspace/Rule30PrizeKit-private/scratch/center_wire_and_gate_closure_20261104_v1",
        ignore=[".lake", ".git", "__pycache__"],
    )
    .add_local_dir(
        str(REPO_ROOT / "scratch" / "t2_survivor_diagnostics_20261104_v1"),
        remote_path="/workspace/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1",
        ignore=[".lake", ".git", "__pycache__"],
    )
    .add_local_dir(
        str(REPO_ROOT / "scratch" / "center_frequency_and_729_orbit_20261104_v1"),
        remote_path="/workspace/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1",
        ignore=[".lake", ".git", "__pycache__", "*.csv"],
    )
)


@app.function(
    image=lean_image,
    cpu=16.0,
    memory=65536,  # 64 GB RAM
    timeout=300,   # Hard 5-minute ceiling so no runaway job can ever hang on Modal
)
def run_lean_on_modal(
    target: str = "../scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7Sync29.lean",
    memory_mb: int = 65536,
    threads: int = 16,
    timeout_sec: int = 240,
) -> dict:
    import threading

    lean_dir = Path("/workspace/Rule30PrizeKit-private/lean")
    branches_dir = Path("/workspace/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1")
    target_path = (lean_dir / target).resolve()
    header = target_path.read_text(encoding="utf-8", errors="ignore")[:1024] if target_path.exists() else ""
    if "ErrorConnector_" in header or "CorePredicates" in header or "GeneralPeriod_Routes" in header:
        work_dir = str(branches_dir)
        if "import TriangleProved" in header:
            import shutil

            tri_olean = branches_dir / ".lake" / "build" / "lib" / "lean" / "TriangleProved.olean"
            tri_src = Path("/workspace/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/TriangleProved.lean")
            tri_local = branches_dir / "TriangleProved.lean"
            if not tri_olean.exists() and tri_src.exists():
                shutil.copy2(tri_src, tri_local)
                subprocess.run(
                    ["lake", "env", "lean", "-o", str(tri_olean), "TriangleProved.lean"],
                    cwd=work_dir,
                    check=True,
                )
    else:
        work_dir = str(lean_dir)

    t0 = time.time()
    cmd = ["lake", "env", "lean", f"--memory={memory_mb}", f"--threads={threads}", str(target_path)]
    print(f"[Modal Lean] Starting: {' '.join(cmd)} (cwd={work_dir})", flush=True)

    proc = subprocess.Popen(
        cmd,
        cwd=work_dir,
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
            print(f"[Modal Lean] KILLED after {elapsed}s timeout ({timeout_sec}s limit)", flush=True)
            break
        print(f"[Modal Heartbeat] {target_path.name} running... elapsed={elapsed}s", flush=True)
        time.sleep(5.0)

    t_out.join(timeout=5.0)
    t_err.join(timeout=5.0)
    lean_sec = round(time.time() - t0, 2)
    print(f"[Modal Lean] Finished {target_path.name} in {lean_sec}s (exit={proc.returncode})", flush=True)

    return {
        "target": target,
        "exit_code": proc.returncode if proc.returncode is not None else 124,
        "lean_sec": lean_sec,
        "stdout": "".join(out_lines),
        "stderr": "".join(err_lines),
        "cpu_cores": threads,
        "memory_mb": memory_mb,
    }


@app.local_entrypoint()
def main(
    target: str = "../scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7Sync29.lean",
    targets: str = "",
    memory_mb: int = 65536,
    threads: int = 16,
):
    target_list = [t.strip() for t in targets.split(",") if t.strip()] if targets else [target]
    if len(target_list) == 1:
        t = target_list[0]
        print(f"Launching Modal Lean 4 job (64 GB RAM = {memory_mb} MB, {threads} vCPUs) for {t}...", flush=True)
        results = [run_lean_on_modal.remote(target=t, memory_mb=memory_mb, threads=threads)]
    else:
        print(
            f"Launching {len(target_list)} parallel Modal Lean 4 jobs "
            f"({len(target_list)}x 64 GB RAM = {len(target_list) * 64} GB total, "
            f"{len(target_list) * threads} total vCPUs)...",
            flush=True,
        )
        results = list(
            run_lean_on_modal.map(
                target_list,
                kwargs={"memory_mb": memory_mb, "threads": threads},
            )
        )

    any_failed = False
    for res in results:
        print(
            f"=== TARGET: {res['target']} | EXIT:{res['exit_code']} | LEAN_SEC:{res['lean_sec']} "
            f"| RAM:{res['memory_mb']}MB | CPU:{res['cpu_cores']} ===",
            flush=True,
        )
        if res["stdout"]:
            sys.stdout.buffer.write(res["stdout"].encode("utf-8", errors="replace") + b"\n")
        if res["stderr"]:
            sys.stdout.buffer.write(res["stderr"].encode("utf-8", errors="replace") + b"\n")
        sys.stdout.flush()
        if res["exit_code"] != 0:
            any_failed = True
    if any_failed:
        raise SystemExit(1)
