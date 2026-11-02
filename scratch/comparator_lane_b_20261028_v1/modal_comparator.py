#!/usr/bin/env python3
"""Real comparator on Modal for Lane B (R30-LN-210 / R30-VM-050).

Comparator merged into Lean core at v4.35.0 as `lake comparator` / `lake check`
(github.com/leanprover/comparator README, deprecation notice) — and our frozen
toolchain is exactly leanprover/lean4:v4.35.0. This app probes what the core
toolchain ships, builds the wrapper project on the volume, and runs the real
comparator per challenge config. Prior comparator-STYLE results stand as
partial evidence and are never relabeled; comparator_run becomes true only if
the real comparator exits 0.
"""
import modal

VOLUME_NAME = "rule30-lean-work"
TOOLCHAIN = "leanprover/lean4:v4.35.0"

app = modal.App("rule30-lean-comparator")

image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("curl", "git", "ca-certificates", "build-essential", "libgmp-dev",
                 "bubblewrap")
    .run_commands(
        "curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none",
        f"/root/.elan/bin/elan toolchain install {TOOLCHAIN}",
        f"/root/.elan/bin/elan default {TOOLCHAIN}",
        "/root/.elan/bin/lean --version",
    )
    .env({"PATH": "/root/.elan/bin:/usr/local/bin:/usr/bin:/bin"})
)

volume = modal.Volume.from_name(VOLUME_NAME, create_if_missing=True)
PROJECT = "/work/comparator-project"


def _run(cmd: str, cwd: str = PROJECT, timeout_s: int = 3500) -> dict:
    import resource
    import subprocess
    import time

    start = time.time()
    proc = subprocess.run(cmd, shell=True, capture_output=True, text=True,
                          cwd=cwd, timeout=timeout_s, executable="/bin/bash")
    return {"exit": proc.returncode, "ok": proc.returncode == 0,
            "elapsed_s": round(time.time() - start, 1),
            "peak_rss_mb": round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024, 1),
            "stdout": proc.stdout[-6000:], "stderr": proc.stderr[-4000:]}


@app.function(image=image, volumes={"/work": volume}, timeout=900, cpu=2.0, memory=4096)
def probe() -> dict:
    out = _run(
        "lean --version; lake --version; echo ---LAKE-HELP---; lake --help 2>&1 | head -40; "
        "echo ---COMPARATOR-HELP---; (lake comparator --help 2>&1 | head -60) || true; "
        "echo ---CHECK-HELP---; (lake check --help 2>&1 | head -40) || true; "
        "echo ---WHICH---; which comparator lean4export landrun nanoda_bin || true; "
        "echo ---TOOLCHAIN-BIN---; ls /root/.elan/toolchains/*/bin/ 2>/dev/null; "
        "echo ---VOLUME---; ls /work/ | head; ls /work/comparator-project 2>/dev/null || true",
        cwd="/work")
    return out


@app.function(image=image, volumes={"/work": volume}, timeout=3600, cpu=8.0, memory=16384)
def setup_project() -> dict:
    import tarfile
    from pathlib import Path

    tar_path = Path("/work/comparator-project.tar.gz")
    if not tar_path.exists():
        return {"ok": False, "exit": -1, "stdout": "", "stderr": "tarball missing on volume"}
    if Path(PROJECT).exists():
        _run("rm -rf /work/comparator-project", cwd="/work")
    with tarfile.open(tar_path) as tar:
        tar.extractall("/work")
    volume.commit()
    build = _run("lake build 2>&1 | tail -30", cwd=PROJECT)
    build["files"] = _run("ls -R . | head -40", cwd=PROJECT)["stdout"]
    volume.commit()
    return build


@app.function(image=image, volumes={"/work": volume}, timeout=3600, cpu=8.0, memory=16384)
def run_comparator(config: str, how: str = "sandbox") -> dict:
    flags = {"sandbox": "",
             "nosandbox": " --inadvisably-no-sandbox",
             "paranoid": " --paranoid",
             "paranoid-nosandbox": " --paranoid --inadvisably-no-sandbox"}[how]
    # pipefail: do not let `| tail` mask the comparator exit code.
    # XDG_RUNTIME_DIR: bwrap fails on Modal's read-only /run/user otherwise.
    res = _run("set -o pipefail; export XDG_RUNTIME_DIR=/tmp/xdg-runtime; "
               "mkdir -p $XDG_RUNTIME_DIR; "
               f"lake comparator --config ComparatorChallenges/{config}{flags} 2>&1 | tail -40",
               cwd=PROJECT)
    res["config"] = config
    res["how"] = how
    return res


@app.local_entrypoint()
def main(mode: str = "probe", config: str = "Delta5BranchA.json",
         how: str = "sandbox"):
    if mode == "probe":
        print(probe.remote())
    elif mode == "setup":
        print(setup_project.remote())
    elif mode == "run":
        print(run_comparator.remote(config, how))
    elif mode == "runall":
        calls = [run_comparator.spawn(f"Delta{d}BranchA.json", how)
                 for d in ("5", "7", "8", "9", "10", "11")]
        for c in calls:
            print(c.get())
