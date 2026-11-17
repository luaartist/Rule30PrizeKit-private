"""Run self-contained cloud Lean 4.35.0 verification on Modal Linux.

Verifies both `Sink1570RenormBridge.lean` and `UAllGaps35.lean` on Modal Linux
against pre-baked `Rule30PrizeKit-private/lean` (`Rule30PeriodTwoSideways` +
`Rule30ZeroBoundary`), checking forbidden tokens and `#print axioms`.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import platform
import re
import subprocess
import threading
import time
from typing import Any, Dict, List

import modal

_THIS_FILE = pathlib.Path(__file__).resolve()
R30_ROOT = (
    _THIS_FILE.parents[3]
    if len(_THIS_FILE.parents) > 3 and (_THIS_FILE.parents[3] / "lean").exists()
    else pathlib.Path("/workspace/Rule30PrizeKit-private")
)

LEAN_TOOLCHAIN = "leanprover/lean4:v4.35.0"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler")

app = modal.App("rule30-sink1570-lean-verify")

lean_rule30_image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("curl", "git", "ca-certificates", "build-essential", "zstd", "rsync")
    .pip_install("numpy>=2.0", "gmpy2")
    .run_commands(
        "curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | "
        f"sh -s -- -y --default-toolchain {LEAN_TOOLCHAIN}",
        "/root/.elan/bin/lean --version",
        "/root/.elan/bin/lake --version",
    )
    .env({"PATH": "/root/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"})
    .add_local_dir(
        str(R30_ROOT / "lean"),
        remote_path="/workspace/Rule30PrizeKit-private/lean",
        ignore=[".lake", ".git", "__pycache__"],
        copy=True,
    )
    .run_commands(
        "cd /workspace/Rule30PrizeKit-private/lean && "
        "/root/.elan/bin/lake build Ruliology.CellularAutomata.Rule30PeriodTwoSideways && "
        "/root/.elan/bin/lake build Ruliology.CellularAutomata.Rule30ZeroBoundary"
    )
)


def _audit_and_run_lean(
    lean_source: str,
    filename: str,
    cwd: str = "/workspace/Rule30PrizeKit-private/lean",
    use_lake: bool = True,
    memory_mb: int = 32768,
    threads: int = 8,
    timeout_sec: int = 200,
) -> Dict[str, Any]:
    work = pathlib.Path("/tmp/lean_verify_work")
    work.mkdir(parents=True, exist_ok=True)
    target = work / filename
    target.write_text(lean_source, encoding="utf-8")
    sha256 = hashlib.sha256(lean_source.encode("utf-8")).hexdigest()

    no_line = re.sub(r"--[^\n]*", "", lean_source)
    no_comments = re.sub(r"/-.*?-/", "", no_line, flags=re.DOTALL)
    forbidden_hits = [tok for tok in FORBIDDEN_TOKENS if re.search(rf"\b{tok}\b", no_comments)]
    custom_axiom_hits = re.findall(r"^\s*axiom\s+(\w+)", no_comments, flags=re.MULTILINE)

    if use_lake:
        cmd = ["/root/.elan/bin/lake", "env", "lean", f"--memory={memory_mb}", f"--threads={threads}", str(target)]
    else:
        cmd = ["/root/.elan/bin/lean", f"--memory={memory_mb}", f"--threads={threads}", str(target)]

    t0 = time.monotonic()
    proc = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, bufsize=1)
    out_lines: List[str] = []
    err_lines: List[str] = []

    def _drain(stream, sink: List[str]) -> None:
        for ln in iter(stream.readline, ""):
            sink.append(ln)
            print(ln, end="", flush=True)
        stream.close()

    t1 = threading.Thread(target=_drain, args=(proc.stdout, out_lines), daemon=True)
    t2 = threading.Thread(target=_drain, args=(proc.stderr, err_lines), daemon=True)
    t1.start()
    t2.start()

    timed_out = False
    while proc.poll() is None:
        if time.monotonic() - t0 > timeout_sec:
            proc.kill()
            timed_out = True
            break
        time.sleep(2.0)
    t1.join(timeout=5.0)
    t2.join(timeout=5.0)
    elapsed = round(time.monotonic() - t0, 2)
    stdout = "".join(out_lines)
    stderr = "".join(err_lines)

    axiom_report: Dict[str, List[str]] = {}
    disallowed_axioms: Dict[str, List[str]] = {}
    for line in stdout.splitlines():
        s = line.strip()
        m_none = re.match(r"^'([^']+)' does not depend on any axioms", s)
        m_dep = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", s)
        if m_none:
            axiom_report[m_none.group(1)] = []
        elif m_dep:
            decl = m_dep.group(1)
            axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
            axiom_report[decl] = axs
            bad = [a for a in axs if a not in ALLOWED_AXIOMS]
            if bad:
                disallowed_axioms[decl] = bad

    exit_code = 124 if timed_out else (proc.returncode if proc.returncode is not None else 1)
    passed = (
        (exit_code == 0)
        and (not forbidden_hits)
        and (not custom_axiom_hits)
        and (not disallowed_axioms)
    )
    return {
        "filename": filename,
        "sha256": sha256,
        "use_lake": use_lake,
        "cwd": cwd,
        "referee_passed": passed,
        "exit_code": exit_code,
        "timed_out": timed_out,
        "elapsed_seconds": elapsed,
        "forbidden_tokens_found": forbidden_hits,
        "custom_axioms_found": custom_axiom_hits,
        "declarations_axiom_audit": axiom_report,
        "disallowed_axioms": disallowed_axioms,
        "stdout": stdout,
        "stderr": stderr,
    }


@app.function(
    image=lean_rule30_image,
    cpu=8.0,
    memory=32768,
    timeout=240,
    retries=0,
)
def verify_sink1570_remote(files: dict[str, str]) -> dict:
    lean_ver = subprocess.run(
        ["/root/.elan/bin/lean", "--version"], capture_output=True, text=True, check=False
    ).stdout.strip()
    plat = platform.platform()
    results = {}
    all_passed = True
    for fname, src in files.items():
        res = _audit_and_run_lean(
            lean_source=src,
            filename=fname,
            cwd="/workspace/Rule30PrizeKit-private/lean",
            use_lake=True,
            memory_mb=32768,
            threads=8,
            timeout_sec=200,
        )
        results[fname] = res
        if not res["referee_passed"]:
            all_passed = False
    return {
        "lean_version": lean_ver,
        "platform": plat,
        "all_passed": all_passed,
        "results": results,
    }


@app.local_entrypoint()
def main() -> None:
    here = pathlib.Path(__file__).resolve().parent
    targets = {
        "Sink1570RenormBridge.lean": here / "Sink1570RenormBridge.lean",
        "UAllGaps35.lean": here.parent / "D_gap_law_local" / "UAllGaps35.lean",
    }
    files = {name: p.read_text(encoding="utf-8") for name, p in targets.items()}
    res = verify_sink1570_remote.remote(files)
    out_json = here / "modal_lean_verify.json"
    out_json.write_text(json.dumps(res, indent=2), encoding="utf-8")

    summary = {
        "lean_version": res.get("lean_version"),
        "platform": res.get("platform"),
        "all_passed": res.get("all_passed"),
        "results": {
            name: {
                k: r.get(k)
                for k in (
                    "sha256",
                    "referee_passed",
                    "exit_code",
                    "timed_out",
                    "elapsed_seconds",
                    "forbidden_tokens_found",
                    "custom_axioms_found",
                    "disallowed_axioms",
                    "declarations_axiom_audit",
                )
            }
            for name, r in res.get("results", {}).items()
        },
    }
    print(json.dumps(summary, indent=2))
    if not res.get("all_passed"):
        for name, r in res.get("results", {}).items():
            if not r.get("referee_passed"):
                print(f"STDERR ({name}):\n", r.get("stderr", ""))
        raise SystemExit(1)
