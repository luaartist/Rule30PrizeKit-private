#!/usr/bin/env python3
"""Rule 30 Lean + Comparator verification platform (Modal).

Not a toy wrapper: a reproducible, auditable pipeline.

  image      Lean toolchain pinned to the project's lean-toolchain, bubblewrap,
             and the project baked in and `lake build`-ed as a cached layer
             (so the manifest comparator needs exists and builds are warm).
  verify     per-module: lake build + `#print axioms` audit against the permitted set.
  comparator real `lake comparator` per challenge config. Modes:
               auto     sandbox first, explicit fallback to --inadvisably-no-sandbox
                        ONLY if the sandbox is unavailable (never on a proof failure)
               sandbox | paranoid | nosandbox | paranoid-nosandbox
             `paranoid` also runs every bundled external kernel
             (leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron).
             Comparator always runs on a FRESH copy with .lake stripped, as the
             comparator README requires.
  controls   negative controls that MUST be rejected, otherwise a pass means
             nothing: sorry-as-solution, empty permitted-axiom list, wrong
             theorem name.
  report     every run is hashed (inputs, toolchain, mode, exit code, axioms),
             persisted to a Volume, and rendered to JSON + Markdown.
  web        proxy-auth-protected endpoint serving the latest report.

Verdict vocabulary (nothing is relabeled):
  COMPARATOR_PASS_SANDBOXED     exit 0, bubblewrap sandbox active
  COMPARATOR_PASS_UNSANDBOXED   exit 0, sandbox unavailable -> weaker isolation
  COMPARATOR_FAIL               nonzero exit and the sandbox was not the cause
  SANDBOX_UNAVAILABLE           bwrap could not start (environment, not proof)

Usage (from this directory, PYTHONUTF8=1 on Windows):
  modal run rule30_platform.py --mode probe
  modal run rule30_platform.py --mode verify
  modal run rule30_platform.py --mode comparator --config Delta5BranchA.json
  modal run rule30_platform.py --mode matrix            # full matrix + controls
  modal run rule30_platform.py --mode matrix --paranoid true
  modal deploy rule30_platform.py                       # serves /report
"""
from __future__ import annotations

import modal

APP_NAME = "rule30-verify-platform"
RESULTS_VOLUME = "rule30-platform-results"
PROJECT_REMOTE = "/opt/rule30/project"
RESULTS = "/results"
PERMITTED = ["propext", "Quot.sound", "Classical.choice"]
SANDBOX_MARKERS = ("bwrap", "bubblewrap", "namespace", "Operation not permitted",
                   "Permission denied", "setting up uid map", "clone")

app = modal.App(APP_NAME)
results_vol = modal.Volume.from_name(RESULTS_VOLUME, create_if_missing=True)

image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("curl", "git", "ca-certificates", "build-essential", "libgmp-dev",
                 "bubblewrap", "ripgrep")
    .pip_install("fastapi[standard]")
    .env({"PATH": "/root/.elan/bin:/usr/local/bin:/usr/bin:/bin", "PYTHONUTF8": "1"})
    .run_commands(
        "curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh"
        " -sSf | sh -s -- -y --default-toolchain none")
)

if modal.is_local():
    from pathlib import Path

    _PROJ = Path(__file__).resolve().parent / "comparator-project"
    image = (
        image.add_local_dir(
            str(_PROJ), PROJECT_REMOTE, copy=True,
            ignore=["**/.lake/**", "**/build/**", "**/__pycache__/**"])
        # toolchain comes from the project's own lean-toolchain: single source of truth
        .run_commands(
            f"cd {PROJECT_REMOTE} && TC=$(tr -d '\\r\\n' < lean-toolchain)"
            f" && elan toolchain install \"$TC\" && elan default \"$TC\" && lean --version",
            f"cd {PROJECT_REMOTE} && lake build 2>&1 | tail -15",
        )
    )


# ----------------------------------------------------------------------------
# helpers (run inside containers)
# ----------------------------------------------------------------------------
def _sh(cmd: str, cwd: str = PROJECT_REMOTE, timeout_s: int = 3300, env: dict | None = None) -> dict:
    import os
    import resource
    import subprocess
    import time

    full_env = dict(os.environ)
    full_env.update(env or {})
    start = time.time()
    try:
        p = subprocess.run("set -o pipefail; " + cmd, shell=True, executable="/bin/bash",
                           capture_output=True, text=True, cwd=cwd, timeout=timeout_s,
                           env=full_env)
        code, out, err = p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as e:
        code, out, err = 124, (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or ""), \
            f"TIMEOUT after {timeout_s}s"
    return {"exit": code, "ok": code == 0, "elapsed_s": round(time.time() - start, 1),
            "peak_rss_mb": round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024, 1),
            "stdout": out[-9000:], "stderr": err[-4000:]}


def _sha256_tree(root: str) -> dict:
    import hashlib
    from pathlib import Path

    out = {}
    for p in sorted(Path(root).rglob("*")):
        if p.is_file() and ".lake" not in p.parts and p.suffix in {".lean", ".json", ".toml"} \
                or p.name == "lean-toolchain":
            out[str(p.relative_to(root))] = hashlib.sha256(p.read_bytes()).hexdigest()
    return out


def _load_cfg(config: str) -> dict:
    import json
    from pathlib import Path

    return json.loads((Path(PROJECT_REMOTE) / "ComparatorChallenges" / config).read_text())


def _fresh_copy(tag: str) -> str:
    """Fresh project copy WITHOUT .lake (comparator README: no pre-built submission)."""
    dest = f"/tmp/{tag}"
    _sh(f"rm -rf {dest} && mkdir -p {dest} && tar -C {PROJECT_REMOTE} --exclude=.lake "
        f"--exclude=build -cf - . | tar -C {dest} -xf -", cwd="/tmp")
    return dest


def _sandbox_cause(res: dict) -> bool:
    text = (res.get("stdout", "") + res.get("stderr", "")).lower()
    return res["exit"] != 0 and any(m.lower() in text for m in SANDBOX_MARKERS) \
        and ("bwrap" in text or "bubblewrap" in text or "namespace" in text)


def _utc() -> str:
    import datetime

    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")


# ----------------------------------------------------------------------------
# remote functions
# ----------------------------------------------------------------------------
@app.function(image=image, timeout=900, cpu=2.0, memory=4096)
def probe() -> dict:
    """Toolchain, bundled checkers and sandbox capability."""
    import os

    os.makedirs("/tmp/xdg-runtime", exist_ok=True)
    return {
        "versions": _sh("lean --version; lake --version; cat lean-toolchain")["stdout"],
        "checkers": _sh("ls /root/.elan/toolchains/*/bin/ | tr '\\n' ' '")["stdout"],
        "comparator_cmd": _sh("lake comparator --help 2>&1 | head -5")["stdout"],
        "bwrap_userns": _sh(
            "export XDG_RUNTIME_DIR=/tmp/xdg-runtime; "
            "bwrap --unshare-all --ro-bind / / --dev /dev --proc /proc true && echo BWRAP_OK",
            cwd="/tmp"),
        "inputs": _sha256_tree(PROJECT_REMOTE),
        "challenge_configs": sorted(os.listdir(f"{PROJECT_REMOTE}/ComparatorChallenges")),
    }


@app.function(image=image, timeout=3600, cpu=8.0, memory=16384)
def verify_module(config: str) -> dict:
    """lake build of the solution + #print axioms audit vs the permitted set."""
    import re

    cfg = _load_cfg(config)
    mod = cfg["solution_module"]
    thm = cfg["theorem_names"][0]
    build = _sh(f"lake build {mod} 2>&1 | tail -5")
    audit_file = f"/tmp/audit_{mod}.lean"
    with open(audit_file, "w", encoding="utf-8") as fh:
        fh.write(f"import {mod}\n#print axioms {thm}\n")
    ax = _sh(f"lake env lean {audit_file} 2>&1")
    text = " ".join(ax["stdout"].split())
    found = re.search(r"depends on axioms: \[(.*?)\]", text)
    axioms = sorted(a.strip() for a in found.group(1).split(",")) if found else (
        [] if "does not depend on any axioms" in text else None)
    clean = axioms is not None and set(axioms) <= set(PERMITTED)
    return {"config": config, "module": mod, "theorem": thm, "build_exit": build["exit"],
            "axiom_audit_exit": ax["exit"], "axioms": axioms, "axioms_clean": clean,
            "elapsed_s": round(build["elapsed_s"] + ax["elapsed_s"], 1),
            "peak_rss_mb": ax["peak_rss_mb"],
            "ok": build["ok"] and ax["ok"] and clean, "raw": ax["stdout"][-1500:]}


@app.function(image=image, timeout=3600, cpu=8.0, memory=16384)
def run_comparator(config: str, mode: str = "auto", control: str = "") -> dict:
    """Real `lake comparator`. `control` in {"", sorry_solution, empty_axioms, wrong_theorem}
    runs a negative control that is EXPECTED to be rejected."""
    import json
    import os

    os.makedirs("/tmp/xdg-runtime", exist_ok=True)
    flags_for = {"sandbox": "", "paranoid": " --paranoid",
                 "nosandbox": " --inadvisably-no-sandbox",
                 "paranoid-nosandbox": " --paranoid --inadvisably-no-sandbox"}
    cfg = _load_cfg(config)
    tag = f"cmp_{config.replace('.json', '')}_{control or 'real'}_{mode}"
    proj = _fresh_copy(tag)

    cfg_name = config
    if control:
        neg = dict(cfg)
        if control == "sorry_solution":
            neg["solution_module"] = cfg["challenge_module"]
        elif control == "empty_axioms":
            neg["permitted_axioms"] = []
        elif control == "wrong_theorem":
            neg["theorem_names"] = ["WolframRule30CertificateSoundness.no_such_theorem"]
        else:
            raise ValueError(control)
        cfg_name = f"_neg_{control}_{config}"
        with open(f"{proj}/ComparatorChallenges/{cfg_name}", "w", encoding="utf-8") as fh:
            json.dump(neg, fh, indent=2)

    plan = {"auto": ["sandbox", "nosandbox"],
            "paranoid-auto": ["paranoid", "paranoid-nosandbox"]}.get(mode, [mode])
    attempts = []
    for m in plan:
        res = _sh(f"lake comparator --config ComparatorChallenges/{cfg_name}{flags_for[m]} 2>&1 | tail -60",
                  cwd=proj, env={"XDG_RUNTIME_DIR": "/tmp/xdg-runtime"})
        res["mode"] = m
        attempts.append(res)
        # fall back ONLY when the sandbox itself is the problem, never on a proof failure
        if mode in ("auto", "paranoid-auto") and len(attempts) == 1 and not res["ok"] \
                and _sandbox_cause(res):
            continue
        break

    final = attempts[-1]
    sandboxed = "nosandbox" not in final["mode"]
    if final["ok"]:
        verdict = "COMPARATOR_PASS_SANDBOXED" if sandboxed else "COMPARATOR_PASS_UNSANDBOXED"
    elif sandboxed and _sandbox_cause(final):
        verdict = "SANDBOX_UNAVAILABLE"
    else:
        verdict = "COMPARATOR_FAIL"

    expected_reject = bool(control)
    return {"config": config, "control": control or None, "requested_mode": mode,
            "final_mode": final["mode"], "verdict": verdict, "exit": final["exit"],
            "expected_reject": expected_reject,
            # a control is 'good' only if comparator actually rejected it on proof grounds
            "control_ok": (verdict == "COMPARATOR_FAIL") if expected_reject else None,
            "elapsed_s": final["elapsed_s"], "peak_rss_mb": final["peak_rss_mb"],
            "attempts": [{k: a[k] for k in ("mode", "exit", "elapsed_s")} for a in attempts],
            "tail": (final["stdout"] + final["stderr"])[-2500:]}


@app.function(image=image, volumes={RESULTS: results_vol}, timeout=600)
def persist_report(report: dict) -> str:
    import json
    import os

    run_dir = f"{RESULTS}/{report['run_id']}"
    os.makedirs(run_dir, exist_ok=True)
    body = json.dumps(report, indent=2, sort_keys=True)
    with open(f"{run_dir}/report.json", "w", encoding="utf-8") as fh:
        fh.write(body)
    with open(f"{RESULTS}/latest.json", "w", encoding="utf-8") as fh:
        fh.write(body)
    results_vol.commit()
    return f"{run_dir}/report.json"


@app.function(image=image, volumes={RESULTS: results_vol}, timeout=120)
@modal.asgi_app(requires_proxy_auth=True)
def web():
    import json
    import os

    from fastapi import FastAPI, HTTPException

    api = FastAPI(title="Rule 30 verification platform")

    @api.get("/health")
    def health():
        return {"status": "ok", "service": APP_NAME}

    @api.get("/report")
    def report():
        results_vol.reload()
        path = f"{RESULTS}/latest.json"
        if not os.path.exists(path):
            raise HTTPException(404, "no report yet; run `modal run rule30_platform.py --mode matrix`")
        with open(path, encoding="utf-8") as fh:
            return json.load(fh)

    return api


# ----------------------------------------------------------------------------
# local orchestration
# ----------------------------------------------------------------------------
def _markdown(rep: dict) -> str:
    L = [f"# Rule 30 verification report `{rep['run_id']}`", "",
         f"- toolchain: `{rep['probe']['versions'].splitlines()[0]}`",
         f"- sandbox capability (bwrap userns): "
         f"`{'OK' if rep['probe']['bwrap_userns']['ok'] else 'UNAVAILABLE'}`",
         f"- permitted axioms: `{', '.join(PERMITTED)}`", "",
         "## Axiom audit (lake build + #print axioms)", "",
         "| config | module | build | axioms | clean | s | RSS MB |", "|---|---|---|---|---|---|---|"]
    for v in rep["verify"]:
        L.append(f"| {v['config']} | {v['module']} | {v['build_exit']} | "
                 f"{', '.join(v['axioms'] or ['?'])} | {v['axioms_clean']} | {v['elapsed_s']} | {v['peak_rss_mb']} |")
    L += ["", "## Comparator (real `lake comparator`)", "",
          "| config | mode | verdict | exit | s | RSS MB |", "|---|---|---|---|---|---|"]
    for c in rep["comparator"]:
        L.append(f"| {c['config']} | {c['final_mode']} | **{c['verdict']}** | {c['exit']} | "
                 f"{c['elapsed_s']} | {c['peak_rss_mb']} |")
    if rep["controls"]:
        L += ["", "## Negative controls (must be REJECTED)", "",
              "| config | control | verdict | rejected as expected |", "|---|---|---|---|"]
        for c in rep["controls"]:
            L.append(f"| {c['config']} | {c['control']} | {c['verdict']} | {c['control_ok']} |")
    L += ["", "## Honest status", "", rep["summary"], ""]
    return "\n".join(L)


@app.local_entrypoint()
def main(mode: str = "probe", config: str = "Delta5BranchA.json", how: str = "auto",
         paranoid: bool = False, controls: bool = True):
    import json
    from pathlib import Path

    out_dir = Path(__file__).resolve().parent / "reports"
    out_dir.mkdir(exist_ok=True)

    if mode == "probe":
        print(json.dumps(probe.remote(), indent=2))
        return
    if mode == "verify":
        print(json.dumps(verify_module.remote(config), indent=2))
        return
    if mode == "comparator":
        print(json.dumps(run_comparator.remote(config, how), indent=2))
        return
    if mode != "matrix":
        raise SystemExit(f"unknown mode {mode}")

    pr = probe.remote()
    cfgs = [c for c in pr["challenge_configs"] if c.endswith("BranchA.json")]
    run_id = _utc()
    print(f"run {run_id}: configs={cfgs} mode={how} paranoid={paranoid} controls={controls}")

    ver_calls = [verify_module.spawn(c) for c in cfgs]
    cmp_calls = [run_comparator.spawn(c, how) for c in cfgs]
    par_calls = [run_comparator.spawn(c, "paranoid-auto" if how == "auto" else "paranoid")
                 for c in cfgs] if paranoid else []
    ctl_calls = [run_comparator.spawn(c, how, k) for c in cfgs
                 for k in ("sorry_solution", "empty_axioms", "wrong_theorem")] if controls else []

    verify = [c.get() for c in ver_calls]
    comparator = [c.get() for c in cmp_calls] + [c.get() for c in par_calls]
    ctrls = [c.get() for c in ctl_calls]

    passes = [c for c in comparator if c["verdict"].startswith("COMPARATOR_PASS")]
    sandboxed = [c for c in passes if c["verdict"].endswith("SANDBOXED") and "UNSANDBOXED" not in c["verdict"]]
    controls_ok = all(c["control_ok"] for c in ctrls) if ctrls else None
    summary = (
        f"comparator passes: {len(passes)}/{len(comparator)} "
        f"({len(sandboxed)} sandboxed). axiom audits clean: "
        f"{sum(v['axioms_clean'] for v in verify)}/{len(verify)}. "
        f"negative controls all rejected: {controls_ok}. "
        "`comparator_run` may be claimed true ONLY for configs with a COMPARATOR_PASS verdict "
        "AND controls rejected; UNSANDBOXED passes must be reported as weaker isolation. "
        "Prior comparator-style results remain partial evidence and are not relabeled.")
    rep = {"run_id": run_id, "probe": pr, "verify": verify, "comparator": comparator,
           "controls": ctrls, "summary": summary, "inputs": pr["inputs"]}
    remote_path = persist_report.remote(rep)
    (out_dir / f"{run_id}.json").write_text(json.dumps(rep, indent=2, sort_keys=True), encoding="utf-8")
    (out_dir / f"{run_id}.md").write_text(_markdown(rep), encoding="utf-8")
    print(_markdown(rep))
    print(f"persisted: {remote_path} ; local: {out_dir / (run_id + '.md')}")
