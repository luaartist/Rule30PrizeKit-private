#!/usr/bin/env python3
"""Parallel Modal verification cascade for Rule30 Delta=5/7/8 (AGENT006).

Cloned/extended from scratch/delta7_lean_port_handoff_20261028_v1/modal_lean_check.py
per AGENTX task AGENTX_TASK_TO_AGENT006_PARALLEL_MODAL_VERIFICATION_20261028_214452
and the user's scale-up direction: many cheap parallel jobs, structured job IDs,
SHA-256 on every artifact/log, duplicate runs for hash-stability detection.

App: rule30-lean-verify (sibling of rule30-lean-check; same image spec, same
volume rule30-lean-work carrying the Linux Lean toolchain v4.35.0).

Job ID scheme: <lane>-<kind>-<target>-R<rep>, e.g.
  LN200-CHECK-D8-R2, LN210-AUDIT-D7-R1, LN200-TREE-D8-F17, LN200-LEAF-D8-0042,
  LN210-CHAL-D5-R1, LN200-HASH-... , BUILD-D8.

Every job returns exit/elapsed/peak RSS/stdout/stderr + SHA-256 of both streams.
The local entrypoint writes per-job logs and job_results.json next to this file.
Honesty: Lane B is comparator-STYLE (fresh-process kernel recheck + elaborated
statement hash + axiom audit). The real comparator/lean4export did NOT run.
"""
import modal

VOLUME_NAME = "rule30-lean-work"
TOOLCHAIN = "leanprover/lean4:v4.35.0"

app = modal.App("rule30-lean-verify")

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


def _lean_bin():
    from pathlib import Path
    p = "/work/lean-toolchain-v4.35.0/bin/lean"
    return p if Path(p).exists() else "/root/.elan/bin/lean"


def _pack(proc, start):
    import hashlib
    import resource
    import time
    return {
        "ok": proc.returncode == 0,
        "exit": proc.returncode,
        "elapsed_s": round(time.time() - start, 1),
        "peak_rss_mb": round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024, 1),
        "stdout": proc.stdout,
        "stderr": proc.stderr,
        "stdout_sha256": hashlib.sha256(proc.stdout.encode()).hexdigest(),
        "stderr_sha256": hashlib.sha256(proc.stderr.encode()).hexdigest(),
    }


@app.function(image=image, volumes={"/work": volume}, timeout=3600, cpu=8.0, memory=16384)
def lean_check(name: str) -> dict:
    import subprocess
    import time
    from pathlib import Path

    src = Path("/work") / name
    if not src.exists():
        return {"ok": False, "exit": -1, "error": f"{src} not found in volume",
                "stdout": "", "stderr": "", "stdout_sha256": "", "stderr_sha256": "",
                "elapsed_s": 0.0, "peak_rss_mb": 0.0}
    start = time.time()
    proc = subprocess.run([_lean_bin(), str(src)], capture_output=True, text=True, cwd="/work")
    return _pack(proc, start)


@app.function(image=image, volumes={"/work": volume}, timeout=3600, cpu=8.0, memory=16384)
def build_olean(name: str) -> dict:
    import hashlib
    import subprocess
    import time
    from pathlib import Path

    src = Path("/work") / name
    if not src.exists():
        return {"ok": False, "exit": -1, "error": f"{src} not found in volume",
                "stdout": "", "stderr": "", "stdout_sha256": "", "stderr_sha256": "",
                "elapsed_s": 0.0, "peak_rss_mb": 0.0}
    build = Path("/work/build")
    build.mkdir(exist_ok=True)
    module = src.stem
    sha = hashlib.sha256(src.read_bytes()).hexdigest()
    start = time.time()
    proc = subprocess.run(
        [_lean_bin(), "-o", str(build / f"{module}.olean"),
         "-i", str(build / f"{module}.ilean"), str(src)],
        capture_output=True, text=True, cwd="/work")
    out = _pack(proc, start)
    out.update({"module": module, "source_sha256": sha})
    (build / f"{module}.source.sha256").write_text(sha + "\n", encoding="utf-8")
    volume.commit()
    return out


@app.function(image=image, volumes={"/work": volume}, timeout=1800, cpu=4.0, memory=8192)
def snippet(job_id: str, code: str) -> dict:
    """Fresh-process job: write code to /work/jobs/<job_id>.lean and run lean
    with LEAN_PATH=/work/build so it can import a prebuilt checker module."""
    import os
    import subprocess
    import time
    from pathlib import Path

    jobs = Path("/work/jobs")
    jobs.mkdir(exist_ok=True)
    f = jobs / f"{job_id}.lean"
    f.write_text(code, encoding="utf-8")
    env = dict(os.environ)
    env["LEAN_PATH"] = "/work/build"
    start = time.time()
    proc = subprocess.run([_lean_bin(), str(f)], capture_output=True, text=True,
                          cwd="/work/build", env=env)
    return _pack(proc, start)


@app.function(image=image, volumes={"/work": volume}, timeout=600, cpu=1.0, memory=1024)
def file_hash(relpath: str) -> dict:
    import hashlib
    from pathlib import Path

    p = Path("/work") / relpath
    if not p.exists():
        return {"ok": False, "exit": -1, "error": f"{p} not found",
                "stdout": "", "stderr": "", "stdout_sha256": "", "stderr_sha256": "",
                "elapsed_s": 0.0, "peak_rss_mb": 0.0}
    h = hashlib.sha256(p.read_bytes()).hexdigest()
    return {"ok": True, "exit": 0, "elapsed_s": 0.0, "peak_rss_mb": 0.0,
            "stdout": f"{h}  {relpath}  bytes={p.stat().st_size}\n", "stderr": "",
            "stdout_sha256": hashlib.sha256(f"{h}  {relpath}  bytes={p.stat().st_size}\n".encode()).hexdigest(),
            "stderr_sha256": hashlib.sha256(b"").hexdigest(), "file_sha256": h}


# --------------------------------------------------------------------------
# Local orchestration
# --------------------------------------------------------------------------

SOURCES = {
    "D5": "Rule30DeltaSliceCertificateChecker.lean",
    "D7": "Rule30Delta7SliceCertificateChecker.lean",
    "D8": "Delta8PortScratch.lean",
}
THEOREMS = {
    "D5": "delta5_branch_a_complete_exclusion",
    "D7": "delta7_branch_a_complete_exclusion",
    "D8": "delta8_branch_a_complete_exclusion",
}
CHALLENGES = {
    "D5": "challenges/Delta5BranchAChallenge.lean",
    "D7": "challenges/Delta7BranchAChallenge.lean",
    "D8": "challenges/Delta8BranchAChallenge.lean",
}
SPAWN_CAP_S = 55 * 60  # stop spawning new jobs after ~55 min wall (task cap 60)


@app.local_entrypoint()
def main(mode: str = "all"):
    import csv
    import json
    import time
    from pathlib import Path

    root = Path(__file__).resolve().parent
    logs = root / "logs"
    logs.mkdir(exist_ok=True)
    results_path = root / "job_results.json"
    results = []
    if results_path.exists():
        results = json.loads(results_path.read_text(encoding="utf-8"))
    done_ids = {r["job_id"] for r in results}
    t0 = time.time()

    def save():
        results_path.write_text(json.dumps(results, indent=1), encoding="utf-8")

    def record(job_id, lane, gate, kind, target, res):
        out = res.get("stdout", "") or ""
        err = res.get("stderr", "") or ""
        (logs / f"{job_id}.log").write_text(
            f"job_id={job_id} lane={lane} gate={gate} kind={kind} target={target}\n"
            f"exit={res.get('exit')} elapsed_s={res.get('elapsed_s')} "
            f"peak_rss_mb={res.get('peak_rss_mb')}\n"
            f"stdout_sha256={res.get('stdout_sha256')}\nstderr_sha256={res.get('stderr_sha256')}\n"
            f"--- STDOUT ---\n{out}\n--- STDERR ---\n{err}\n", encoding="utf-8")
        results.append({
            "job_id": job_id, "lane": lane, "gate": gate, "kind": kind, "target": target,
            "ok": bool(res.get("ok")), "exit": res.get("exit"),
            "elapsed_s": res.get("elapsed_s"), "peak_rss_mb": res.get("peak_rss_mb"),
            "stdout_sha256": res.get("stdout_sha256"), "stderr_sha256": res.get("stderr_sha256"),
            "file_sha256": res.get("file_sha256"), "source_sha256": res.get("source_sha256"),
            "stdout_tail": out[-1200:], "stderr_tail": err[-600:],
        })
        save()

    def run_phase(phase_name, specs):
        """specs: list of (job_id, lane, gate, kind, target, fn, args). Spawn all, then get all."""
        if time.time() - t0 > SPAWN_CAP_S:
            print(f"[cascade] spawn cap reached; skipping phase {phase_name}")
            return
        pending = []
        for job_id, lane, gate, kind, target, fn, args in specs:
            if job_id in done_ids:
                print(f"[cascade] skip done {job_id}")
                continue
            pending.append((job_id, lane, gate, kind, target, fn.spawn(*args)))
            done_ids.add(job_id)
        print(f"[cascade] phase {phase_name}: spawned {len(pending)} jobs "
              f"(elapsed {time.time() - t0:.0f}s)")
        for job_id, lane, gate, kind, target, call in pending:
            try:
                res = call.get()
            except Exception as e:  # noqa: BLE001 - record, never crash the cascade
                res = {"ok": False, "exit": -2, "stdout": "", "stderr": f"CALL ERROR: {e}",
                       "stdout_sha256": "", "stderr_sha256": "", "elapsed_s": None, "peak_rss_mb": None}
            record(job_id, lane, gate, kind, target, res)
            print(f"[cascade] {job_id}: exit={res.get('exit')} elapsed={res.get('elapsed_s')}s")

    hdr = "import {mod}\nopen WolframRule30CertificateSoundness\n"

    if mode in ("all", "build"):
        specs = [(f"BUILD-{d}", "SETUP", "R30-VM-030", "build_olean", SOURCES[d],
                  build_olean, (SOURCES[d],)) for d in ("D5", "D7", "D8")]
        run_phase("build", specs)

    if mode in ("all", "smoke"):
        specs = [
            ("SMOKE-AUDIT-D8", "R30-LN-210", "R30-VM-050", "audit", THEOREMS["D8"],
             snippet, ("SMOKE-AUDIT-D8",
                       hdr.format(mod="Delta8PortScratch")
                       + f"#check @{THEOREMS['D8']}\n#print axioms {THEOREMS['D8']}\n")),
            ("SMOKE-TREE-D8-F0", "R30-LN-200", "R30-VM-030", "tree", "delta8TreeF0",
             snippet, ("SMOKE-TREE-D8-F0",
                       hdr.format(mod="Delta8PortScratch")
                       + "#eval (checkCertTree delta8LeafOkF delta8TreeF0 32 0)\n")),
            ("SMOKE-LEAF-D8-0", "R30-LN-200", "R30-VM-070", "leaf", "F s=0 M=32 r=0 oddProbe",
             snippet, ("SMOKE-LEAF-D8-0",
                       hdr.format(mod="Delta8PortScratch")
                       + "#eval (checkLeafSemD8Lift false 0 32 0 TerminalReason.oddProbe)\n")),
        ]
        run_phase("smoke", specs)

    if mode == "chalretry":
        # Reps 3-4 for D7/D8 after the CRLF challenge-write fix (R1/R2 failed
        # with "isolated carriage returns"; those logs are kept as record).
        specs = []
        for d in ("D7", "D8"):
            for rep in (3, 4):
                specs.append((f"LN210-CHAL-{d}-R{rep}", "R30-LN-210", "R30-VM-050",
                              "challenge_compile", CHALLENGES[d],
                              lean_check, (CHALLENGES[d],)))
        run_phase("chalretry", specs)

    if mode in ("all", "main"):
        specs = []
        # Lane A: full fresh compiles, 4 duplicate reps per file (hash-stability).
        for d, src in SOURCES.items():
            for rep in range(1, 5):
                specs.append((f"LN200-CHECK-{d}-R{rep}", "R30-LN-200", "R30-VM-030+R30-VM-040",
                              "lean_check", src, lean_check, (src,)))
        # Lane B: challenge compiles (challenge copy contains sorry by design), 2 reps.
        for d, ch in CHALLENGES.items():
            for rep in range(1, 3):
                specs.append((f"LN210-CHAL-{d}-R{rep}", "R30-LN-210", "R30-VM-050",
                              "challenge_compile", ch, lean_check, (ch,)))
        # Lane B: fresh-process statement + axiom audit vs prebuilt olean, 4 reps.
        for d, thm in THEOREMS.items():
            mod = SOURCES[d][:-5]
            for rep in range(1, 5):
                jid = f"LN210-AUDIT-{d}-R{rep}"
                specs.append((jid, "R30-LN-210", "R30-VM-050", "audit", thm,
                              snippet, (jid, hdr.format(mod=mod)
                                        + f"#check @{thm}\n#print axioms {thm}\n")))
        # Lane A/T: per-tree semantic checks.
        tree_specs = (
            [("D5", "Rule30DeltaSliceCertificateChecker", "checkLeafSem",
              [(f"delta5Tree{i}", 8, i) for i in range(8)])]
            + [("D7", "Rule30Delta7SliceCertificateChecker", "delta7LeafOkF",
                [(f"delta7TreeF{i}", 16, i) for i in range(16)]),
               ("D7", "Rule30Delta7SliceCertificateChecker", "delta7LeafOkT",
                [(f"delta7TreeT{i}", 16, i) for i in range(16)])]
            + [("D8", "Delta8PortScratch", "delta8LeafOkF",
                [(f"delta8TreeF{i}", 32, i) for i in range(32)]),
               ("D8", "Delta8PortScratch", "delta8LeafOkT",
                [(f"delta8TreeT{i}", 32, i) for i in range(32)])]
        )
        for d, mod, leafok, trees in tree_specs:
            for tname, m, r in trees:
                jid = f"LN200-TREE-{d}-{tname}"
                specs.append((jid, "R30-LN-200", "R30-VM-030", "tree", tname,
                              snippet, (jid, hdr.format(mod=mod)
                                        + f"#eval (checkCertTree {leafok} {tname} {m} {r})\n")))
        # Lane L: per-leaf semantic checks for Delta=8 (all 129 terminal leaves).
        csv_path = (root.parent / "delta8_lean_port_handoff_20261028_v1"
                    / "delta8_bfs_rows.csv")
        leaves = []
        with csv_path.open(newline="", encoding="utf-8") as fh:
            for row in csv.DictReader(fh):
                status = row["status"]
                if status == "survives":
                    continue
                reason = "oddProbe" if "odd" in status else "gmCollision"
                branch = "true" if row["u_prefix"][2] == "1" else "false"
                leaves.append((branch, int(row["stage"]), int(row["n_modulus"]),
                               int(row["n_residue"]), reason))
        leaves = sorted(set(leaves))
        for i, (b, s, m, r, reason) in enumerate(leaves):
            jid = f"LN200-LEAF-D8-{i:04d}"
            specs.append((jid, "R30-LN-200", "R30-VM-070+R30-VM-080", "leaf",
                          f"b={b} s={s} M={m} r={r} {reason}",
                          snippet, (jid, hdr.format(mod="Delta8PortScratch")
                                    + f"#eval (checkLeafSemD8Lift {b} {s} {m} {r} "
                                      f"TerminalReason.{reason})\n")))
        # Hash lane: every key artifact hashed twice, independently.
        hash_targets = list(SOURCES.values()) + list(CHALLENGES.values()) + [
            f"build/{SOURCES[d][:-5]}.olean" for d in ("D5", "D7", "D8")]
        for rep in range(1, 3):
            for tgt in hash_targets:
                jid = f"LN200-HASH-R{rep}-{tgt.replace('/', '_')}"
                specs.append((jid, "R30-LN-200", "R30-VM-010", "file_hash", tgt,
                              file_hash, (tgt,)))
        run_phase("main", specs)

    print(f"[cascade] done. jobs recorded={len(results)} wall_s={time.time() - t0:.0f}")
