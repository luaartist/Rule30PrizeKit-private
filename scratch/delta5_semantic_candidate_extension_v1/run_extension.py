#!/usr/bin/env python3
"""Run the approved bounded semantic candidate extension without training."""
from __future__ import annotations
import hashlib, json, os, subprocess, time
from collections import Counter
from pathlib import Path
from typing import Any

REPO = Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private")
OUT = REPO / "scratch" / "delta5_semantic_candidate_extension_v1"
PLAN_PATH = OUT / "execution_plan.json"
MODULE_DIR = OUT / "LeanSource"
LEAN = Path(r"C:\Users\walla\.elan\toolchains\leanprover--lean4---v4.35.0\bin\lean.exe")
V1 = REPO / "scratch" / "delta5_proof_attempt_dataset_v1"

def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write_text(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8", newline="\n")

def run_lean(source: Path, timeout_s: float, env: dict[str, str]) -> dict[str, Any]:
    started = time.monotonic()
    try:
        p = subprocess.run([str(LEAN), str(source)], cwd=REPO, env=env, text=True, capture_output=True,
                           timeout=max(0.1, timeout_s), encoding="utf-8", errors="replace")
        return {"exit_code": p.returncode, "timed_out": False, "elapsed_ms": round((time.monotonic()-started)*1000),
                "stdout": p.stdout, "stderr": p.stderr}
    except subprocess.TimeoutExpired as exc:
        stdout = exc.stdout.decode("utf-8", "replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        stderr = exc.stderr.decode("utf-8", "replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return {"exit_code": None, "timed_out": True, "elapsed_ms": round((time.monotonic()-started)*1000),
                "stdout": stdout, "stderr": stderr}

def lean_source(c: dict[str, Any], expected: str | None = None) -> str:
    p = c["parent"]
    text = f'''import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := {c["lean_tree_expression"]}

#eval checkCertTree checkLeafSem candidateTree {p["modulus"]} {p["residue"]}
'''
    if expected is not None:
        text += f'''\n/-- Exact semantic checker result established by kernel reduction. -/
theorem {c["theorem_name"]} :
    checkCertTree checkLeafSem candidateTree {p["modulus"]} {p["residue"]} = {expected} := by
  decide

#print axioms {c["theorem_name"]}
'''
    return text + "\nend WolframRule30CertificateSoundness\n"

def main() -> None:
    plan = json.loads(PLAN_PATH.read_text(encoding="utf-8"))
    inputs, limits = plan["immutable_inputs"], plan["runtime_limits_before_execution"]
    source = Path(inputs["lean_source"]["path"])
    if sha256(source) != inputs["lean_source"]["sha256"]:
        raise SystemExit("immutable Lean source hash changed before candidate execution")
    for name, m in inputs["dataset_v1"].items():
        p = V1 / name
        if not p.is_file() or p.stat().st_size != m["bytes"] or sha256(p) != m["sha256"]:
            raise SystemExit(f"dataset v1 input changed before candidate execution: {name}")
    per_ms, total_ms = int(limits["per_candidate_process_deadline_seconds"]*1000), int(limits["total_verification_wall_clock_seconds"]*1000)
    setup_ms = 32496 + 1615
    env = os.environ.copy()
    env["LEAN_PATH"] = str(MODULE_DIR) + os.pathsep + env.get("LEAN_PATH", "")
    candidates_dir = OUT / "candidates"
    candidates_dir.mkdir(exist_ok=True)
    started, rows, stopped = time.monotonic(), [], False
    index = 0
    plan_hash = sha256(PLAN_PATH)

    for parent_index, parent in enumerate(plan["parents"], start=1):
        for local_index, (reason, label) in enumerate((("oddProbe", "terminal_odd_probe"), ("gmCollision", "terminal_gm_collision")), start=1):
            if index >= 50 or setup_ms + round((time.monotonic()-started)*1000) >= total_ms:
                stopped = True; break
            index += 1
            ident = f"c{index:03d}_r{parent['root']}_s{parent['stage']}_M{parent['modulus']}_n{parent['residue']}_{label}"
            c: dict[str, Any] = {
                "candidate_id": ident, "generation_index": index, "partition": "train",
                "fixed_order": {"parent_index": parent_index, "local_candidate_index": local_index,
                                "parent_sort": "root ASC, stage ASC, modulus ASC, residue ASC", "reason_order": ["oddProbe", "gmCollision"]},
                "parent": parent, "candidate_action": {"kind": "terminal", "reason": reason, "arity": 0, "noncanonical": True},
                "serialized_tree": {"kind": "leaf", "stage": parent["stage"], "modulus": parent["modulus"], "residue": parent["residue"], "reason": reason},
                "lean_tree_expression": f".leaf {parent['stage']} {parent['modulus']} {parent['residue']} .{reason}",
                "checker_signature": "checkCertTree checkLeafSem candidateTree expectedM expectedR",
                "checking_expression": f"checkCertTree checkLeafSem candidateTree {parent['modulus']} {parent['residue']}",
                "structural_cost": {"node_count": 1, "leaf_count": 1, "max_stage": parent["stage"], "stage_delta": 0},
                "source_hashes": {"lean_source_sha256": inputs["lean_source"]["sha256"], "train_jsonl_sha256": inputs["dataset_v1"]["train_proof_attempts.jsonl"]["sha256"], "execution_plan_sha256": plan_hash},
                "theorem_name": f"{ident}_checker_result"}
            stem = candidates_dir / ident
            eval_path = stem.with_suffix(".eval.lean")
            write_text(eval_path, lean_source(c))
            available = min(per_ms, total_ms - setup_ms - round((time.monotonic()-started)*1000))
            ev = run_lean(eval_path, available/1000, env)
            eval_out, eval_err = stem.with_suffix(".eval.stdout.txt"), stem.with_suffix(".eval.stderr.txt")
            write_text(eval_out, ev["stdout"]); write_text(eval_err, ev["stderr"])
            c["diagnostics"] = {"evaluation_harness": str(eval_path.relative_to(OUT)), "evaluation_stdout": str(eval_out.relative_to(OUT)), "evaluation_stderr": str(eval_err.relative_to(OUT))}
            c["evaluation"] = {k: ev[k] for k in ("exit_code", "timed_out", "elapsed_ms")}
            c["measured_verification_cost"] = {"evaluation_elapsed_ms": ev["elapsed_ms"], "theorem_elapsed_ms": None, "total_elapsed_ms": ev["elapsed_ms"]}
            values = [line.strip() for line in ev["stdout"].splitlines() if line.strip() in {"true", "false"}]
            if ev["timed_out"]:
                c.update(status="timeout", status_detail="Exact checker evaluation exceeded the aggregate per-candidate deadline; no theorem attempted.")
            elif ev["exit_code"] != 0 or len(values) != 1:
                c.update(status="unresolved", status_detail="Evaluation harness failed before a definitive unique checker Boolean was obtained.")
            else:
                expected = values[0]
                c["checker_evaluation"] = expected
                remain = min(per_ms - ev["elapsed_ms"], total_ms - setup_ms - round((time.monotonic()-started)*1000))
                if remain <= 0:
                    c.update(status="timeout", status_detail="Checker Boolean was observed, but no aggregate candidate time remained for the exact theorem.")
                else:
                    proof_path = stem.with_suffix(".theorem.lean")
                    write_text(proof_path, lean_source(c, expected))
                    th = run_lean(proof_path, remain/1000, env)
                    th_out, th_err = stem.with_suffix(".theorem.stdout.txt"), stem.with_suffix(".theorem.stderr.txt")
                    write_text(th_out, th["stdout"]); write_text(th_err, th["stderr"])
                    c["diagnostics"].update({"theorem_harness": str(proof_path.relative_to(OUT)), "theorem_stdout": str(th_out.relative_to(OUT)), "theorem_stderr": str(th_err.relative_to(OUT))})
                    c["theorem"] = {k: th[k] for k in ("exit_code", "timed_out", "elapsed_ms")}
                    c["measured_verification_cost"]["theorem_elapsed_ms"] = th["elapsed_ms"]
                    c["measured_verification_cost"]["total_elapsed_ms"] += th["elapsed_ms"]
                    if th["timed_out"]:
                        c.update(status="timeout", status_detail="Exact checker theorem exceeded the remaining aggregate per-candidate deadline.")
                    elif th["exit_code"] != 0:
                        c.update(status="unresolved", status_detail="Checker Boolean was observed, but the exact no-hypothesis theorem failed to compile.")
                    else:
                        c["status"] = "accepted" if expected == "true" else "checker_rejected"
                        c["status_detail"] = "Exact semantic acceptance theorem proved by decide." if expected == "true" else "Exact checker rejection theorem proved by decide; this is not a proof of mathematical impossibility."
                        c["axiom_report"] = str(th_out.relative_to(OUT))
            rows.append(c)
        if stopped: break

    result = OUT / "candidate_results.jsonl"
    with result.open("w", encoding="utf-8", newline="\n") as f:
        for c in rows: f.write(json.dumps(c, sort_keys=True)+"\n")
    summary = {"extension_id": plan["extension_id"], "generated_candidates": len(rows), "planned_candidates": 50,
               "status_counts": dict(sorted(Counter(c["status"] for c in rows).items())), "stopped_for_total_limit": stopped,
               "setup_elapsed_ms_counted_against_total": setup_ms, "driver_elapsed_ms": round((time.monotonic()-started)*1000),
               "source_hash_before": inputs["lean_source"]["sha256"], "source_hash_after": sha256(source),
               "dataset_v1_hashes_match_before_execution": True, "holdout_roots_touched": [], "training_or_fitting_performed": False,
               "result_file": str(result.relative_to(OUT))}
    write_text(OUT / "run_summary.json", json.dumps(summary, indent=2, sort_keys=True)+"\n")
    print(json.dumps(summary, indent=2, sort_keys=True))
if __name__ == "__main__": main()
