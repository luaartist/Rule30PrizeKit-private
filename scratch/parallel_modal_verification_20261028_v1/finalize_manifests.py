#!/usr/bin/env python3
"""Finalize the cascade: merge job_results.json into
parallel_verification_summary.json + overlap_manifest.json, and back-fill the
challenge JSONs with elaborated-statement hashes + replay/audit job IDs.

Honesty: Lane B is comparator-STYLE. comparator_run stays false everywhere.
"""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
PERMITTED = {"propext", "Quot.sound", "Classical.choice"}

SOURCES = {
    "D5": ("Rule30DeltaSliceCertificateChecker.lean",
           "b4f4e9811801c6a33ec9a2e270593b1278b89cfc6631ad7408bfff20bebc0be1"),
    "D7": ("Rule30Delta7SliceCertificateChecker.lean",
           "bb4a6ecaa79be0959775314e58b44738d54664a06ec97009413875f8b8a79014"),
    "D8": ("Delta8PortScratch.lean",
           "a6af27dea74a197c2a8da8e654036631a1a7be04e21734f8057baf7f653fb925"),
}
THEOREMS = {"D5": "delta5_branch_a_complete_exclusion",
            "D7": "delta7_branch_a_complete_exclusion",
            "D8": "delta8_branch_a_complete_exclusion"}


def sha_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main() -> None:
    results = json.loads((ROOT / "job_results.json").read_text(encoding="utf-8"))
    by_kind: dict[str, list] = {}
    for r in results:
        by_kind.setdefault(r["kind"], []).append(r)

    def all_ok(rs):
        return all(r["ok"] for r in rs) and len(rs) > 0

    def stable(rs, key_fn):
        groups: dict[str, set] = {}
        for r in rs:
            groups.setdefault(key_fn(r), set()).add(r["stdout_sha256"])
        return {k: (len(v) == 1) for k, v in groups.items()}

    checks = by_kind.get("lean_check", [])
    audits = by_kind.get("audit", [])
    chals = by_kind.get("challenge_compile", [])
    trees = by_kind.get("tree", [])
    leaves = by_kind.get("leaf", [])
    hashes = by_kind.get("file_hash", [])
    builds = by_kind.get("build_olean", [])

    trees_true = sum(1 for r in trees if r["stdout_tail"].strip().startswith("true"))
    leaves_true = sum(1 for r in leaves if r["stdout_tail"].strip().startswith("true"))

    # Axiom audit: parse permitted set from audit stdout tails.
    audit_axioms_ok = {}
    elaborated_sha = {}
    for d, thm in THEOREMS.items():
        rs = [r for r in audits if r["target"] == thm]
        okset, shas = True, set()
        for r in rs:
            tail = r["stdout_tail"]
            if "sorryAx" in tail:
                okset = False
            for line in tail.splitlines():
                if "depends on axioms" in line:
                    inner = line.split("[", 1)[-1].rstrip("]").strip()
                    axs = {a.strip() for a in inner.split(",") if a.strip()}
                    if not axs <= PERMITTED:
                        okset = False
            stmt = tail.split("depends on axioms")[0].strip()
            if stmt:
                shas.add(hashlib.sha256((stmt + "\n").encode()).hexdigest())
        audit_axioms_ok[d] = okset and len(rs) > 0
        elaborated_sha[d] = sorted(shas)

    # Back-fill challenge JSONs.
    for d, thm in THEOREMS.items():
        jp = ROOT / "challenges" / f"Delta{d[1]}BranchAChallenge.json"
        meta = json.loads(jp.read_text(encoding="utf-8"))
        meta["elaborated_statement_sha256"] = elaborated_sha[d]
        meta["audit_job_ids"] = [r["job_id"] for r in audits if r["target"] == thm]
        meta["replay_job_ids"] = [r["job_id"] for r in checks if r["target"] == SOURCES[d][0]]
        meta["challenge_compile_job_ids"] = [
            r["job_id"] for r in chals if SOURCES[d][0].replace("Checker.lean", "") in r["target"]
            or f"Delta{d[1]}" in r["target"]]
        jp.write_text(json.dumps(meta, indent=2), encoding="utf-8")

    hash_stable = stable(checks, lambda r: r["target"])
    file_hash_match = {}
    for r in hashes:
        file_hash_match.setdefault(r["target"], set()).add(r.get("file_sha256"))
    file_hash_consistent = {k: len(v) == 1 for k, v in file_hash_match.items()}

    lane_c = {
        "delta7_rows_sha256": sha_file(REPO / "scratch/delta7_delta8_bfs_probe_20261028_v1/delta7_bfs_rows.csv"),
        "delta7_rows_anchor": "82152b0bfd6de689e9435f780bae7a09be21d1d2d59aa2b53dc67856d71ad944",
        "delta8_rows_sha256": sha_file(REPO / "scratch/delta8_lean_port_handoff_20261028_v1/delta8_bfs_rows.csv"),
        "delta8_rows_anchor": "7e59c4d0a1c4021f27a40deae36f4da09741fcebdb3862f62d9c0b47d171c228",
    }
    lane_c["delta7_match"] = lane_c["delta7_rows_sha256"] == lane_c["delta7_rows_anchor"]
    lane_c["delta8_match"] = lane_c["delta8_rows_sha256"] == lane_c["delta8_rows_anchor"]

    outlines = {}
    for d in (9, 10, 11):
        op = ROOT / "outlines" / f"delta{d}_outline.json"
        outlines[f"delta{d}"] = json.loads(op.read_text(encoding="utf-8")) if op.exists() \
            else {"delta": d, "status": "not_run"}

    chal_by_target: dict[str, list] = {}
    for r in chals:
        chal_by_target.setdefault(r["target"], []).append(r)
    chal_status = {t: any(x["ok"] for x in rs) for t, rs in chal_by_target.items()}
    chal_note = "; ".join(
        f"{t.split('/')[-1]}: {'exit 0' if ok else 'FAILED'} "
        f"({sum(1 for x in chal_by_target[t] if x['ok'])}/{len(chal_by_target[t])} reps)"
        for t, ok in sorted(chal_status.items()))

    verdicts = {
        "R30-LN-200 (Lane A: parallel lean_check + per-tree checks)": (
            f"{'PASS' if all_ok(checks) and trees_true == len(trees) and len(trees) > 0 else 'PARTIAL'}: "
            f"{sum(1 for r in checks if r['ok'])}/{len(checks)} full compiles exit 0 across "
            f"D5/D7/D8 x4 reps; stdout hash-stable per file: {hash_stable}; "
            f"per-tree semantic checks true: {trees_true}/{len(trees)}"),
        "R30-LN-210 (Lane B: comparator-STYLE replay pack)": (
            f"{'PASS (comparator-style)' if all_ok(audits) and all(audit_axioms_ok.values()) else 'PARTIAL'}: "
            f"real comparator did NOT run; fresh-process kernel recheck + elaborated "
            f"statement hash + axiom audit for 3 theorems x4 reps; axioms within "
            f"permitted set: {audit_axioms_ok}; challenge compiles (sorry by design): "
            f"{chal_note}. NOTE: D7/D8 reps R1/R2 failed on a CRLF double-CR write "
            f"artifact in the challenge copies (source files untouched); fixed by "
            f"byte-exact write and re-run as R3/R4."),
        "R30-LN-200/070 (per-leaf Delta=8 semantic checks)": (
            f"{'PASS' if leaves_true == len(leaves) and len(leaves) > 0 else 'PARTIAL'}: "
            f"checkLeafSemD8Lift true for {leaves_true}/{len(leaves)} terminal leaves"),
        "R30-LN-220 (Lane C: Wolfram anchor spot-check)": (
            f"{'PASS' if lane_c['delta7_match'] and lane_c['delta8_match'] else 'CHECK'}: "
            f"Delta=7 rows hash matches handoff anchor ({lane_c['delta7_match']}); "
            f"Delta=8 rows byte-identical anchor re-confirmed ({lane_c['delta8_match']})"),
        "R30-LN-230 (Lane D: Delta=9/10/11 outlines, no Lean ports)": (
            "; ".join(f"Delta={d}: {outlines[f'delta{d}'].get('status')}, "
                      f"rows={outlines[f'delta{d}'].get('total_rows_nodes_est')}, "
                      f"stage0M={outlines[f'delta{d}'].get('stage0_modulus')}"
                      for d in (9, 10, 11))),
        "R30-VM-060 (Lane E: statement/intention audit sheets)": (
            "DRAFT sheets written for Delta=5/7/8 in audit_sheets/; awaiting "
            "AGENTX/user reviewer sign-off (gate stays PARTIAL until signed)"),
        "Hash lane (duplicate artifact hashing)": (
            f"per-target file hash consistent across independent jobs: {file_hash_consistent}"),
    }

    summary = {
        "task": "AGENTX_TASK_TO_AGENT006_PARALLEL_MODAL_VERIFICATION_20261028_214452",
        "solver": "AGENT006 (Claude Code Terminal), Modal app rule30-lean-verify + local Wolfram Engine",
        "honesty_label": "Lane B is comparator-style; the real comparator/lean4export did NOT run.",
        "job_count": len(results),
        "jobs_ok": sum(1 for r in results if r["ok"]),
        "total_job_elapsed_s": round(sum(r["elapsed_s"] or 0 for r in results), 1),
        "max_job_elapsed_s": max((r["elapsed_s"] or 0 for r in results), default=0),
        "builds": [{"job_id": r["job_id"], "ok": r["ok"],
                    "source_sha256": r.get("source_sha256")} for r in builds],
        "source_anchor_match": {d: (file_hash_match.get(SOURCES[d][0], {None}) ==
                                    {SOURCES[d][1]} or SOURCES[d][1] in
                                    file_hash_match.get(SOURCES[d][0], set()))
                                for d in SOURCES},
        "lane_verdicts": verdicts,
        "lane_c_hashes": lane_c,
        "outlines": outlines,
        "claim_boundary": "Standalone slice exclusions only. No Problem1/Problem2 claim. "
                          "Delta=8 NOT promoted in this task. No root edit, no commit, no push.",
    }
    (ROOT / "parallel_verification_summary.json").write_text(
        json.dumps(summary, indent=2), encoding="utf-8")

    overlap = [
        {"map_id": "R30-OV-300", "lanes": ["R30-LN-220", "R30-LN-200"],
         "shared_hashes": {"delta8_rows_csv": lane_c["delta8_rows_sha256"],
                           "delta7_rows_csv": lane_c["delta7_rows_sha256"],
                           **{f"delta{d}_source": SOURCES[d][1] for d in SOURCES}},
         "partial_established": "Same rows/leaves/counts on Wolfram and Lean sides for "
                                "Delta=5/7/8: full compiles exit 0, per-tree semantic checks "
                                f"true {trees_true}/{len(trees)}, Delta=8 per-leaf checks "
                                f"true {leaves_true}/{len(leaves)}.",
         "solver": "AGENT006 Modal cascade (rule30-lean-verify) + Wolfram Engine local reruns",
         "missing_gate": "R30-VM-050 theorem-level independent replay (comparator-style "
                         "evidence recorded; a real comparator run remains optional/OPEN)"},
        {"map_id": "R30-OV-310", "lanes": ["R30-LN-240", "R30-LN-200"],
         "shared_hashes": {f"delta{d}_source": SOURCES[d][1] for d in SOURCES},
         "partial_established": "Lean semantic checker exercised as the sole acceptance "
                                f"gate in {len(trees) + len(leaves)} independent fresh-process "
                                "jobs; no candidate generator output was accepted as proof.",
         "solver": "Lean semantic checkers (checkLeafSem / checkLeafSemD7Lift / checkLeafSemD8Lift) on Modal",
         "missing_gate": "Accepted Lean theorem per reused candidate continuation "
                         "(none generated in this task); rejected/timeout records stay outside the proof"},
        {"map_id": "R30-OV-320", "lanes": ["R30-LN-200"],
         "shared_hashes": {},
         "partial_established": "Finite slice witnesses (CertTree forests) re-verified; "
                                "shared finite-witness language confirmed only.",
         "solver": "AGENT006 (this cascade)",
         "missing_gate": "Explicit lift theorem from slice survival predicates to official "
                         "dynamics (R30-BR-140); no infinite-time persistence claim made"},
        {"map_id": "R30-OV-330", "lanes": ["R30-LN-200", "R30-LN-210"],
         "shared_hashes": {"job_results": "job_results.json (per-job stdout/stderr SHA-256)"},
         "partial_established": "Provenance chain: structured job IDs, per-job logs, and "
                                "duplicate independent SHA-256 of every source/olean/challenge "
                                f"artifact (consistent: {file_hash_consistent}).",
         "solver": "AGENT006 Modal cascade bookkeeping",
         "missing_gate": "No Rule30 dynamics claim: an explicit encoding/alignment theorem "
                         "would be required; provenance integrity alone proves nothing mathematical"},
        {"map_id": "R30-OV-340", "lanes": ["R30-LN-210"],
         "shared_hashes": {f"delta{d}_statement_text": None for d in SOURCES},
         "partial_established": "OpenAI comparator pattern copied: challenge .lean (sorry in "
                                "challenge copy only) + JSON with permitted_axioms for all 3 "
                                "theorems; replay = fresh-process kernel recheck + elaborated "
                                "statement hash + axiom audit (see challenge JSONs).",
         "solver": "AGENT006 (artifacts + Modal replay jobs)",
         "missing_gate": "A real comparator/lean4export run (did NOT run; everything honestly "
                         "labeled comparator-style). Quasi-RH 7/8 is not an ingredient."},
    ]
    for row in overlap:
        if row["map_id"] == "R30-OV-340":
            row["shared_hashes"] = {
                f"delta{d}_elaborated_statement": elaborated_sha[d] for d in SOURCES}
    (ROOT / "overlap_manifest.json").write_text(json.dumps(overlap, indent=2), encoding="utf-8")
    print(json.dumps(verdicts, indent=2))
    print(f"jobs={len(results)} ok={summary['jobs_ok']} outlines written")


if __name__ == "__main__":
    main()
