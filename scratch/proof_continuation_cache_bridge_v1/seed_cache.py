#!/usr/bin/env python3
"""Seed the portable cache from two accepted paired-smoke continuations."""
from __future__ import annotations

import base64
import json
import re
from pathlib import Path

from proof_continuation_cache import AcceptedContinuation, EvidenceFile, ExactStateKey, ProofContinuationCache, StructuralCost, VerificationCost, file_hash

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
REPOS = REPO.parent
SMOKE = REPO / "scratch" / "delta5_branching_smoke_r2_s7_v1"
CHECKER = REPO / "Rule30DeltaSliceCertificateChecker.lean"
SMOKE_RESULTS = SMOKE / "smoke_results.jsonl"
CHECKER_SNAPSHOT = SMOKE / "LeanSource" / "Rule30DeltaSliceCertificateChecker.lean"
CHECKER_MODULE = SMOKE / "LeanSource" / "Rule30DeltaSliceCertificateChecker.olean"
SPRINGBOARD_LAUNCHER = REPOS / "springboard" / "runs" / "recurrent_d3" / "20260920T063451Z_2acbd4a3" / "launcher.py"
TRANS_PLANCKIAN_SIMULATOR = REPOS / "website_documentation_and_review_notes_gitignored" / "AI_DEBATE_FRAMEWORK-20261027T082510Z-1-001" / "AI_DEBATE_FRAMEWORK" / "trans_planckian_physics_paper" / "trans_planckian_simulator.py"


def theorem_name(path: Path) -> str:
    match = re.search(r"theorem\s+([A-Za-z0-9_]+)\s*:", path.read_text(encoding="utf-8"))
    if not match:
        raise ValueError(f"no theorem name found in {path}")
    return match.group(1)


def evidence_paths(record: dict) -> dict[str, Path]:
    diagnostics = record["diagnostics"]
    return {
        "lean_theorem": SMOKE / diagnostics["theorem_harness"],
        "theorem_stdout": SMOKE / diagnostics["theorem_stdout"],
        "theorem_stderr": SMOKE / diagnostics["theorem_stderr"],
        "checker_evaluation": SMOKE / diagnostics["eval_stdout"],
        "checker_source_snapshot": CHECKER_SNAPSHOT,
        "checker_module": CHECKER_MODULE,
    }


def make_continuation(record: dict, key: ExactStateKey) -> AcceptedContinuation:
    paths = evidence_paths(record)
    cost = record["structural_cost"]
    timing = record["verification_cost"]
    return AcceptedContinuation(
        state_key_id=key.key_id,
        exact_state=key.__dict__,
        checker_source_sha256=key.checker_source_sha256,
        candidate_name=record["id"],
        tree=record["serialized_tree"],
        theorem_name=theorem_name(paths["lean_theorem"]),
        acceptance_expression=f"checkCertTree checkLeafSem smokeTree {key.modulus} {key.residue} = true",
        checker_boolean=record["checker_boolean"] == "true",
        status=record["status"],
        structural_cost=StructuralCost(cost["node_count"], cost["leaf_count"], cost["max_stage"]),
        verification_cost=VerificationCost(timing["eval_ms"], timing["theorem_ms"]),
        evidence=tuple(EvidenceFile.from_path(role, path, base=REPO) for role, path in paths.items()),
        embedded_evidence_b64={role: base64.b64encode(paths[role].read_bytes()).decode("ascii") for role in ("lean_theorem", "theorem_stdout", "theorem_stderr")},
        toolchain={
            "lean_version": "4.35.0",
            "lean_commit": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
            "checker_module_sha256": file_hash(CHECKER_MODULE),
            "checker_source_snapshot_sha256": file_hash(CHECKER_SNAPSHOT),
        },
        generation={
            "source": "delta5_branching_smoke_r2_s7_v1",
            "kind": record["kind"],
            "selected_child_witnesses": record.get("selected_child_witnesses"),
            "finite_scope": "one train parent; exact constructed continuation only",
        },
        recurrent_metadata={
            "bridge_role": "optional metadata only; not part of semantic acceptance",
            "compatible_state_interface": "exact (problem, stage, modulus, residue, checker hash)",
            "suggested_resume_fields": ["state_key_id", "selected_continuation_id", "stream_position", "reservoir_state_digest", "reservoir_parameters", "component_hashes"],
            "external_state_adapters": {
                "springboard_reservoir": {
                    "source_sha256": file_hash(SPRINGBOARD_LAUNCHER),
                    "status": "metadata contract only",
                },
                "trans_planckian_state_machine": {
                    "source_sha256": file_hash(TRANS_PLANCKIAN_SIMULATOR),
                    "status": "metadata contract only; physical claims not imported",
                    "required_resume_fields": [
                        "adapter_schema_version", "step_index", "time", "dt", "temperature", "G_t", "energy", "entropy",
                        "particles", "particle_dtype", "particle_shape", "numpy_bit_generator", "numpy_rng_state",
                        "model_parameters", "history_policy", "state_payload_sha256",
                    ],
                },
            },
        },
    )


def main() -> None:
    checker_hash = file_hash(CHECKER)
    if file_hash(CHECKER_SNAPSHOT) != checker_hash:
        raise ValueError("executed checker source snapshot differs from current proof checkpoint")
    module_hash = file_hash(CHECKER_MODULE)
    lean_version = "4.35.0"
    lean_commit = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
    key = ExactStateKey("rule30-delta5", 7, 1024, 962, "checkCertTree/checkLeafSem", checker_hash, module_hash, lean_version, lean_commit, "none")
    cache = ProofContinuationCache(checker_hash, module_hash, lean_version, lean_commit, recurrent_metadata={
        "inspiration": "Springboard reservoir and Vessel multi-value persistent cache",
        "semantic_boundary": "external/recurrent metadata never changes Lean acceptance",
        "springboard_launcher_sha256": file_hash(SPRINGBOARD_LAUNCHER),
        "trans_planckian_simulator_sha256": file_hash(TRANS_PLANCKIAN_SIMULATOR),
    })
    records = [json.loads(line) for line in SMOKE_RESULTS.read_text(encoding="utf-8").splitlines() if line]
    wanted = {"baseline_canonical_step1", "assembled_split2_alternative"}
    selected = [record for record in records if record["id"] in wanted]
    if {record["id"] for record in selected} != wanted:
        raise ValueError("accepted paired smoke records are incomplete")
    inserted = []
    for record in selected:
        continuation = make_continuation(record, key)
        inserted.append({"name": record["id"], "continuation_id": cache.put(key, continuation, evidence_base=REPO)})
    cache_path = HERE / "portable_continuation_cache.json"
    cache.save(cache_path)
    ranked = cache.lookup(key, current_checker_source_path=CHECKER, current_checker_module_path=CHECKER_MODULE, lean_version=lean_version, lean_commit=lean_commit)
    manifest = {
        "schema": "proof-continuation-cache-seed-v1.1",
        "exact_state_key": key.__dict__, "key_id": key.key_id, "inserted": inserted,
        "rank_order": [item.candidate_name for item in ranked], "best": ranked[0].candidate_name,
        "source_hashes": {
            "lean_checker": checker_hash, "paired_smoke_results": file_hash(SMOKE_RESULTS),
            "checker_olean_executed": file_hash(CHECKER_MODULE), "springboard_recurrent_launcher": file_hash(SPRINGBOARD_LAUNCHER),
            "trans_planckian_simulator": file_hash(TRANS_PLANCKIAN_SIMULATOR),
        },
        "claims": {
            "lean_evidence": "two particular exact checker equations were proved in the embedded paired-smoke theorem artifacts",
            "python_tests": "finite cache serialization, integrity, key binding, invalidation, and ranking behavior",
            "not_claimed": "the Python cache is not Lean-proved; external research physics and infinite-memory claims are not imported",
        },
    }
    (HERE / "seed_manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({"cache": str(cache_path), "entries": cache.entry_count(), "groups": cache.group_count(), "rank_order": manifest["rank_order"], "best": manifest["best"]}, indent=2))


if __name__ == "__main__":
    main()
