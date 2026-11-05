#!/usr/bin/env python3
"""Prepare evidence provenance and a non-executed extension proposal for Delta=5 v1.

The script reads dataset v1 and source artifacts only. It writes only this separate sidecar
and does not train, run Lean, alter proof source, or modify v1 files.
"""
from __future__ import annotations

import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path

REPO = Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private")
V1 = REPO / "scratch" / "delta5_proof_attempt_dataset_v1"
OUT = REPO / "scratch" / "delta5_proof_attempt_dataset_v1_sidecar"
LEAN = REPO / "Rule30DeltaSliceCertificateChecker.lean"
CHECKPOINT_SHA256 = "5448d253a6fb144ddd6f8b37cdcebbf7f319beb72586c145184da9607c2470aa"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_records() -> list[dict]:
    rows = []
    for name in ("train_proof_attempts.jsonl", "holdout_proof_attempts.jsonl"):
        rows.extend(json.loads(line) for line in (V1 / name).read_text(encoding="utf-8").splitlines() if line)
    return rows


def observed(record: dict) -> dict:
    return next(candidate for candidate in record["candidate_actions"] if candidate["candidate_id"] == record["observed_action_id"])


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    records = read_records()
    v1_manifest = json.loads((V1 / "manifest.json").read_text(encoding="utf-8"))
    by_root: dict[int, list[dict]] = defaultdict(list)
    for record in records:
        by_root[record["root_residue_mod_8"]].append(record)

    root_statistics = {}
    for root, rows in sorted(by_root.items()):
        actions = [observed(row) for row in rows]
        root_statistics[str(root)] = {
            "partition": rows[0]["partition"],
            "node_records": len(rows),
            "max_stage": max(row["parent_state_features"]["stage"] for row in rows),
            "observed_action_counts": dict(sorted(Counter(action["action"]["kind"] for action in actions).items())),
            "decision_state_count": sum(action["action"]["kind"] != "terminal" for action in actions),
            "terminal_leaf_count": sum(action["action"]["kind"] == "terminal" for action in actions),
        }

    nonterminal = [row for row in records if observed(row)["action"]["kind"] != "terminal"]
    untested = [candidate for row in records for candidate in row["candidate_actions"] if candidate["evaluation_status"] == "untested"]
    v1_hashes = {path.name: {"bytes": path.stat().st_size, "sha256": digest(path)} for path in sorted(V1.iterdir()) if path.is_file()}
    lean_hash_before = v1_manifest["source_hashes"][str(LEAN)]["sha256"]
    lean_hash_after = digest(LEAN)

    sidecar = {
        "sidecar_version": "delta5-v1-provenance-preparation-v1",
        "scope": "Provenance and preparation only. Dataset v1 remains immutable and is not rewritten.",
        "dataset_v1": {
            "location": str(V1),
            "artifact_hashes": v1_hashes,
            "record_count": len(records),
            "frozen_split": {"train_roots": list(range(6)), "holdout_roots": [6, 7]},
        },
        "root_statistics": root_statistics,
        "capability_assessment": {
            "decision_states": len(nonterminal),
            "observed_actions": len(nonterminal),
            "untested_alternatives": len(untested),
            "conclusion": "Each decision state has exactly one tested observed action. Dataset v1 supports canonical-certificate imitation only; it does not support action-choice improvement because it has no tested competing action at a decision state.",
            "ranking_restriction": "The v1 rule 'rank only tested actions' leaves one eligible action at each decision state. It is a safety gate, not a comparative action-selection signal.",
        },
        "evidence_provenance": {
            "structural_python_replay": {
                "scope": "all 116 extracted CertTree nodes",
                "producer": "scratch/delta5_proof_attempt_dataset_v1/extract_dataset.py",
                "evidence": "Python parser/replayer checked parent expected (M,r) transitions, terminal membership in delta5TerminalLeafOk, all eight root subtrees, and equality of the Lean-tree and CSV state multisets.",
                "outcome": "passed",
                "claim_boundary": "This is a structural replay of source syntax and delta5TerminalLeafOk membership. It did not execute Lean and it did not execute checkLeafSem.",
            },
            "prior_lean_kernel_checkpoint": {
                "scope": "Rule30DeltaSliceCertificateChecker.lean at the preserved checkpoint hash",
                "evidence": "Prior session evidence recorded Lean 4.35.0 EXIT=0 and SHA-256 before/after equal to the preserved checkpoint; this sidecar does not rerun the compilation.",
                "source_hash": CHECKPOINT_SHA256,
                "claim_boundary": "This is recorded prior kernel evidence, not an outcome produced by the Python extractor or this sidecar.",
            },
            "semantic_checkLeafSem_evidence": {
                "source_definitions": ["checkLeafSem", "checkLeafSem_sound", "delta5_forest_sem_valid", "delta5_slice_complete_exclusion"],
                "source_statement": "delta5_forest_sem_valid proves checkMod8Forest checkLeafSem delta5Tree0 ... delta5Tree7 = true by decide; checkLeafSem_sound supplies the semantic leaf-soundness bridge.",
                "record_level_status_in_v1": "not attached",
                "claim_boundary": "No v1 row may report its Python local_replay_value as a Lean semantic result. The semantic evidence is forest-level source/kernel evidence and must be rerun or independently recorded per candidate for a future extension.",
            },
        },
        "source_hash_reconciliation": {
            "lean_hash_recorded_before_v1_extraction": lean_hash_before,
            "lean_hash_current_after_v1_extraction": lean_hash_after,
            "preserved_proof_checkpoint": CHECKPOINT_SHA256,
            "all_equal": lean_hash_before == lean_hash_after == CHECKPOINT_SHA256,
        },
        "stage_reconciliation": {
            "correction": "The earlier statement that training roots reached only stage 5 is false for the frozen v1 split. Train root 1 reaches stage 6, root 2 reaches stage 8, and root 5 reaches stage 6. The stage-7 root-2 example is therefore consistent with v1; its observed step1 leads to a stage-8 terminal leaf.",
            "holdout_depths": "Root 6 reaches stage 12 and root 7 reaches stage 13.",
        },
        "delta6": "Not part of v1 or this sidecar. Any Delta=6 transfer task requires its own verified semantic-checker connection.",
    }
    (OUT / "evidence_provenance.json").write_text(json.dumps(sidecar, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    proposal = """# Bounded Training-Only Extension Proposal (Not Executed)

## Purpose and boundary

This is a proposal to add **tested competing actions** for the frozen Delta=5 train roots `0..5`. It does not train a model, alter any Lean proof, execute a checker, inspect holdout outcomes for tuning, commit, or push.

Dataset v1 remains immutable. New results belong in a new versioned extension directory and must reference the v1 hashes in `evidence_provenance.json`.

## Why v1 is insufficient for action-choice learning

V1 has 57 decision states and exactly 57 observed actions. Its 114 other action entries are explicitly untested. With the rule that only tested actions may be ranked, each decision state has one eligible action. That supports imitation of the canonical certificate, but it cannot teach a policy to improve an action choice.

## Proposed bounded candidate generation

Apply only to training roots `0..5`; never generate or select from roots `6` or `7` during development.

For each of the 25 train decision states:

1. Retain the canonical action as an immutable baseline.
2. Generate at most **two noncanonical candidate CertTree continuations** from the grammar `{step1, split2, split4, leaf(oddProbe), leaf(gmCollision)}`.
3. Bound each continuation to a maximum of **15 nodes**, maximum of **two stages beyond its parent**, and no more than **four terminal leaves**.
4. Enforce the expected root `(M, r)` and the exact child-state arithmetic used by `checkCertTree`.
5. Stop after **50 noncanonical candidates total**, regardless of how many candidates remain.

The candidate generator must serialize the full candidate subtree and use parent-state features only for future policy inputs. It must not derive features from descendants, semantic results, or holdout data.

## Required evidence for every candidate

Each candidate must carry three independent records:

- **Structural record:** source tree text/JSON, parent `(stage, M, r)`, child states, and `treeNodeCount` / leaf count / maximum stage.
- **Semantic check record:** exact Lean harness source and SHA-256, Lean toolchain version, source checker hash, exit code, elapsed time, and whether a theorem of the form `example : checkCertTree checkLeafSem candidate M r = true := by decide` compiled.
- **Outcome class:** one of `valid`, `invalid`, `timeout`, or `unresolved`; never infer a class from Python structural replay.

Definitions:

- `valid`: the bounded Lean harness compiles the candidate semantic-check theorem with `by decide` under the fixed source hash.
- `invalid`: the semantic checker evaluates to `false` under the fixed harness and source hash. Preserve the false result and do not turn it into a theorem.
- `timeout`: the harness exceeds the per-candidate deadline. Record no Boolean result.
- `unresolved`: parse failure, unsupported action shape, toolchain/configuration failure, resource failure, or any result other than a definitive true/false semantic evaluation.

`invalid`, `timeout`, and `unresolved` candidates are excluded from training targets and from action selection. They remain audit records.

## Budget and reproducibility controls

- At most 50 noncanonical candidates.
- At most 5 seconds per candidate semantic harness.
- At most 10 minutes total checker wall time.
- Fixed candidate enumeration seed and lexical enumeration order.
- Fixed train roots `{0,1,2,3,4,5}` and sealed holdout roots `{6,7}`.
- No retry that changes candidate parameters after seeing a holdout result.
- Record the exact source, dataset-v1, harness, and output hashes.

## Selection and later training contract

Only after candidate generation ends, and only if a decision state has at least two `valid` actions:

1. Filter candidates by `outcome_class == valid`.
2. Compute a deterministic target using lexicographic measured cost: lower subtree node count, then lower leaf count, then lower maximum stage, then canonical action ID as a final tie-breaker.
3. A newly trained scalar policy may score each valid candidate as `score(parent_state_features, action_descriptor, measured_structural_cost)`.
4. The semantic outcome itself is a gate, not a model feature. A policy cannot select `invalid`, `timeout`, or `unresolved` candidates.

This produces a comparative supervised target without pretending that untested actions are labels. The recovered EEG exports remain excluded because their original channel contracts are incompatible with proof-state features.

## Evaluation boundary

Holdout roots `6` and `7` are evaluated exactly once after a training configuration is frozen. They may not contribute candidates, labels, hyperparameter choices, prompt changes, pruning rules, or tie-break changes. Delta=6 remains a later transfer test and requires a separate verified semantic-checker connection.
"""
    (OUT / "bounded_training_extension_proposal.md").write_text(proposal, encoding="utf-8", newline="\n")
    print(json.dumps({"sidecar": str(OUT), "all_hashes_equal": sidecar["source_hash_reconciliation"]["all_equal"], "root_statistics": root_statistics}, indent=2))


if __name__ == "__main__":
    main()
