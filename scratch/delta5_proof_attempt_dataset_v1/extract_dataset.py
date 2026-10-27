#!/usr/bin/env python3
"""Extract a bounded, inspectable Delta=5 proof-attempt dataset without training.

This script reads source artifacts only. It writes derived outputs under its own scratch
folder and never writes to the recovered Mutagen exports or Lean checker.
"""
from __future__ import annotations

import csv
import hashlib
import json
import math
import re
from collections import Counter
from pathlib import Path
from typing import Any

ROOT = Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private")
OUT = ROOT / "scratch" / "delta5_proof_attempt_dataset_v1"
LEAN = ROOT / "Rule30DeltaSliceCertificateChecker.lean"
CSV = ROOT / "certificates" / "delta5_stage0_to_13_full_tree_wl.csv"
EXPORTS = [
    Path(r"D:\00_MUTAGEN_GANK_CHALLENGE_1\00_MUTAGEN_GANK_CHALLENGE_1\evolved_challenge1_forest_50forests.py"),
    Path(r"D:\00_MUTAGEN_GANK_CHALLENGE_1\00_MUTAGEN_GANK_CHALLENGE_1\evolved_challenge1_forest_2187forests.py"),
]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def channel_summary(path: Path) -> dict[str, Any]:
    channels = sorted({int(x) for x in re.findall(r"x\[(\d+)\]", path.read_text(encoding="utf-8"))})
    return {
        "distinct_channels": channels,
        "min_channel": min(channels),
        "max_channel": max(channels),
        "channels_above_15": [x for x in channels if x > 15],
        "requires_minimum_vector_length": max(channels) + 1,
    }


def tokenize_tree(text: str) -> list[str]:
    return re.findall(r"\.(?:leaf|step1|split2|split4|oddProbe|gmCollision)|\d+", text)


def parse_tree(tokens: list[str], index: int = 0) -> tuple[dict[str, Any], int]:
    kind = tokens[index]
    index += 1
    if kind == ".leaf":
        stage, modulus, residue = map(int, tokens[index:index + 3])
        reason = tokens[index + 3][1:]
        return {"kind": "leaf", "stage": stage, "modulus": modulus, "residue": residue, "reason": reason}, index + 4
    if kind == ".step1":
        stage, modulus, residue = map(int, tokens[index:index + 3])
        child, index = parse_tree(tokens, index + 3)
        return {"kind": "step1", "stage": stage, "modulus": modulus, "residue": residue, "children": [child]}, index
    if kind == ".split2":
        stage, modulus, residue = map(int, tokens[index:index + 3])
        left, index = parse_tree(tokens, index + 3)
        right, index = parse_tree(tokens, index)
        return {"kind": "split2", "stage": stage, "modulus": modulus, "residue": residue, "children": [left, right]}, index
    if kind == ".split4":
        stage, modulus, residue = map(int, tokens[index:index + 3])
        children = []
        index += 3
        for _ in range(4):
            child, index = parse_tree(tokens, index)
            children.append(child)
        return {"kind": "split4", "stage": stage, "modulus": modulus, "residue": residue, "children": children}, index
    raise ValueError(f"unexpected token {kind!r} at {index - 1}")


def extract_trees(lean: str) -> dict[int, dict[str, Any]]:
    pattern = re.compile(r"def delta5Tree([0-7]) : CertTree :=\s*(.*?)(?=\ndef delta5Tree[0-7] : CertTree|\n/-- Exact verification)", re.S)
    trees: dict[int, dict[str, Any]] = {}
    for match in pattern.finditer(lean):
        root = int(match.group(1))
        tokens = tokenize_tree(match.group(2))
        tree, end = parse_tree(tokens)
        if end != len(tokens):
            raise ValueError(f"unparsed tokens in delta5Tree{root}: {tokens[end:]}")
        trees[root] = tree
    if set(trees) != set(range(8)):
        raise ValueError(f"expected 8 roots, got {sorted(trees)}")
    return trees


def extract_leaf_ok(lean: str) -> set[tuple[int, int, int, str]]:
    block = re.search(r"def delta5TerminalLeafOk.*?match stage, M, r, reason with(.*?)(?=\ndef delta5Tree0)", lean, re.S)
    if not block:
        raise ValueError("delta5TerminalLeafOk mapping not found")
    return {
        (int(stage), int(modulus), int(residue), reason)
        for stage, modulus, residue, reason in re.findall(
            r"\|\s*(\d+),\s*(\d+),\s*(\d+),\s*\.(oddProbe|gmCollision)\s*=>\s*true", block.group(1)
        )
    }


def stats(node: dict[str, Any]) -> dict[str, int]:
    if node["kind"] == "leaf":
        return {"node_count": 1, "leaf_count": 1, "max_stage": node["stage"]}
    child_stats = [stats(c) for c in node["children"]]
    return {
        "node_count": 1 + sum(x["node_count"] for x in child_stats),
        "leaf_count": sum(x["leaf_count"] for x in child_stats),
        "max_stage": max([node["stage"]] + [x["max_stage"] for x in child_stats]),
    }


def check_subtree(node: dict[str, Any], expected_modulus: int, expected_residue: int, leaf_ok: set[tuple[int, int, int, str]]) -> bool:
    if node["modulus"] != expected_modulus or node["residue"] != expected_residue:
        return False
    if node["kind"] == "leaf":
        return (node["stage"], node["modulus"], node["residue"], node["reason"]) in leaf_ok
    if node["kind"] == "step1":
        return check_subtree(node["children"][0], expected_modulus, expected_residue, leaf_ok)
    if node["kind"] == "split2":
        return check_subtree(node["children"][0], 2 * expected_modulus, expected_residue, leaf_ok) and check_subtree(node["children"][1], 2 * expected_modulus, expected_residue + expected_modulus, leaf_ok)
    if node["kind"] == "split4":
        return all(check_subtree(child, 4 * expected_modulus, expected_residue + j * expected_modulus, leaf_ok) for j, child in enumerate(node["children"]))
    raise ValueError(node["kind"])


def action_descriptor(kind: str) -> dict[str, Any]:
    if kind == "leaf":
        return {"kind": "terminal", "arity": 0, "modulus_multiplier": 1}
    return {
        "kind": kind,
        "arity": {"step1": 1, "split2": 2, "split4": 4}[kind],
        "modulus_multiplier": {"step1": 1, "split2": 2, "split4": 4}[kind],
    }


def build_features(node: dict[str, Any], root_residue: int, csv_by_state: dict[tuple[int, int, int], dict[str, str]]) -> dict[str, Any]:
    state = (node["stage"], node["modulus"], node["residue"])
    source_row = csv_by_state.get(state)
    if source_row is None:
        raise ValueError(f"certificate CSV has no row for state {state}")
    prefix = source_row["u_prefix"]
    if node["modulus"] <= 0 or node["modulus"] & (node["modulus"] - 1):
        raise ValueError(f"modulus is not a power of two: {node['modulus']}")
    return {
        "stage": node["stage"],
        "modulus": node["modulus"],
        "residue": node["residue"],
        "root_residue_mod_8": root_residue,
        "log2_modulus": int(math.log2(node["modulus"])),
        "residue_over_modulus": node["residue"] / node["modulus"],
        "residue_parity": node["residue"] % 2,
        "residue_mod_4": node["residue"] % 4,
        "current_delta_odd": int(source_row["delta_odd"]),
        "current_delta_even": int(source_row["delta_even"]),
        "current_period_certified": int(source_row["depth_period_certified"]),
        "prefix_bits": prefix,
        "prefix_length": len(prefix),
        "prefix_ones": prefix.count("1"),
        "prefix_ones_density": prefix.count("1") / len(prefix),
        "last_prefix_bit": int(prefix[-1]),
        "previous_prefix_bit": int(prefix[-2]) if len(prefix) > 1 else None,
        "prefix_has_adjacent_ones": "11" in prefix,
    }


def observed_candidate(node: dict[str, Any], leaf_ok: set[tuple[int, int, int, str]]) -> dict[str, Any]:
    result = {
        "candidate_id": f"observed_{node['kind']}",
        "observed_in_delta5_certificate": True,
        "evaluation_status": "tested",
        "action": action_descriptor(node["kind"]),
        "actual_candidate_subtree": node if node["kind"] == "leaf" else {"children": node["children"]},
        "measured_cost": {
            "subtree": stats(node),
            "incremental_children_node_count": 0 if node["kind"] == "leaf" else sum(stats(c)["node_count"] for c in node["children"]),
            "incremental_children_leaf_count": 0 if node["kind"] == "leaf" else sum(stats(c)["leaf_count"] for c in node["children"]),
        },
    }
    if node["kind"] == "leaf":
        result["checker_outcome"] = {
            "local_replay_value": (node["stage"], node["modulus"], node["residue"], node["reason"]) in leaf_ok,
            "source_checker": "delta5TerminalLeafOk",
            "terminal_reason": node["reason"],
        }
    else:
        result["checker_outcome"] = {
            "local_replay_value": check_subtree(node, node["modulus"], node["residue"], leaf_ok),
            "source_checker": "checkCertTree(delta5TerminalLeafOk, subtree, expectedM, expectedR)",
            "kernel_certificate_theorem": "delta5_forest_valid",
        }
    return result


def untested_candidate(kind: str) -> dict[str, Any]:
    return {
        "candidate_id": f"untested_{kind}",
        "observed_in_delta5_certificate": False,
        "evaluation_status": "untested",
        "action": action_descriptor(kind),
        "actual_candidate_subtree": None,
        "checker_outcome": None,
        "measured_cost": None,
        "note": "Not represented at this parent state in the frozen Delta=5 certificate. It has no inferred label, outcome, or cost.",
    }


def status_for(node: dict[str, Any]) -> str:
    if node["kind"] != "leaf":
        return "survives"
    return "eliminated_odd_probe" if node["reason"] == "oddProbe" else "eliminated_GM_collision"


def visit(node: dict[str, Any], root: int, csv_by_state: dict[tuple[int, int, int], dict[str, str]], leaf_ok: set[tuple[int, int, int, str]], records: list[dict[str, Any]], all_states: list[tuple[int, int, int, str]]) -> None:
    actual = observed_candidate(node, leaf_ok)
    action_kinds = ["step1", "split2", "split4"] if node["kind"] != "leaf" else []
    candidates = [actual] + [untested_candidate(k) for k in action_kinds if k != node["kind"]]
    state = (node["stage"], node["modulus"], node["residue"])
    records.append({
        "record_type": "proof_attempt",
        "schema_version": "delta5-proof-attempt-v1",
        "record_id": f"delta5_r{root}_s{node['stage']}_M{node['modulus']}_n{node['residue']}",
        "partition": "train" if root <= 5 else "holdout",
        "root_residue_mod_8": root,
        "parent_state_features": build_features(node, root, csv_by_state),
        "candidate_actions": candidates,
        "observed_action_id": actual["candidate_id"],
        "policy_use": {
            "status": "dataset_only_no_training_or_execution",
            "selection_contract": "A future new policy scores each candidate separately with score(parent_state_features, action_descriptor). It may rank only actions with evaluation_status='tested'; untested actions remain unlabeled and cannot be selected for certificate execution from this dataset.",
            "scalar_output_interpretation": "Higher scalar score means a preferred tested action under a future, separately approved policy. Ties must use the deterministic order terminal, step1, split2, split4.",
            "original_export_reuse": "prohibited_for_this_dataset: recovered exports require their own original EEG channel space and are not invoked or remapped.",
        },
        "source": {
            "delta": 5,
            "lean_definition": f"delta5Tree{root}",
            "lean_checker": "Rule30DeltaSliceCertificateChecker.lean",
            "certificate_csv": "certificates/delta5_stage0_to_13_full_tree_wl.csv",
        },
    })
    all_states.append((node["stage"], node["modulus"], node["residue"], status_for(node)))
    for child in node.get("children", []):
        visit(child, root, csv_by_state, leaf_ok, records, all_states)


def write_json(path: Path, value: Any) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    lean_text = LEAN.read_text(encoding="utf-8")
    trees = extract_trees(lean_text)
    leaf_ok = extract_leaf_ok(lean_text)
    with CSV.open(newline="", encoding="utf-8") as handle:
        csv_rows = list(csv.DictReader(handle))
    csv_by_state = {(int(r["stage"]), int(r["n_modulus"]), int(r["n_residue"])): r for r in csv_rows}
    if len(csv_by_state) != len(csv_rows):
        raise ValueError("certificate CSV has duplicate state rows")

    records: list[dict[str, Any]] = []
    all_states: list[tuple[int, int, int, str]] = []
    root_checks: dict[str, bool] = {}
    for root, tree in trees.items():
        root_checks[str(root)] = check_subtree(tree, 8, root, leaf_ok)
        visit(tree, root, csv_by_state, leaf_ok, records, all_states)

    csv_states = [(int(r["stage"]), int(r["n_modulus"]), int(r["n_residue"]), r["status"]) for r in csv_rows]
    if Counter(all_states) != Counter(csv_states):
        missing = list((Counter(csv_states) - Counter(all_states)).elements())[:5]
        extra = list((Counter(all_states) - Counter(csv_states)).elements())[:5]
        raise ValueError(f"Lean tree / CSV state mismatch; missing={missing}, extra={extra}")
    if len(records) != 116 or sum(stats(t)["node_count"] for t in trees.values()) != 116:
        raise ValueError("bounded certificate size is not 116 nodes")
    if len(leaf_ok) != 59:
        raise ValueError(f"expected 59 terminal leaves, found {len(leaf_ok)}")
    if not all(root_checks.values()):
        raise ValueError(f"subtree replay failed: {root_checks}")

    train = [r for r in records if r["partition"] == "train"]
    holdout = [r for r in records if r["partition"] == "holdout"]
    if {r["root_residue_mod_8"] for r in train} != set(range(6)):
        raise ValueError("train split is not roots 0..5")
    if {r["root_residue_mod_8"] for r in holdout} != {6, 7}:
        raise ValueError("holdout split is not roots 6,7")
    if set(r["record_id"] for r in train) & set(r["record_id"] for r in holdout):
        raise ValueError("train and holdout record IDs overlap")

    def dump_jsonl(path: Path, values: list[dict[str, Any]]) -> None:
        with path.open("w", encoding="utf-8", newline="\n") as handle:
            for value in values:
                handle.write(json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n")

    dump_jsonl(OUT / "train_proof_attempts.jsonl", train)
    dump_jsonl(OUT / "holdout_proof_attempts.jsonl", holdout)

    source_hashes = {
        str(LEAN): {"bytes": LEAN.stat().st_size, "sha256": sha256(LEAN)},
        str(CSV): {"bytes": CSV.stat().st_size, "sha256": sha256(CSV)},
    }
    export_hashes = {
        str(path): {"bytes": path.stat().st_size, "sha256": sha256(path), "channel_usage": channel_summary(path)}
        for path in EXPORTS
    }
    counts = {
        "total_records": len(records),
        "train_records": len(train),
        "holdout_records": len(holdout),
        "terminal_records": sum(r["observed_action_id"] == "observed_leaf" for r in records),
        "step1_records": sum(r["observed_action_id"] == "observed_step1" for r in records),
        "split2_records": sum(r["observed_action_id"] == "observed_split2" for r in records),
        "split4_records": sum(r["observed_action_id"] == "observed_split4" for r in records),
        "terminal_reasons": Counter(r["candidate_actions"][0]["checker_outcome"].get("terminal_reason", "not_terminal") for r in records),
    }
    validation = {
        "schema_version": "delta5-proof-attempt-v1",
        "bounded_node_count_matches_lean_theorem": len(records) == 116,
        "terminal_leaf_count_matches_lean_comment": len(leaf_ok) == 59,
        "local_checker_replay_all_roots": root_checks,
        "lean_tree_and_csv_state_multisets_match": Counter(all_states) == Counter(csv_states),
        "frozen_split": {"train_roots": list(range(6)), "holdout_roots": [6, 7], "record_id_overlap": False},
        "all_observed_candidate_outcomes_true": all(r["candidate_actions"][0]["checker_outcome"]["local_replay_value"] for r in records),
        "untested_alternatives_have_no_assumed_outcome": all(
            c["checker_outcome"] is None and c["measured_cost"] is None
            for r in records for c in r["candidate_actions"] if c["evaluation_status"] == "untested"
        ),
        "original_exports_not_used_as_policy_inputs": True,
        "delta6_status": "not included; requires its own verified semantic-checker connection before a transfer dataset is created",
    }
    manifest = {
        "dataset": "bounded Delta=5 proof-attempt transitions",
        "schema_version": "delta5-proof-attempt-v1",
        "generation": "static source extraction only; no model training, policy invocation, or pilot execution",
        "source_hashes": source_hashes,
        "preserved_original_mutagen_exports": export_hashes,
        "counts": counts,
        "outputs": ["train_proof_attempts.jsonl", "holdout_proof_attempts.jsonl", "manifest.json", "validation.json", "README.md", "extract_dataset.py"],
        "frozen_partition_rule": "root residue modulo 8 in {0,1,2,3,4,5} => train; {6,7} => holdout",
    }
    write_json(OUT / "manifest.json", manifest)
    write_json(OUT / "validation.json", validation)
    (OUT / "README.md").write_text("""# Delta=5 Proof-Attempt Dataset v1

This scratch artifact is a bounded extraction of the 116-node `CertTree` forest encoded in `Rule30DeltaSliceCertificateChecker.lean`. It is **not** a training run, pilot, learned policy, or claim of transfer to Delta=6.

## Files

- `train_proof_attempts.jsonl`: roots `0..5` only.
- `holdout_proof_attempts.jsonl`: roots `6..7` only.
- `manifest.json`: source and recovered-export hashes plus counts.
- `validation.json`: extraction and partition checks.
- `extract_dataset.py`: dependency-free reproducer.

## Record schema

Each JSONL row is a `proof_attempt` containing:

- `parent_state_features`: only properties of the current certificate node and its current prefix. It contains no selected action result, descendant state, or future probe.
- `candidate_actions`: one observed action with its actual tree subtree, independent local replay outcome, and structural cost. Action kinds that were not represented at that parent state are included as `evaluation_status: "untested"`, with `checker_outcome` and `measured_cost` set to `null`.
- `policy_use`: an explicit future-policy contract. A newly trained scalar tree would score `score(parent_state_features, action_descriptor)` once per candidate and rank only tested candidates. The recovered EEG exports are not invoked, padded, remapped, or treated as compatible.

## Original export separation

The recovered original exports are preserved in place and hashed in `manifest.json`. Their source code indexes EEG channels above 15, so they require their original channel space. This dataset exposes named proof-state features for a possible **newly trained** policy only; it does not present those features as compatible input to the old exports.

## Holdout rule

The split is frozen by root residue before any training: roots `0..5` are train and roots `6,7` are holdout. The output files are separate so no holdout outcomes are present in the train JSONL.

## Delta=6

Delta=6 is not included. A future transfer evaluation must first establish a dedicated verified semantic-checker connection for that slice.
""", encoding="utf-8", newline="\n")
    print(json.dumps({"counts": counts, "validation": validation, "output": str(OUT)}, indent=2, default=dict))


if __name__ == "__main__":
    main()
