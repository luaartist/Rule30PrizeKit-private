# Delta=5 Proof-Attempt Dataset v1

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
