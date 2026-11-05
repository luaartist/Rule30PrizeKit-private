# Bounded Training-Only Extension Proposal (Not Executed)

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
