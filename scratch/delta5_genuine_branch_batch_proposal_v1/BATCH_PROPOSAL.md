# Fixed Genuine-Branch Batch Proposal v1

**Status:** proposal only. No candidate is generated, verified, trained on, committed, or pushed by this document.

## Purpose

This batch follows the successful root-2 stage-7 paired semantic comparison. It tests **complete, noncanonical `split2` continuations**, rather than replacing internal nodes with terminal leaves. The existing paired comparison at `(7, 1024, 962)` is preserved as prior evidence and is not repeated.

## Frozen scope

- Train roots only: `1, 2, 3, 5`.
- Holdout roots `6, 7` are excluded and must not be read during batch execution.
- Six selected parent states and 20 complete branch candidates.
- Only the direct two-child grammar in `batch_plan.json` is allowed.
- Each candidate is exactly three nodes and two terminal leaves at stage `s + 1`.
- Exact canonical duplicates are excluded before verification.
- No child-probe prepass, candidate retry, grammar expansion, parent expansion, or automatic follow-up batch.

## Parent selection

The six parents cover shallow, mid-depth, deep, direct-closure, and deeper-canonical-continuation situations:

| Train record | Parent `(s,M,r)` | Why included | Noncanonical split2 candidates |
|---|---|---|---:|
| `delta5_r3_s0_M8_n3` | `(0,8,3)` | Shallow asymmetric direct closure | 3 |
| `delta5_r1_s3_M64_n57` | `(3,64,57)` | Mid-depth direct closure | 3 |
| `delta5_r2_s3_M64_n34` | `(3,64,34)` | Mid-depth branch with a deeper canonical child | 4 |
| `delta5_r5_s3_M64_n53` | `(3,64,53)` | Same depth, different root/residue | 3 |
| `delta5_r2_s5_M256_n194` | `(5,256,194)` | Deeper branch before the existing paired comparison | 4 |
| `delta5_r5_s5_M256_n213` | `(5,256,213)` | Deep direct canonical closure on a different root | 3 |

The fixed witness-pair order is:

```text
(oddProbe, oddProbe)
(oddProbe, gmCollision)
(gmCollision, oddProbe)
(gmCollision, gmCollision)
```

A pair is skipped only if its complete `split2` subtree exactly equals the stored canonical continuation at that parent.

## Exact construction and checker

For a parent `(s,M,r)`, each candidate is:

```lean
.split2 s M r
  (.leaf (s + 1) (2 * M) r leftReason)
  (.leaf (s + 1) (2 * M) (r + M) rightReason)
```

The checker call is always:

```lean
checkCertTree checkLeafSem candidateTree M r
```

An execution would first evaluate that Boolean, then compile exactly one no-hypothesis theorem matching its result:

```lean
example : checkCertTree checkLeafSem candidateTree M r = true := by decide
```

or:

```lean
example : checkCertTree checkLeafSem candidateTree M r = false := by decide
```

Each attempt would preserve its serialized tree, source and harness hashes, stdout/stderr, exit codes, elapsed time, and `#print axioms` output.

## Runtime limits

- Candidate cap: **20**.
- Parent cap: **4** candidates per selected parent.
- Per-candidate aggregate deadline: **8 seconds** for evaluation plus theorem.
- One-time scratch-module setup: **60 seconds** maximum.
- Total wall-clock budget, including setup: **240 seconds**.
- Maximum Lean processes: **40**.

On any reached cap, stop without adding work.

## Interpretation and reporting

Every candidate receives one status:

- `accepted`: its exact semantic acceptance theorem compiles.
- `checker_rejected`: its exact false checker theorem compiles. This rejects only that constructed continuation.
- `timeout`: deadline elapsed without a theorem result.
- `unresolved`: non-definitive parse, configuration, unsupported-shape, or other execution failure.

For each parent, a result report must state either:

- one or more accepted constructed continuations; or
- **bounded search found no accepted continuation**.

The latter is not action-level impossibility.

Certificate size, candidate-generation work, and verification cost remain separate fields. All proposed alternatives have the same 3-node, 2-leaf, stage-`s+1` size. If more than one candidate is accepted for a parent, they are certificate-size ties. The batch creates no preference target, does not claim an improved action, and supplies no training label.

The full machine-readable batch is `batch_plan.json`.
