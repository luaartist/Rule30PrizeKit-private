# Independent Audit Report

## Verdict

`AUDIT_PASS`: the final independent closure audit found no remaining high- or medium-severity correctness defect.

## Verified implementation properties

- Exact state keys bind problem, `(stage, modulus, residue)`, checker name, checker source SHA-256, executed `.olean` SHA-256, and Lean version/commit.
- Each continuation carries the full exact state and must match its key and serialized tree root.
- Strict recursive schemas reject hidden children, unknown fields, wrong constructor arity, invalid reasons, negative coordinates, and zero modulus.
- Structural cost is recomputed from the full tree.
- The canonical Lean constructor expression regenerated from the JSON tree must occur in the embedded theorem source.
- The acceptance expression is derived from the exact state, not accepted from the caller.
- Only `accepted` / Boolean `true` continuations can enter the reusable cache.
- Embedded theorem/stdout/stderr bytes are SHA-256 checked; external evidence paths are POSIX-relative, bundle-confined, and hash verified.
- Checker source/module evidence and Lean toolchain identity are cross-bound.
- Lookup hashes current source and module paths and rejects source, module, version, or commit changes.
- Ranking is deterministic by structural cost then continuation content hash; measured verification time cannot alter preference.

## Test evidence

```text
SEED_EXIT=0
TEST_EXIT=0
16 tests passed
unit-test runtime: 1.313 s
combined recorded command runtime: 2.107 s
```

The cache contains two exact Lean-accepted continuations at train state `(7,1024,962)`. Ranking returns the 2-node canonical `step1` before the 3-node constructed `split2`.

## Trans-Planckian research boundary

The downloaded simulator is integrated only as a metadata adapter contract. No physical claim is imported into Lean acceptance. The adapter lists the state, particle payload, model parameters, NumPy bit-generator/RNG state, history policy, schema version, and payload digest needed for a future deterministic snapshot/restore implementation.

The 365-day screenshot represents a finite `GraphDistance[...,365,...]` visualization. It is not evidence of a limit or invariant at arbitrary natural-number time.

## What is proved versus tested

- **Lean-proved:** the two exact checker equations carried by the paired-smoke theorem artifacts.
- **Locally tested:** Python serialization, evidence integrity, exact lookup, source/build invalidation, collision safety, strict tree schemas, deduplication, and deterministic ranking.
- **Not proved:** the Python cache implementation itself, infinite memory capacity, a bounded quotient of `StageState`, or a new Rule-30 theorem.

## Modal decision

Modal is not justified for this version. The unresolved questions are mathematical invariant design and future scale testing, not compute availability. Local deterministic tests answer the current bridge contract directly.

## Remaining low-priority limitations

- Hashes are tamper-evident, not signed attestations.
- Cache loading validates carried evidence but does not replay Lean automatically.
- The test suite regenerates the cache before testing.
- The external-state adapters are contracts, not implemented snapshot/restore engines.
