# Proof-Carrying Portable Continuation Cache Bridge v1.1

This scratch prototype connects three existing mechanisms without claiming they are equivalent:

1. **Mutagen-style candidate pool:** one exact state key can retain multiple candidate continuations.
2. **Lean semantic evidence:** reusable entries must carry an exact accepted `checkCertTree checkLeafSem` theorem and hashed diagnostics.
3. **Recurrent/cache memory:** entries serialize to content-addressed JSON, retain optional recurrent resume metadata, and invalidate when the checker source hash changes.

## Exact contract

### Key

```text
problem
stage
modulus
residue
semantic checker name
checker source SHA-256
executed checker-module SHA-256
Lean version and commit
feature-schema SHA-256
```

The key deliberately uses exact state coordinates. Short prefix suffixes and low residue bits are metadata only because the finite invariant experiment found conflicting actions under those summaries.

### Value

```text
serialized CertTree continuation
exact accepted theorem name
checker Boolean
structural cost
verification cost
hashed theorem/diagnostic artifacts
generation provenance
optional recurrent metadata
```

Only `status == accepted` and `checker_boolean == true` values can enter the reusable cache. Rejections, timeouts, and unresolved attempts remain experiment records outside the reusable cache.

### Ranking

Within one exact state, accepted continuations are ranked deterministically by:

```text
node count
leaf count
maximum stage
content hash
```

Semantic acceptance is a gate, not a score. The cache never lets a cheaper rejected candidate outrank an accepted one because rejected candidates cannot be inserted.

## Seeded paired state

The cache is seeded only from the existing train-root-2 paired smoke test at:

```text
(stage=7, modulus=1024, residue=962)
```

Accepted continuations:

- canonical `step1`: 2 nodes, 1 leaf, max stage 8;
- constructed `split2`: 3 nodes, 2 leaves, max stage 8.

Both carry their separate Lean theorem and axiom-report artifacts. Ranking selects the canonical `step1` because it is structurally smaller. This is a cache/ranking result, not a learned policy result.

## Relation to Springboard and Vessel

- Springboard’s `_COMPONENTS_CACHE` motivates warm reuse, and its recurrent `x_next` state motivates optional resume metadata.
- Vessel’s cache allows multiple values per key and persistent JSON. This bridge replaces probabilistic collapse with an exact acceptance gate and content-addressed identity.
- SoftwareSystemModel’s Mutagen files motivate explicit node/depth penalties. This bridge records analogous structural costs for `CertTree` values without claiming the two tree types are interchangeable.

## Commands

```powershell
python seed_cache.py
python -m unittest -v test_bridge.py
```

No Modal run is required for v1. The behavior under test is serialization, hashing, lookup, invalidation, and ranking; local execution answers those questions directly.

## Claim boundary

The paired Lean artifacts prove the two particular candidate checker equations. The Python tests establish finite software behavior for this implementation. They do not prove the cache implementation in Lean, infinite memory capacity, or a new Rule-30 theorem.


## Audit hardening in v1.1

An independent audit found that the first draft did not sufficiently bind values to exact keys or proof files. v1.1 adds:

- `state_key_id` and checker-source hash inside every continuation;
- root-coordinate validation against the exact key at insertion;
- recomputation of node/leaf/max-stage cost from the serialized tree;
- embedded byte-exact theorem/stdout/stderr evidence with SHA-256 validation;
- hashes for the executed `.olean` and its source snapshot plus Lean toolchain identity;
- portable POSIX evidence paths and optional verification against an evidence bundle root;
- deterministic structural ranking independent of measured runtime and insertion order;
- a complete metadata-only Trans-Planckian resume-field contract.

The outer hashes remain tamper-evident, not authenticated signatures. A party able to rewrite all artifacts can recompute hashes; signed attestations are outside this prototype.
