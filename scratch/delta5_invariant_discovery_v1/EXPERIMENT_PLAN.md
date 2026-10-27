# Delta=5 Three-Corner Invariant-Discovery Experiment

## Scope

This is a finite, read-only experiment over the 116-node Delta=5 certificate. It does not run a model, alter Lean source, use the Grok/TPH artifacts, or claim an infinite theorem.

A collision with conflicting labels falsifies a proposed summary for this certificate dataset. Absence of a collision leaves a summary as a proof candidate only; it does not establish induction, periodicity, or universal Rule-30 behavior.

## The three corners

### 1. State-coordinate corner

A candidate summary is computed only from the current certificate node and current exported prefix:

```text
stage s
modulus M
residue r
r mod 2^k
prefix length / suffix
```

No child subtree, terminal outcome, or future probe is included in a summary key.

### 2. Transition corner

The target is the encoded certificate constructor at the node:

```text
leaf(oddProbe)
leaf(gmCollision)
step1
split2
split4
```

If two nodes have the same summary but different target constructors, that summary cannot determine the next certificate action on this finite corpus.

### 3. Obstruction corner

The terminal target is the exported terminal status:

```text
eliminated_odd_probe
eliminated_GM_collision
survives
```

If two nodes have the same summary but different status, the summary cannot determine the finite terminal obstruction label.

## Summary families tested

1. `stage`
2. `stage + residue modulo 2^k`, for `k = 0..14`
3. `stage + prefix suffix of length q`, for `q = 0..8`
4. `stage + log2(modulus) + residue modulo 2^k`, for `k = 0..14`
5. Full coordinate `stage + modulus + residue`

## Induction-ready candidate already present in source

The actual Lean source provides a richer operational invariant:

```text
I(s, M, r, st) := ValidStageState (relCarrier a (r + q*M)) s st
```

with the retained predecessor-bit relation included in `ValidStageState`.

- Preservation: `advanceStageStatePair_sound`
- Terminal obstruction: `checkTerminalStageStatePair_sound`
- Leaf-to-progression obstruction: `checkLeafSem_sound`

This is a genuine induction-shaped invariant, conditional on a surviving candidate and a successful stage transition. It is not yet a bounded finite-state quotient because `StageState` contains periodic-tree data whose boundedness or repeatability across arbitrary stages has not been proved.

## Explicit evidence gap

To prove a theorem about every natural-number time, a future result must supply at least one of:

1. a finite quotient of `StageState` and a proof that `advanceStageStatePair` respects it; or
2. a systematic family of summaries whose size grows under an explicitly bounded recurrence, plus a preservation proof; or
3. a two-depth return / periodicity condition that proves a summary repeats and then triggers the obstruction.
