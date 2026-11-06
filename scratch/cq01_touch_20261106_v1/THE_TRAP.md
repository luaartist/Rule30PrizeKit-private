# The modus tollens trap — exact signatures and what they mean

## The compiled reduction, verbatim

From `scratch/connection_audit_20261105_v1/ConnectionLinks_Composed.lean`, lines 191–194:

```lean
theorem cq01Empty_of_unbounded010_closed
    (hocc : Unbounded010 survivorDriver) : CQ01Empty := by
  exact cq01Empty_of_unbounded_driver recon_row1_010_forces_closed hocc
```

Axiom closure: `[propext, Quot.sound]`. **No `sorryAx`.**

## The forcing lemma, verbatim

From the same file, lines 171–185:

```lean
theorem recon_row1_010_forces_closed (a : Nat → Bool) (K : Nat)
    (h0 : recon a (K + 1) 1 = false)
    (h1 : recon a (K + 2) 1 = true)
    (h2 : recon a (K + 3) 1 = false) :
    recon a (K + 4) 0 = true
```

Axiom closure: **none**. The 010 pattern at depths K+1, K+2, K+3 forces cell 0 black at
depth K+4. Proved by three `rfl` unfoldings of `recon` and one boolean case bash.

## `FinSupp`, verbatim

From `Rule30ZeroBoundary.lean:168`:

```lean
def FinSupp (L : Nat → Bool) : Prop := ∃ W, ∀ k, W < k → L k = false
```

## `Occurs010` and `Unbounded010`, verbatim

From `Rule30PeriodTwoSideways.lean` (my scratch, not the library):

```lean
def Occurs010 (a : Nat → Bool) (K : Nat) : Prop :=
  recon a (K + 1) 1 = false ∧ recon a (K + 2) 1 = true ∧ recon a (K + 3) 1 = false

def Unbounded010 (a : Nat → Bool) : Prop :=
  ∀ W : Nat, ∃ K : Nat, W ≤ K ∧ Occurs010 a K
```

## `survivorDriver`, verbatim

From `ConnectionLinks_Composed.lean:188`:

```lean
abbrev survivorDriver : Nat → Bool := fun t => zrow (Psi empty) t 1
```

## The modus tollens trap, precisely

The chain inside `cq01Empty_of_unbounded010_closed`:

1. `hocc : Unbounded010 survivorDriver` gives `K ≥ W` with `Occurs010 survivorDriver K`
2. `recon_row1_010_forces_closed` gives `recon survivorDriver (K+4) 0 = true`
3. `lam_driver_eq_psi` gives `recon survivorDriver k 0 = Psi empty k` for `k ≥ 1`
4. So `Psi empty (K+4) = true`
5. But `FinSupp (Psi empty)` says `Psi empty k = false` for `k > W`
6. Since `K ≥ W` and `K+4 > W`, contradiction

**The trap:** for any `a` arising from a finite-seed Rule 30 evolution, `FinSupp a` holds
(the left row has finite support). So `¬ Unbounded010 survivorDriver` holds for any such `a`.
The target `Unbounded010 survivorDriver` can only be true if `Psi empty` is NOT a finite-seed
evolution — which is exactly what `CQ01Empty` says.

**So the reduction is a one-way door that requires knowing the answer.** Proving
`Unbounded010 survivorDriver` would prove `CQ01Empty`, but the hypothesis can only be true if
`CQ01Empty` is already true. The reduction is logically sound but heuristically circular.

## What the recon packing changes

The user's insight about temporal-column packing is correct and it is a different object from
my forward-row packing. The recurrence becomes:

```
W_{k+2} = (W_{k+1} >>> 1) ^^^ (W_{k+1} ||| W_k)
```

This packs a temporal column at fixed spatial depth `k`, advancing spatially from `k` to `k+2`.
It has half the cone loss and causal OR-shielding. But it does not change the modus tollens
trap: the packed reconstruction is the same bits as the unpacked reconstruction, and the
quantifier structure is unchanged.

## What would actually win

The compiled reduction is a one-way door. The hypothesis (`Unbounded010 survivorDriver`)
can only be true if `CQ01Empty` is true. So the reduction cannot be used to prove
`CQ01Empty` from below — it can only be used to *transport* a proof of `Unbounded010`
(if one existed) into a proof of `CQ01Empty`.

The mechanics that could win are:

1. **Direct proof of `CQ01Empty`** — showing that `Psi empty` has infinitely many black cells,
   not through the reconstruction but through the dynamics of the driven half.
2. **The counting lemma** (`periodic_bounds_factors`) — pure combinatorics, bounds the factor
   complexity, which constrains what `u_empty` can look like.
3. **The band-cycle classification** — the width-5 critical band, enumerated and classified.
4. **A new route** that does not go through the reconstruction — if one exists.
