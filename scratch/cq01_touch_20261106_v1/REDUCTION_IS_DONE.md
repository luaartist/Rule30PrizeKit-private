# The reduction is already compiled — the target is `Unbounded010 survivorDriver`

`ConnectionLinks_Composed.lean` proves the full chain from `Unbounded010 survivorDriver` to
`CQ01Empty`, with clean axioms throughout. The reduction is not open — it is **done**.

## What is compiled and clean

| theorem | axioms |
|---|---|
| `recon_row1_010_forces_closed` | **none** |
| `cq01Empty_of_unbounded010_closed` | `[propext, Quot.sound]` |
| `cq01Empty_of_strict_occurrence` | `[propext, Quot.sound]` |
| `cq01Empty_of_eventual_occurrence` | `[propext, Quot.sound]` |
| `cq01Empty_of_search_horizon` | `[propext, Quot.sound]` |
| `cq01Empty_of_no_avoiding_tail` | `[propext, Classical.choice, Quot.sound]` |
| `lam_driver_eq_psi` | `[propext, Quot.sound]` |
| `finSupp_lam_iff` | **none** |
| `cq01Empty_of_unbounded_driver` | `[propext, Quot.sound]` |

The forcing lemma (`recon_row1_010_forces_closed`) has **zero axioms**: the 010 pattern at depths
K+1, K+2, K+3 forces cell 0 black at depth K+4, proved by three `rfl` unfoldings of `recon` and
one boolean case bash.

Five variant forms of the occurrence hypothesis all suffice for `CQ01Empty`, each proved from the
forcing lemma. The strongest uses `Classical.choice` (via `Classical.em` in the avoiding-tail
split); the others are constructive.

## What is actually needed

> **`Unbounded010 survivorDriver`**

where `survivorDriver t = zrow (Psi empty) t 1` and

```
Unbounded010 a := ∀ W, ∃ K, W ≤ K ∧ 
  (recon a (K+1) 1 = false ∧ recon a (K+2) 1 = true ∧ recon a (K+3) 1 = false)
```

This is NOT the same as "u_empty is aperiodic". It is about the **reconstruction** of the
survivor's driver, not the driven half. The connection is through `Psi_free`:

    zrow (Psi empty) (2s+1) 1 = ! u empty s

so the free bits of `Psi empty` are the complement of `u_empty`, and the reconstruction reads
those free bits.

## What my u_empty work actually contributes

Everything I built (the bridge, the complexity measurements, the gap law, the band islands)
constrains the **input** to the reconstruction. It does not prove the output. The chain is:

    u_empty  →  free bits of Psi empty  →  Psi empty  →  recon (Psi empty)  →  010 pattern

My work constrains the first arrow. The target lives in the last arrow. The middle arrows are
the `realization` lemma and the `recon` recurrence, both already in the library.

## What would win

**Build tools for the reconstruction** (`recon`), which is the inverse CA rule. This is a
different object from the forward CA:

```
recon a 0 t      = false
recon a 1 t      = a t
recon a (k+2) t  = xor (recon a (k+1) (t+1)) (recon a (k+1) t || recon a k t)
```

Note the structure: depth `k+2` at time `t` uses depth `k+1` at times `t` and `t+1`, and depth
`k` at time `t`. This is the leftward reconstruction, and it has different properties from the
forward CA.

The target is: show that for every `W`, there exists `K ≥ W` such that the reconstruction of
`Psi empty` at depths `K+1, K+2, K+3` produces the `010` pattern at index `1`.

This requires understanding the inverse dynamics of rule 30, which is a different object from
the forward dynamics I have been measuring.
