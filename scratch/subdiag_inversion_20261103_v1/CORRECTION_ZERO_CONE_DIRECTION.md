# Correction: the zero-cone periodicity implication runs the other way, and it is already proved

My "honest reduction" in the previous assessment was **backwards**. The kernel already contains the
opposite direction, and it changes what the route's remaining step is.

## What I claimed, and why it is wrong

I wrote:

> "zero cone at bound K₀ ⟹ the strip is a finite deterministic system ⟹ the driver `a(h)` is
> **eventually periodic**. Contrapositive: `a` not eventually periodic ⟹ no zero cone at any bound."

**Both halves are wrong**, and for the same structural reason.

### The strip is not bounded-width

`recon`'s input sits on the **vertical boundary at depth `k = 1`**, not on a diagonal:

```lean
recon a 0 t = false
recon a 1 t = a t                    -- Rule30ZeroBoundary.lean:507-511
```

The zero cone starts at `k ≥ K₀ + h`. So at time `h` the active region spans depths
`1 … K₀ + h − 1` — **width grows linearly in `h`, `K₀ + h − 1`**. In the anti-diagonal coordinates the
repo already uses (`Rule30ZeroBoundaryLanes.AD y k 0 k`), the `k`-th anti-diagonal has length `k`.
A linearly-growing active width is not a finite-state system, so no pigeonhole/pigeonhole-plus-strip
argument yields eventual periodicity of `a`.

This is the same error I made earlier tonight in a different costume: **`windowRadius`-style growth
means "no finite state", not "finite state with a large constant."**

### The kernel proves the opposite direction

```lean
theorem free_not_eventuallyPeriodic {L} (hfin : FinSupp L) (hX : InX L) :
    ¬ EventuallyPeriodic (fun s => zrow L (2 * s + 1) 1)          -- Rule30ZeroBoundary.lean:1137

theorem not_finSupp_Psi_of_eventuallyPeriodic (R) (h : EventuallyPeriodic (u R)) :
    ¬ FinSupp (Psi R)                                             -- Rule30PeriodTwoSideways.lean:314
```

Read as a pair:

```
FinSupp (Psi R)  ⟹  ¬ EventuallyPeriodic (u R)
EventuallyPeriodic (u R)  ⟹  ¬ FinSupp (Psi R)
```

**`FinSupp` implies aperiodicity — not periodicity.** So:

- If `u_empty` **were** eventually periodic, `CQ01Empty` would already be closed by
  `not_finSupp_Psi_of_eventuallyPeriodic`. The route would be finished, not dead.
- Because `u_empty` is **not** eventually periodic (confirmed in the audit: no period `P ≤ 1000` on
  `s ∈ [1000, 4000)`, gaps `{3,5}` from `s = 146` on), that theorem **cannot fire**. It is not
  available, and that is precisely why `Q01Gap` is the correct target rather than a substitute.

My sentence "if `¬u_empty` looks periodic, the route dies immediately" inverted the logic twice: the
hypothesis is false, and its being false is *not* a refutation — it removes an available tool.

## What this changes

| my claim | correct |
|---|---|
| zero cone ⟹ strip is finite-state | **false** — active width is `K₀ + h − 1`, growing |
| zero cone ⟹ driver eventually periodic | **false**; the kernel proves `FinSupp ⟹ ¬EventuallyPeriodic` |
| `¬u_empty` periodic ⟹ route dies | **inverted** — aperiodicity is what makes `not_finSupp_Psi_…` unavailable |

## The route's actual remaining step, per the audit

Route A reduces to `Q01Gap` (`Rule30GateTrap.CQ01Empty_of_Q01Gap`, `R30-20261027-230bc7` on
`upstream/main` `556e832` of `Rule30PrizeKit`), and the tooling for it is already upstream:

- `Rule30GateTrap.u_empty_gaps` — gaps are `3` or `5` from `s = 146`;
- `Rule30SpacingRenormalization.reconstruction_translate` — for any `Spaced` gate,
  `recon (boundary G) (m + 9) t = recon (boundary (transform G)) (m + 1) t` with
  `transform G r = G(r+2) ⊕ G(r+4)`, giving `support_transfer : W ↦ W − 8`;
- `Rule30SpacingGapCounterexample.gate31` — `seventeen_white` at depth `528`, so a bounded-window
  reset argument is **not** enough: any proof of `Q01Gap` must use `FinSupp L` globally.

So there is a genuine **width-reduction** available (`W ↦ W − 8` per renormalisation step) against a
**global-support requirement** that `gate31` shows cannot be met by local resets alone. That tension
is the live content, and it is not the tension I described.

## Two things I got right and should stay

1. **`recon_diag_false`** — the identity `recon a k k = a k` is false; proved at `[propext]` and now
   committed upstream by the other agent (`9e2ecb7`) along with the docstring fix. The `k = 1`
   vertical-boundary reading is the correct one.
2. **The `≤1` / no-finite-state diagnosis** — consistent with the growing-width fact above. Both say
   the obstruction is unbounded structure, which is why every bounded-window method in this
   repository saturates.

## Status

- Correction recorded; the other agent's audit is accepted in full.
- My earlier `ReconDiagCheck.lean` stands as the kernel-certified refutation.
- No new file beyond this note. Nothing committed from my side this turn.
- The concrete next step is the one the audit names: restrict to the exact `{3,5}` gap language
  (`GapOK G`) and determine the recurrence relating columns `k = 9, 10, 11` of `recon (boundary G)`
  under `transform`, to see whether the `W ↦ W − 8` reduction can be iterated against `gate31`'s
  global-support obstruction.