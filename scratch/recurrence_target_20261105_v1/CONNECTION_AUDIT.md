# Connection audit — signature level

Scope corrected: `scratch/` alone cannot support an absence claim. Searched 586 Lean files plus
`equivalents/Rule30Equivalents/` (**90 modules**, including `ShiftOrbit`, `TailLanguage`, `Cowl`‑class
`FrozenBoundary*`, `CoupledHalves`, `RightHalfReturns`, `TwoAdicPeriods`, `Realization`).

Four questions per candidate: **which sequence · which axis · which premises remain · does it bypass the
assembly.**

## Inspected signatures

### 1. `eventuallyPeriodic_of_reservoir729_bound` — genuine premise producer

```lean
theorem eventuallyPeriodic_of_reservoir729_bound (s : Nat → Bool)
    (h : Reservoir729ComplexityBound s) :
    Rule30Equivalents.EventuallyPeriodic s :=
  (ShiftOrbit.eventuallyPeriodic_iff_exists_ncard_factors_le s).2
    ⟨spiralTotalModes, h spiralTotalModes⟩
```

| question | answer |
|---|---|
| which sequence | **any** `s : Nat → Bool` — generic, so it can be applied to whatever sequence we can bound |
| which axis | `EventuallyPeriodic s` is temporal (`∀ t ≥ T, s (t+P) = s t`), so a factor bound **projects into the temporal axis** — the axis the branch needs |
| premises remaining | `Reservoir729ComplexityBound s`: a bound on factors at length `spiralTotalModes`. That is an **infinite** statement over all factors, not a finite sample. It is unproved for any sequence of interest here |
| bypasses assembly? | **YES.** Applying it to the boundary or to `u empty` yields `EventuallyPeriodic`, and `not_finSupp_Psi_of_eventuallyPeriodic` then gives `CQ01Empty` **directly**. So this route, if its premise were discharged, makes the finite-state assembly unnecessary |

This is the important one: a real, generic, axis-correct route to the branch's premise — whose payoff
bypasses the branch entirely.

### 2. `eventuallyPeriodic_of_tail_shift` — transfer, not production

```lean
theorem eventuallyPeriodic_of_tail_shift (s : Nat → Bool) (T_tail : Nat)
    (htail : EventuallyPeriodic (fun t => s (T_tail + t))) :
    EventuallyPeriodic s
```

| question | answer |
|---|---|
| which sequence | any `s`, but only the tail is constrained |
| which axis | temporal |
| premises remaining | the conclusion **is** eventual periodicity of the tail — it assumes the very property sought, up to a shift |
| bypasses assembly? | n/a — it supplies no new information |

**This is the trap the audit was designed to catch.** The name reads as production; the hypothesis is
periodicity. Its content is *tail ⟹ global*, not *bound ⟹ periodicity*. Migrating from
`htail` to the conclusion buys nothing.

## Not yet inspected — declared, not audited

`eventuallyPeriodic_of_eventual_tail_complexity_bound` (suspected same shape as §1 via
`eventuallyPeriodic_of_tail_shift`, so possibly inherits the assumption — must be checked, not assumed),
`left_neighbor_not_eventuallyPeriodic_of_fGate_periodic`, `column_not_eventuallyPeriodic_of_conjecture`,
and the algebraic / automaticity / irrationality / recurrence equivalences. Each needs the same four
questions, and each needs an **exact sequence match** before it says anything about our objects.

## What the audit establishes so far

1. **Absence was wrong**, and is withdrawn along with the retire recommendation.
2. **The temporal axis is reachable in principle.** `ShiftOrbit`'s Morse–Hedlund form goes bound ⟹
   eventual periodicity with the index serving as time, so the branch's premise is not on the wrong axis
   relative to the library.
3. **`tail_shift` is not a route.** It assumes what it seeks; counting it as production would be an error
   of exactly the kind this audit exists to prevent.
4. **The bypass obstruction survives the correction.** Every route found that reaches
   `EventuallyPeriodic (u empty)` feeds the existing support theorem directly, so the assembly remains
   unnecessary *for that implication*. The correction removes my false absence claim; it does **not**
   supply a consumer for the branch's stronger output.

## Status

**Paused, audit incomplete.** Established: the library connections exist and one is axis-correct and
generic. Not established: that any of them has a provable premise input, or that the assembly contributes
anything a direct support route does not.

The next justified work is completing the signature audit over the `equivalents/` modules — still not
enumeration.
