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

## Inspected signatures, continued

### 3. `Reservoir729ComplexityBound` — the premise, made concrete

```lean
def spiralTotalModes : Nat := 3 ^ 6            -- = 729
def Reservoir729ComplexityBound (s : Nat → Bool) : Prop :=
  ∀ n : Nat, (ShiftOrbit.factors s n).ncard ≤ spiralTotalModes
```

So the remaining premise of the genuine producer is: **for every length `n`, `s` has at most 729 distinct
factors of length `n`.** Infinite in `n`, but a single uniform constant — not a finite sample.

### 4. `eventuallyPeriodic_of_eventual_tail_complexity_bound` — producer, not transfer

```lean
theorem eventuallyPeriodic_of_eventual_tail_complexity_bound (s : Nat → Bool) (T_tail C : Nat)
    (h : EventualTailComplexityBound s T_tail C) : EventuallyPeriodic s
```

**Correction to my own flag.** I had recorded this as "suspected same shape as §2, possibly inherits the
assumption." Having opened it: it does **not** inherit. It applies Morse–Hedlund to the tail sequence
`fun t => s (T_tail + t)` and derives `EventuallyPeriodic` of that tail from the complexity bound `C`, then
transfers. Its premise is a **factor-complexity bound**, not an assumed periodicity. It is a genuine
producer.

So the classification is:

| declaration | class | premise |
|---|---|---|
| `eventuallyPeriodic_of_reservoir729_bound` | **producer** | uniform factor bound 729 |
| `eventuallyPeriodic_of_eventual_tail_complexity_bound` | **producer** | tail factor bound `C` |
| `eventuallyPeriodic_of_tail_shift` | **transfer** | assumes tail periodicity |

## The decisive point — the premise is not independent of the target

Morse–Hedlund (`ShiftOrbit.eventuallyPeriodic_iff_exists_ncard_factors_le`) reads

```lean
EventuallyPeriodic b ↔ ∃ n, (factors b n).ncard ≤ n
```

So **bounded factor complexity ⟺ eventual periodicity**. Consequently the branch's premise,

```
∃ T P, 0 < P ∧ ∀ t ≥ T, a (t+P) = a t
```

is not an independent hypothesis about the boundary. It is *equivalent, via Morse–Hedlund*, to a statement
that the boundary has bounded subword complexity — and the uniform-729 form is strictly stronger still.

**Therefore: proving the branch's premise proves — by an independent route — a statement of the same
strength as eventual periodicity of the boundary.** With `not_finSupp_Psi_of_eventuallyPeriodic` it gives
`CQ01Empty` directly.

This closes the consumer question without needing to audit the remaining twenty-odd equivalences. No
consumer can make this assembly necessary, because **the assembly consumes a premise whose proof would
already settle the goal.** The branch is not waiting for a consumer; it is waiting for a fact that would
make it redundant.

## Status

**Paused. Audit complete on the decisive question.**

- The temporal axis is reachable in principle (generic producers exist). ✓
- `tail_shift` is transfer, not production. ✓
- Two genuine producers found; both need an infinite factor-complexity bound. ✓
- **The premise is equivalent-in-strength to the target's conclusion**, so no consumer can justify
  completing the assembly. ✓

Remaining unaudited items (`left_neighbor_not_eventuallyPeriodic_of_fGate_periodic`,
`column_not_eventuallyPeriodic_of_conjecture`, the algebraic/automaticity/irrationality/recurrence
equivalences) **cannot change this verdict** unless one of them provides a premise of *strictly weaker*
strength than eventual periodicity. That is the only remaining question worth asking of them.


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
