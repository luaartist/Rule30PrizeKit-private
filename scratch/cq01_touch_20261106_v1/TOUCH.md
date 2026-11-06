# Touching the CQ line

Three toys that import the **real** `Ruliology.CellularAutomata.Rule30PeriodTwoSideways` — no
reconstruction — so what you see is what the library actually says when you push on it.

```
python run_touch.py
```

```
lake build                 exit=0      (1.8 s, core Lean only, 15 jobs)
CQ_Read.lean       exit=0   as expected
CQ_Wired.lean      exit=0   as expected
CQ_Attempts.lean   exit=1   as expected   <- fails on purpose, the log is the result
RESULT: OK
```

The library had no prebuilt oleans, but it needs no dependencies at all (65 modules, 1.3 MB, no
Mathlib, empty manifest), so the build is two seconds and everything below is checked against the
real declarations.

## The line, as printed by `CQ_Read.lean`

```
CQ01Empty : Prop
CQ01Empty_iff : CQ01Empty ↔ ¬∃ x, FinConfig x ∧ (∀ p, 0 < p → x p = false) ∧
                                    ∀ t, Rule30Realization.evol x t 0 = Rule30PeriodTwoCoupled.altCol t
CQ01Empty_of_CQ01 : Rule30PeriodTwoCoupled.CQ01 → CQ01Empty
CQ01_iff_Psi   : Rule30PeriodTwoCoupled.CQ01 ↔
                 ∀ R, Rule30ZeroBoundary.FinSupp R → ¬ Rule30ZeroBoundary.FinSupp (Psi R)
not_finSupp_Psi_of_eventuallyPeriodic : ∀ R, EventuallyPeriodic (u R) → ¬ FinSupp (Psi R)
not_finSupp_Psi_of_R2 : ∀ R, ¬ FinSupp (Psi (R2 R)) → ¬ FinSupp (Psi R)
u, Psi, R2 : (Nat → Bool) → Nat → Bool
u_R2 : ∀ R s, u (R2 R) s = u R (s + 1)
Psi_inX : ∀ R, InX (Psi R)
Psi_free : ∀ R s, zrow (Psi R) (2*s+1) 1 = ! (drv altCol R (2*s+1) 1)
free_not_eventuallyPeriodic : FinSupp L → InX L → ¬ EventuallyPeriodic (fun s => zrow L (2*s+1) 1)
```

`CQ01Empty` is one unfold away from `¬ FinSupp (Psi empty)`. `CQ01` quantifies over *every* finitely
supported right half.

## `CQ_Wired.lean` — the connections that hold

| theorem | what it says |
|---|---|
| `cq01Empty_of_periodic_u` | `EventuallyPeriodic (u empty) → CQ01Empty`, in one line, using the library's own D1 lemma |
| `cq01Empty_of_R2empty` | `¬FinSupp (Psi (R2 empty)) → CQ01Empty` — the R2 door with `R = ∅` |
| `R2_empty_word` | `R2 empty 1 = true ∧ R2 empty 2 = true ∧ R2 empty 3 = false` — the "11" of the docstring, computed |
| `not_periodic_of_finsupp` | `FinSupp (Psi empty) → ¬ EventuallyPeriodic (u empty)` — **proved**, by contraposing `free_not_eventuallyPeriodic` through `Psi_free` |
| `not_both` | the two branches cannot both hold |

`not_periodic_of_finsupp` is the interesting one. It shows the D1 lemma is **not independent content**:
it is the contrapositive of `free_not_eventuallyPeriodic` once you substitute
`zrow (Psi R) (2s+1) 1 = !u R s`. So the whole D1 door is a single dichotomy —

> either `EventuallyPeriodic (u empty)` and `CQ01Empty` holds, or `FinSupp (Psi empty)` and periodicity is refuted. Nothing in between.

That is why "prove the premise" and "refute the premise" are the only two options, and why an
ever-widening finite deficit settles neither.

## `CQ_Attempts.lean` — what it feels like to push

Each experiment prints the goal with `trace_state`. Verbatim, from `attempts_out.txt`:

**A1 — the D1 hypothesis, unfolded.** This is the target in full:

```
⊢ ∃ T P, 0 < P ∧ ∀ (t : Nat), T ≤ t → u empty (t + P) = u empty t
```

Two numbers and a tail condition. No data appears in it, which is why no prefix can discharge it.

**A2 — refuting it** starts from a *pair*, not from evidence:

```
h : ∃ T P, 0 < P ∧ ∀ (t : Nat), T ≤ t → u empty (t + P) = u empty t
⊢ False
```

You get `T` and `P` handed to you and must derive `False`. Every finite computation is invisible here.

**A3 — `CQ01Empty`, unfolded:**

```
⊢ ¬ Rule30ZeroBoundary.FinSupp (Psi empty)
```

**A4 — `CQ01` through the `Psi` form.** Note the hypothesis you are given and the one you must produce:

```
R : Nat → Bool
hR : Rule30ZeroBoundary.FinSupp R
⊢ ¬ Rule30ZeroBoundary.FinSupp (Psi R)
```

**A5 — the door that is not there.** Trying to get `CQ01` out of `CQ01Empty` fails as a type error,
and the message *is* the explanation:

```
error: Type mismatch
  h has type  CQ01Empty
  but is expected to have type  ¬ Rule30ZeroBoundary.FinSupp (Psi R)
```

`CQ01Empty` is the instance `R = ∅`; `CQ01` needs every finitely supported `R`. One instance does not
give the family.

**A6 — `decide` on the hypothesis.** Fails, and the failure is the point:

```
error: failed to synthesize  Decidable (EventuallyPeriodic (u empty))
```

An unbounded `∃` over `Nat` has no decision procedure. This is the mechanised version of "the
quantifier is the wall".

**A7 — supply what the data actually gives.** With the period bound in context:

```
P : Nat
hP : 1 ≤ P
hP128 : P ≤ 128
⊢ ∃ s, u empty s ≠ u empty (s + P)
```

The `s` is still existentially quantified and not bounded, so this is where the certificate from
`UEmpty.lean` stops: it produces a *specific* `s ≤ 500` for each `P`, but the CQ line needs the
statement for all `P`, and nothing here bridges "for `P ≤ 128`" to "for every `P`".

**A8 — the `R2` orbit, computed.**

```
R2 empty            = [1,1,1,0,0,0]             right half "11"
R2 (R2 empty)       = [1,0,1,1,1,0,0,0]         right half "01110"
R2 (R2 (R2 empty))  = [1,1,1,1,1,1,1,0,0,0]     right half "111111"
u empty             = [1,0,0,0,1,0]
```

The support grows on every `R2` step, so the `R2` door trades `∅` for longer and longer right halves.
Combined with `u_R2 : u (R2 R) s = u R (s + 1)`, that is the same sequence read one place later — the
reduction relabels the problem, it does not shrink it.

**A9 — the library cannot compute its own object past `s ≈ 10`.**

```
#eval (List.range 6).map (fun s => u empty s)   =  [1,0,0,0,1,0]
```

Correct, and the last cheap values. `u empty s` evaluates `drv` at time `2s+1`, which calls three
cells at the previous time, so the evaluation tree is `3^(2s+1)`. At `s = 20` that is `3^41 ≈ 4·10^19`
calls. So the library states the CQ line correctly but has no way to *look* at its object beyond the
first handful of symbols — which is exactly the gap `UEmpty.lean`'s packed recurrence
(`drv altCol empty t p = (B t).testBit p`) closes.


## What the toys settle

1. **D1 is one line to use.** `not_finSupp_Psi_of_eventuallyPeriodic empty` and you are done. The
   cost is entirely in the premise.
2. **`CQ01Empty ↛ CQ01`**, shown as a type mismatch rather than argued.
3. **No finite procedure can decide the premise** — `Decidable` fails to synthesise.
4. **D1 is a dichotomy, not a route:** `not_periodic_of_finsupp` and `cq01Empty_of_periodic_u`
   together say the premise and the conclusion are exclusive, so the door is either open or shut and
   a widening deficit is evidence about neither.

## What is still missing to connect `UEmpty.lean`

`../cq01_proofs_20261106_v1/UEmpty.lean` proves 42 theorems about `u_empty` but defines `drv`, `u` and
`altCol` locally, because building this library was not attempted at the time. It builds in 1.8 s, so
the bridge is now trivial and should be done: replace the local definitions there with an `import` and
delete the duplicates. Until then the two files are linked by `definition_audit.py` (textual) rather
than by `defeq`.

## Not claimed

`CQ01Empty`, `CQ01`, `Q01`, `Q01Gap`, `3A`, `Problem1`. Nothing here proves any of them; A1, A2, A3,
A4 and A7 are `sorry`s by design, and A5/A6 fail by design.

