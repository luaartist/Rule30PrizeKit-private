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
| `not_both` | `EventuallyPeriodic (u empty) → ¬ FinSupp (Psi empty)` |

`not_periodic_of_finsupp` is the interesting one: it shows the D1 lemma is **not independent content**
but the contrapositive of `free_not_eventuallyPeriodic` once you substitute
`zrow (Psi R) (2s+1) 1 = !u R s`.

**Correction — an earlier version of this file claimed a "dichotomy" and that the two branches were
"exclusive". Both are wrong.** With `E := EventuallyPeriodic (u empty)` and `F := FinSupp (Psi empty)`
the two theorems are `E → ¬F` and `F → ¬E`: contraposed forms of one incompatibility. They exclude
`E ∧ F` and nothing else. Three cases remain open:

| E | F | consistent with both implications? |
|---|---|---|
| true | false | yes — this is D1 firing |
| false | true | yes |
| **false** | **false** | **yes, and it gives `CQ01Empty` without using D1 at all** |

So the premise `E` *implies* the conclusion `¬F`; `E` and `¬F` are not exclusive — `E` and `F` are.
The third line is the case the D1 route cannot reach, and it is the one the growth target aims at.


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

**A5 — the direct application that does not typecheck.** Trying `exact h` fails, and the message
locates the mismatch precisely:

```
error: Type mismatch
  h has type  CQ01Empty
  but is expected to have type  ¬ Rule30ZeroBoundary.FinSupp (Psi R)
```

**What this does and does not show.** It shows that this *particular* direct application does not
supply the arbitrary-`R` result; `CQ01Empty` is the instance `R = ∅` and `CQ01` is the family. It
does **not** show `CQ01Empty ↛ CQ01`. An argument using more of the library might conceivably give
the implication, and nothing in this log is a counterexample. Corrected reading: *the instance does
not syntactically give the family*.

**A6 — no decision instance was found.** Fails with:

```
error: failed to synthesize  Decidable (EventuallyPeriodic (u empty))
```

That means Lean found no `Decidable` instance in this environment. It does **not** say the
proposition is undecidable, and an unbounded existential is not inherently undecidable. Supplying
`Classical.propDecidable` would make the *type* go through, but `decide` would then be stuck on a
non-computable term rather than producing a verdict — so the honest statement is "no computable
decision procedure is available here", not "no algorithm can decide it".

**A7 — the quantifier that is missing.** The old `A7` goal was

```
∀ P, 1 ≤ P → P ≤ 128 → ∃ s, u empty s ≠ u empty (s + P)
```

which excludes those periods **from onset zero only**. Even for every positive `P`, a sequence that is
eventually periodic can break each period early and then settle: a short transient followed by a
constant tail mismatches early for every `P`. The target that actually matches eventual periodicity is

```
∀ T P, 0 < P → ∃ s, T ≤ s ∧ u empty (s + P) ≠ u empty s
```

with the onset explicit. `CQ_Bridged.lean` now proves the finite version of exactly this, per period:

```lean
theorem refutes_transients_CQ {P T : Nat} (hP : 1 ≤ P) (hP64 : P ≤ 64)
    (hT : T ≤ lastMismatch P 500) : ¬ ∀ s, T ≤ s → u empty s = u empty (s + P)
```

where `lastMismatch P 500` is the **last** break index below 500, computed by the packed recurrence
and checked to be a genuine break for every `P ≤ 64`. So the transient is quantified as far as the
horizon reaches, per period — not silently dropped.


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
2. **The instance does not syntactically give the family** (A5). Whether `CQ01Empty → CQ01` *holds*
   using more structure is untouched here — no proof, no counterexample.
3. **No computable decision procedure is available here** (A6) — not a claim of undecidability.
4. **`E := EventuallyPeriodic (u empty)` and `F := FinSupp (Psi empty)` are incompatible** — that is
   all. Three of the four truth-assignments survive, including `¬E ∧ ¬F`, which would give
   `CQ01Empty` with D1 unused.

## `CQ_Bridged.lean` — the packed evaluator, proved about the library's own `drv`

This is the integration that `PROOFS.md` had recorded as outstanding, now done: the file imports
`Rule30PeriodTwoSideways` and re-proves the bridge against `Rule30Ether.drv` itself.

| theorem | statement |
|---|---|
| `drv_eq_testBit` | `Rule30Ether.drv altCol empty t p = (B t).testBit p` |
| `u_eq` | `u empty s = (B (2*s+1)).testBit 1` |
| `u_146, u_151, u_153, u_154, u_157` | the checkpoints, now about `u empty` |
| `u_prefix_154` | the 154-symbol prefix of `u empty` equals the packed trace |
| `no_small_period_CQ` | every `P ≤ 64` broken at some `s` with `s+P ≤ 401`, for `u empty` |
| `refutes_transients` / `_CQ` | **no period-`P` tail from any onset `T ≤ lastMismatch P 500`** |

**Axiom audit, from the file's own `#print axioms` block:**

```
'CQBridge.drv_eq_testBit'       depends on axioms: [propext, Quot.sound]
'CQBridge.u_eq'                 depends on axioms: [propext, Quot.sound]
'CQBridge.u_146'                depends on axioms: [propext, Quot.sound]
'CQBridge.u_prefix_154'         depends on axioms: [propext, Quot.sound]
'CQBridge.periodCheck_true'     depends on axioms: [propext]
'CQBridge.no_small_period_CQ'   depends on axioms: [propext, Quot.sound]
'CQBridge.lastMismatch_check'   depends on axioms: [propext]
'CQBridge.refutes_transients'   depends on axioms: [propext, Quot.sound]
'CQBridge.refutes_transients_CQ' depends on axioms: [propext, Quot.sound]
```

**No `sorryAx` in any closure.** These are completed finite theorems about the official object, and
they are the ones to quote — not the ones in `UEmpty.lean`, whose closure is contaminated wherever the
growth statement or the counting lemma is upstream.


## What is still missing to connect `UEmpty.lean`

`../cq01_proofs_20261106_v1/UEmpty.lean` proves 42 theorems about `u_empty` but defines `drv`, `u` and
`altCol` locally, because building this library was not attempted at the time. It builds in 1.8 s, so
the bridge is now trivial and should be done: replace the local definitions there with an `import` and
delete the duplicates. Until then the two files are linked by `definition_audit.py` (textual) rather
than by `defeq`.

## Not claimed

`CQ01Empty`, `CQ01`, `Q01`, `Q01Gap`, `3A`, `Problem1`. Nothing here proves any of them; A1, A2, A3,
A4 and A7 are `sorry`s by design, and A5/A6 fail by design.

