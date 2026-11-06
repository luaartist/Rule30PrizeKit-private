# `UEmpty.lean` — 54 declarations with clean closures, 2 contaminated reductions, 2 `sorry`s

Self-contained (core Lean 4.35, **no imports, no Mathlib**). Check it with

```
python run_proofs.py          # lean + statement re-derivation
python audit_axioms.py        # the transitive axiom ledger -> AXIOM_LEDGER.md
```

```
lean UEmpty.lean           exit=0  errors=0  sorries=2
verify_statements.py       exit=0
proved declarations: 58     sorry count: 2     RESULT: OK
```

**The headline is not "42 proved, 2 sorry".** Lean's audit is *transitive*, and `AXIOM_LEDGER.md`
(regenerated from the file's own `#print axioms` block) splits it three ways:

| class | count | meaning |
|---|---:|---|
| CLEAN | 54 | no `sorryAx` anywhere in the dependency closure |
| ADMITTED | 2 | completed proof terms whose closure contains `sorryAx` |
| SORRY | 2 | the admitted statements themselves |

The two ADMITTED terms are `not_eventuallyPeriodic_of_unbounded` and `not_eventuallyPeriodic_ub`:

```
'Rule30Driven.not_eventuallyPeriodic_of_unbounded' depends on axioms: [propext, sorryAx, Quot.sound]
'Rule30Driven.not_eventuallyPeriodic_ub'           depends on axioms: [propext, sorryAx, Quot.sound]
```

They are correct *as reductions* and worthless as claims. Quoting them without `sorryAx` attached is
the error this ledger exists to prevent.

`s = 146` is reachable because of brick 2; the whole file checks in ~7 s.


## Brick 1 — the object, its support, and the triangularity hook

`rule`, `drv`, `altCol`, `u`, `empty`, `uEmpty` are copies of the library definitions
(`Rule30Jen.rule`, `Rule30Ether.drv`, `Rule30PeriodTwoSideways.u`), checked textually against the
source by `../cq01_doors_20261106_v1/definition_audit.py`.

| theorem | statement |
|---|---|
| `drv_empty_of_lt` | with a white right half, index `p > t` is white at time `t` — so the trace is a finite computation |
| **`drv_congr_driver`** | drivers agreeing on `[0,N]` give the same cell `(t,p)` whenever `t − p ≤ N` |
| `u_congr` | corollary: `u` at `s` reads `altCol` only on `[0, 2s]` |
| `uEmpty_zero … uEmpty_four` | `1,0,0,0,1` |

`drv_congr_driver` is the **proved** form of the triangularity I had only asserted before: index `p`
at time `t` reads the driver up to time `t − p`, so dependence on `altCol` is a slope-1 triangle in
the `(p,t)` plane. That is the hook a pumping argument attaches to.

## Brick 2 — the bridge, which is what makes anything finite computable

Naive `drv` is exponential (`3^t` calls), so `decide` cannot reach `s = 146`. Packing the row into a
`Nat` — the trick `Rule30Window.row` uses for the free seed and `Rule30Equivalents.IntegerRows` uses
for the Diophantine encoding — makes it linear. This is the port of that trick to the driven half.

| theorem | statement |
|---|---|
| `step_testBit` | `(step y).testBit (k+1) = rule (y.testBit k) (y.testBit (k+1)) (y.testBit (k+2))` |
| `force_testBit_succ` / `force_testBit_zero` | forcing bit `0` leaves higher bits, sets bit `0` |
| `B_testBit_zero` / `B_testBit_succ` / `B_testBit_of_lt` | the forced recurrence reads three bits; nothing above the cone |
| **`drv_eq_testBit`** | `drv altCol empty t p = (B t).testBit p` — every cell of the driven half |
| `uEmpty_eq_ub` | `uEmpty s = ub s` |

The induction is on `t` with `p` generalised, so the hypothesis is available for all three children at
once — no case analysis on the cone, which is what made this tractable.

## Bricks 3 and 5 — finite statements, all kernel-checked

| theorem | statement |
|---|---|
| `prefix154`, `ubPrefix_154` | the 154-symbol prefix is a **theorem**, not an export |
| `ub_146, ub_151, ub_153, ub_154, ub_157` | the Wolfram checkpoints |
| `first_gap3` | `ub 151 ∧ ¬ub 152 ∧ ¬ub 153 ∧ ub 154` — the first gap of 3 |
| `blacks401`, `blacks_401` | the 98 black positions below 401 |
| `gaps_are_3_or_5` | every post-146 consecutive pair below 401 differs by 3 or 5 |
| `gap_count_3`, `gap_count_5` | 11 threes and 44 fives — all 55 post-onset gaps accounted for |
| `periodCheck_true` (64 × 401) | `no_small_period`: every `P ≤ 64` broken at some `s` with `s+P ≤ 401` |
| `periodCheck_128_500` | `no_small_period_128`: every `P ≤ 128` broken at some `s` with `s+P ≤ 500` |
| `no_period_from_zero` | no period `≤ 128` holds from `s = 0` for all `s` |
| `factor_growth_witness_20` | 200 symbols have **43** distinct length-19 factors, i.e. more than 20 |

`no_small_period_uEmpty` transports the period certificate to `uEmpty`.

## Brick 4 — the two `sorry`s, and why there are exactly two

**(1) `unbounded_factor_growth` — the target.**

```lean
theorem unbounded_factor_growth : ∀ N : Nat, ∃ S n, N < distinctFactors (ubPrefix S) n
```

This is the analogue of catalogue form **[4]** ("for every N, some prefix has more than N distinct
factors of one length") for `u_empty`. The catalogue proves form [4] *equivalent to `Problem1`* for the
free centre column, which is why this is the right object and not a proxy. A proof needs a pumping
argument: from `drv_congr_driver`, manufacture for each `N` a longer prefix whose factors of some
single length are all distinct. Failure so far is conceptual, not mechanical: no pumping map is
identified yet. `factor_growth_witness_20` is the tabulated base instance (43 > 20) and is the only
`N` currently realised.

**(2) `periodic_bounds_factors` — a finite counting lemma, not a Rule 30 statement.**

```lean
theorem periodic_bounds_factors {T P} (h : ∀ s, T ≤ s → ub (s+P) = ub s) (S n) :
    distinctFactors (ubPrefix S) n ≤ P + T
```

Morse–Hedlund: factors starting at `i ≥ T` are determined by `i` mod `P` (at most `P`), and at most
`T` starts lie below `T`. It says nothing about the dynamics, so it is the piece a second researcher
can close without touching Rule 30. Needs `ub a = ub (T + (a−T) % P)` for `a ≥ T` (induction on
`a − T`, then mod arithmetic) and a cardinality bound on `eraseDups` of a list taking at most `P+T`
values (`List.Sublist`, `List.eraseDups_sublist`).

**And then the second wall is not a wall.** `not_eventuallyPeriodic_of_unbounded` is *proved* from
(1) and (2), and

```lean
theorem not_eventuallyPeriodic_ub : ¬ ∃ T P, 0 < P ∧ ∀ s, T ≤ s → ub (s+P) = ub s
  := not_eventuallyPeriodic_of_unbounded unbounded_factor_growth
```

So D1's premise is refuted by proving **one** growth statement plus one finite counting lemma. That is
the structural result of this file: the logic around the wall is complete, and exactly one mathematical
gap remains.

## The bridge: done, in `../cq01_touch_20261106_v1/CQ_Bridged.lean`

This section used to record an obligation. It is now discharged: the library builds in 1.8 s, so
`CQ_Bridged.lean` imports `Rule30PeriodTwoSideways` and re-proves the packed bridge against
`Rule30Ether.drv` itself:

```lean
theorem drv_eq_testBit : ∀ t p, Rule30Ether.drv altCol empty t p = (B t).testBit p
theorem u_eq (s)       : u empty s = (B (2 * s + 1)).testBit 1
```

with the checkpoints, the 154-symbol prefix, `no_small_period_CQ` and `refutes_transients_CQ`
transported to `u empty`. **Its whole axiom closure is `[propext, Quot.sound]` — no `sorryAx`.**

So the *quotable* finite theorems about the official object live there, and this file keeps its
standalone copies (so it still checks with no library) as the cross-check. `definition_audit.py`
covers the textual agreement; `CQ_Bridged.lean` supplies the `defeq` link.

## What did *not* change

`no_small_period` and its relatives quantify the onset at `0`, which does not match eventual
periodicity. The correct target has the transient explicit,

```lean
∀ T P, 0 < P → ∃ s, T ≤ s ∧ u empty (s + P) ≠ u empty s
```

and `CQ_Bridged.lean`'s `refutes_transients_CQ` gives the per-period finite version, driven by
`lastMismatch P 500`. It is still per-period and horizon-bounded, so it is a certificate, not the
universal statement.

## Attempt log — what failed on the way


| # | attempt | outcome |
|---|---|---|
| 1 | `decide` on `drv` directly | exponential (`3^t`); abandoned for brick 2 |
| 2 | `rule false true true = false` | my error — it is `true` |
| 3 | `ring` in the bit lemma | not in core; replaced by `Nat.mul_comm` reasoning, then by removing `<<<`/`>>>` entirely |
| 4 | `Nat.testBit_eq_false_of_lt` | does not exist; `Nat.testBit_lt_two_pow` is the one |
| 5 | `2*m = m <<< 1` rewrite chain | fought `Nat.shiftLeft_eq`; dropped shifts for `2 * y` and `y / 2` so `Nat.testBit_succ` applies |
| 6 | `force` as `y − y % 2 + b` | subtraction bit lemmas unavailable; `2 * (y/2) + b` lets `omega` close both force lemmas |
| 7 | `decide` at `s = 146` | `maxRecDepth` exceeded; raised to `1e6` |
| 8 | `blacks` used before definition | added |
| 9 | period bound `s + P ≤ 400` | off by one — the range gives `401` |
| 10 | `finite_factor_growth (N)` | accidentally the same statement as the target; replaced by a concrete witness |
| 11 | `not_lt_of_ge` | Mathlib-only; `omega` |
| 12 | `not_eventually_constant` | **not provable from a finite certificate** — a transient can outrun the horizon. Removed rather than `sorry`'d, and the reason *is* the wall |
| 13 | `periodCheck 256 800` | ≈ 45 s of kernel reduction; kept `128 × 500` (~6 s) |
| 14 | `(h s)` orientation in `no_period_from_zero` | needed `.symm` |
| 15 | `verify_statements` comparing shrinking vs padded runs | the check was wrong, not the lemma; restricted to equal conditions |
| 16 | `(B t).testBit p` for `p > t` in the bridge | avoided entirely by generalising `p` in the induction |

## Not claimed

`CQ01Empty`, `Q01Gap`, `3A`, `Problem1`. Nothing here proves the growth statement, and nothing here
touches the centre column.

