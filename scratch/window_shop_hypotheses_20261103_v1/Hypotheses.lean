import ErrorConnector_Section3_GeneralPeriodAndBlockTree

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Rule30GeneralPeriod

/-!
## Window-shop bench — hypotheses stated, not proved

This file is a BENCH. Every `sorry` below is a hypothesis on display, deliberately left open so it
can be type-checked and compared against the module before anyone spends a night on it.
It is not imported by the module or the lakefile. See `BENCH.md` for the rationale and kill criteria.

Hard constraint from the module (`not_periodicCenterSub25Witness`, no hypotheses):
any hypothesis of the form "periodicity forces rows to agree past width `u − 25`" is
**self-defeating** — it would refute `hcenter` by an already-proved theorem. Such a hypothesis is the
target restated, not a lever. It is therefore excluded from this bench.
-/

/-! ### H1 — shape of a survivor law (template, PROVED trivially)

A law about the single pool survivor is the only shape not already implied by the rigidity law.
This template records exactly what such a law must supply: a property `Q` that `hcenter` forces on
some time, together with a proof that no time has `Q`. Anything that fits this shape closes the
problem; the open work is finding `Q`. -/

theorem survivor_law_template (Q : Nat → Prop)
    (hforces : ∀ T P : Nat, 0 < P → (∀ s, T ≤ s → cell (s + P) 0 = cell s 0) → ∃ t, Q t)
    (hno : ∀ t, ¬ Q t) :
    ∀ T P : Nat, 0 < P → ¬ (∀ s, T ≤ s → cell (s + P) 0 = cell s 0) := by
  intro T P hP hc
  obtain ⟨t, ht⟩ := hforces T P hP hc
  exact hno t ht

/-! ### H4 — the sparse-defect conjecture (OPEN)

If the centre period block has **exactly one** false phase, is column `-1` eventually periodic?
Perplexity's survey (2026-11-03) notes sparse-defect arguments need bounded gaps or uniform control,
which the unbounded locality radius denies — so this is the sharpest place where the two facts
collide. `sorry` here is the whole point: the statement is on display, not claimed.

Kill criterion: if this is provable by the same decimation argument that gives 35do, it is a
restatement and must be moved out of the bench. If it is false, a counterexample search should find
a period block with one false phase and aperiodic column `-1` on that class. -/

theorem one_free_bit_conjecture {T P : Nat} (hP : 1 < P)
    (hcenter : ∀ s, T ≤ s → cell (s + P) 0 = cell s 0)
    (hone : ∃ r, r < P ∧ cell (T + r) 0 = false ∧
              ∀ r', r' < P → cell (T + r') 0 = false → r' = r) :
    EventuallyPeriodic (fun n => cell n (-1)) := by
  sorry

/-! ### H2 — complexity on a false phase (OPEN, definition first)

The decimated form of 35do says: column `-1` is e.p. iff `n ↦ cell (T+r+nP) 1` is e.p. on every
false phase. Morse–Hedlund would close it if one could bound or lower-bound factor complexity there.
No complexity notion is defined in this project yet, so the definition is the first obligation. -/

/-- `f` has arbitrarily long runs of `true`. -/
def HasArbitraryLongRuns (f : Nat → Bool) : Prop :=
  ∀ k : Nat, ∃ n : Nat, ∀ i : Nat, i < k → f (n + i) = true

/-- H2, stated as an implication rather than a conjecture: on a false phase, the decimated column `+1`
    either is eventually periodic, or it has arbitrarily long true runs. The first branch closes the
    problem through 35do; the second is where a complexity argument would have to live. -/
theorem false_phase_dichotomy {T P r : Nat} (hP : 0 < P) (hr : r < P)
    (hcenter : ∀ s, T ≤ s → cell (s + P) 0 = cell s 0)
    (hc : cell (T + r) 0 = false) :
    EventuallyPeriodic (fun n => cell (T + r + n * P) 1) ∨
      HasArbitraryLongRuns (fun n => cell (T + r + n * P) 1) := by
  sorry

/-! ### H3 — rank route (OPEN, shape only)

Perplexity calls the algebraic route "potentially the most concrete avenue", with the caveat that the
`OR` makes Rule 30 nonlinear, so agreement is not linear over GF(2) without a new bridge. Recording
the *shape* only; no matrix machinery exists in this project yet. -/

/-- A rank statement would have to contradict the `u − 25` rigidity. Stated as an opaque obligation
    so it cannot be mistaken for progress. -/
def RankObstruction : Prop :=
  ∀ T P : Nat, 0 < P → (∀ s, T ≤ s → cell (s + P) 0 = cell s 0) → False

theorem rank_route_would_close (h : RankObstruction) :
    ∀ T P : Nat, 0 < P → ¬ (∀ s, T ≤ s → cell (s + P) 0 = cell s 0) :=
  h

/-! ### H5 — DEAD, recorded so it is not re-proposed

"The locality radius of some column is bounded" is false: 35de/35df give radius `|c| + 1`, and the
radius is unbounded away from the centre. Kept as a comment, not as a live hypothesis. -/
