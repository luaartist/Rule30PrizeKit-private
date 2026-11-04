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

/-! ### H2 — Right-special factor port (`WordsAutomata.lean:434–488`) & demoted run-length form

#### Constructive (`[propext]`, `0 Classical.choice`) port from `equivalents/Rule30Equivalents/WordsAutomata.lean`

- **Source**: `equivalents/Rule30Equivalents/WordsAutomata.lean`, lines 434–468 (`65f9faf`).
- **Why this replaces `factorCount` / `Set.ncard`**: `WordsAutomata.lean` already states the
  Morse–Hedlund right-extension criterion purely in `List Bool` and `Prop` (`OccursThen`,
  `RightSpecial`). The only source of `Classical.choice` in `determined_of_not_rightSpecial`
  (line 451) was `by_contra hne` placed before the `Bool` case-split `cases b (i + n) <;> cases b (i' + n)`.
  Case-splitting the two `Bool` values first eliminates `by_contra` and yields a choice-free
  determinism lemma (`occursThen_ofFn`, `determined_of_not_rightSpecial`, and
  `predictiveWindow_of_not_rightSpecial` all land at `[propext]` only — `0 sorryAx`,
  `0 Classical.choice`, `0 Quot.sound`), now promoted byte-identically from bench commit `861c4e0`
  into `§1w` (`Theorems 35dq–35du`) of `ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean`. -/

/-- Forward closure lemma (`WordsAutomata.lean:474–477` + `Rule30PredictiveWindow.lean:43`):
    if no word of length `n` is right-special in `b`, then `b` is eventually periodic.
    (Kept on the bench because `eventuallyPeriodic_of_predictive_window` uses `Rule30Jen.pigeonhole`,
    which touches `Classical.byContradiction`.) -/
theorem eventuallyPeriodic_of_not_rightSpecial {b : Nat → Bool} {n : Nat}
    (h : ¬ ∃ w : List Bool, w.length = n ∧ RightSpecial b w) :
    EventuallyPeriodic b :=
  eventuallyPeriodic_of_predictive_window (predictiveWindow_of_not_rightSpecial h)

/-- Classical biconditional on display (`sorry` here; proved with Mathlib/`Set.ncard` at
    `equivalents/Rule30Equivalents/WordsAutomata.lean:471`):
    `b` is not eventually periodic iff it has a right-special factor of every length. -/
theorem not_eventuallyPeriodic_iff_rightSpecial_bench (b : Nat → Bool) :
    ¬ EventuallyPeriodic b ↔ ∀ n, ∃ w : List Bool, w.length = n ∧ RightSpecial b w := by
  sorry

/-- H2 (restated in true Morse–Hedlund / `RightSpecial` form): on any false phase `r < P`,
    if the decimated column `+1` has a word length `n` with no right-special factor, it is
    eventually periodic (proved above). Conversely, if it is not eventually periodic, it has a
    right-special factor of every length `n` (classical `WordsAutomata.lean:471`). -/
theorem false_phase_rightSpecial_dichotomy {T P r : Nat} (hP : 0 < P) (hr : r < P)
    (hcenter : ∀ s, T ≤ s → cell (s + P) 0 = cell s 0)
    (hc : cell (T + r) 0 = false) :
    EventuallyPeriodic (fun n => cell (T + r + n * P) 1) ∨
      ∀ n, ∃ w : List Bool, w.length = n ∧
        RightSpecial (fun m => cell (T + r + m * P) 1) w := by
  sorry

/-! #### Demoted H2 run-length proxy (kept on record so it is not re-proposed)

The statement below, `e.p.(f) ∨ HasArbitraryLongRuns(f)`, is **false as a general claim** about Boolean
sequences. Counterexample (raised in external review, confirmed): `b(n) = 1` iff `n` is a perfect
square. Then `b` is not eventually periodic, gaps between `1`s are `2k + 1` so unbounded, and yet every
`1`-run has length 1 — so `HasArbitraryLongRuns b` is false. -/

/-- `f` has arbitrarily long runs of `true`. -/
def HasArbitraryLongRuns (f : Nat → Bool) : Prop :=
  ∀ k : Nat, ∃ n : Nat, ∀ i : Nat, i < k → f (n + i) = true

/-- DEMOTED (refuted for general `f : Nat → Bool` by the indicator of squares). -/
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

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
