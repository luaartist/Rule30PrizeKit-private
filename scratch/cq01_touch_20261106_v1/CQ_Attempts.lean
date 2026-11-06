/-
# What happens when you touch the CQ line: the attempts

Every experiment below is checked against the real module. `trace_state` prints the goal *at the
point of contact*, so the build log is the record of what it looks like to be stuck there. A5 and A6
are meant to fail; their error messages are part of the output.
-/
import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways
open Rule30Jen

/-! ## A1 — the D1 hypothesis, unfolded. This is what a proof would have to produce. -/
example : EventuallyPeriodic (u empty) := by
  unfold EventuallyPeriodic
  trace_state
  sorry

/-! ## A2 — and what refuting it looks like: it starts with a pair, not with data. -/
example : ¬ EventuallyPeriodic (u empty) := by
  unfold EventuallyPeriodic
  intro h
  trace_state
  sorry

/-! ## A3 — `CQ01Empty` itself. One line, after unfolding. -/
example : CQ01Empty := by
  unfold CQ01Empty
  trace_state
  sorry

/-! ## A4 — `CQ01` through the `Psi` form: the quantifier is over every finitely supported `R`. -/
example : Rule30PeriodTwoCoupled.CQ01 := by
  rw [CQ01_iff_Psi]
  intro R hR
  trace_state
  sorry

/-! ## A5 — the door that is not there: `CQ01Empty` does *not* give `CQ01`. Expected to fail. -/
example (h : CQ01Empty) : Rule30PeriodTwoCoupled.CQ01 := by
  rw [CQ01_iff_Psi]
  intro R hR
  exact h

/-! ## A6 — `decide` on the D1 hypothesis. Expected to fail: it is an unbounded ∃. -/
example : EventuallyPeriodic (u empty) := by decide

/-! ## A7 — supply what the data does give: every period ≤ 128 is broken. Look at what is left. -/
example : ∀ P, 1 ≤ P → P ≤ 128 → ∃ s, u empty s ≠ u empty (s + P) := by
  intro P hP hP128
  trace_state
  sorry

/-! ## A8 — the `R2` orbit, computed. These are the right halves the R2 door trades between. -/
#eval (List.range 6).map (fun p => R2 empty p)
#eval (List.range 8).map (fun p => R2 (R2 empty) p)
#eval (List.range 10).map (fun p => R2 (R2 (R2 empty)) p)
/-! ## A9 — how far the library's own `u` can be *computed*. `drv` is exponential in `t`, so this
stops quickly; a packed recurrence (as in `../cq01_proofs_20261106_v1/UEmpty.lean`) is what makes
`s = 146` reachable at all. -/
#eval (List.range 6).map (fun s => u empty s)
