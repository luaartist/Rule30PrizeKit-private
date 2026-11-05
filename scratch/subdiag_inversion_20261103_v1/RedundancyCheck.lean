import ErrorConnector_Section3_GeneralPeriodAndBlockTree

/-! Redundancy check: are the four "rightward" lemmas already in the package? -/

open Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
open Ruliology.CellularAutomata.Rule30Jen

#check @Ruliology.CellularAutomata.Rule30MaskedJen.left_of_black
#check @Ruliology.CellularAutomata.Rule30MaskedJen.left_of_white
#check @Ruliology.CellularAutomata.Rule30MaskedJen.effective_boundary
#check @Ruliology.CellularAutomata.Rule30BlackRuns.nine_black

/-- `left_of_black` at `i = 1` restated in "rightward" form is EXACTLY `right_black_forces_next`.
    If this compiles, the lemma is a re-derivation, not a discovery. -/
theorem left_of_black_is_right_black_forces_next (t : Nat) (hc : cell t 1 = true) :
    cell (t + 1) 1 = !(cell t 0) := by
  have h : cell t 0 = !cell (t + 1) 1 := by
    have h0 := Ruliology.CellularAutomata.Rule30MaskedJen.left_of_black t (1 : Int) hc
    simpa using h0
  rw [h]
  cases cell (t + 1) 1 <;> rfl

/-- `left_of_white` at `i = 1` restated is EXACTLY `right_white_determines`. -/
theorem left_of_white_is_right_white_determines (t : Nat) (hc : cell t 1 = false) :
    cell (t + 1) 1 = xor (cell t 0) (cell t 2) := by
  have h : cell t 0 = xor (cell (t + 1) 1) (cell t 2) := by
    have h0 := Ruliology.CellularAutomata.Rule30MaskedJen.left_of_white t (1 : Int) hc
    simpa using h0
  rw [h]
  cases cell (t + 1) 1 <;> cases cell t 2 <;> rfl