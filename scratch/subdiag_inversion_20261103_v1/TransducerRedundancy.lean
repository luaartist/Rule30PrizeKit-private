import ErrorConnector_Section3_GeneralPeriodAndBlockTree

/-! Redundancy check for the "transducer" layer requested. -/

open Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
open Ruliology.CellularAutomata.Rule30Jen

#check @Ruliology.CellularAutomata.Rule30DrivenLeft.L
#check @Ruliology.CellularAutomata.Rule30DrivenLeft.L_col0
#check @Ruliology.CellularAutomata.Rule30DrivenLeft.cell_eq_L
#check @Ruliology.CellularAutomata.Rule30DrivenLeft.cell_eq_L_effective

/-- `seam_center_true_forces_left` (my §1r Seam A) restated as the "true-center gate law":
    the LEFT column at time `t` is the negation of the centre one step later. -/
theorem seam_A_is_gate_law (t : Nat) (h : cell t 0 = true) :
    cell t (-1) = !(cell (t + 1) 0) := seam_center_true_forces_left t h