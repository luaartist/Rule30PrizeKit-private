import CorePredicates
import BranchA_SliceCertificates
import BranchA_TailDescent
import PeriodTwo_SpacetimeBridge
import GeneralPeriod_Routes
import ProblemTwo_ProbabilityBridge

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches.ErrorTriage

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

/-!
# Error-Farming & Subgoal Triage Harness (`error_triage_probe.lean`)

This module audits and verifies (`0 sorryAx`) all subgoals extracted and discharged
during the error-farming pass across the theoretical branch modules:

1. **`BranchA_TailDescent.lean` (`0 sorryAx`)**:
   - `reconLeft_shift_carrier`
   - `subDiag_shift_carrier`
   - `branch_a_left_shift_plus_four_descent`
   - `descendBranchACarrier_prefix_zero`
   - `descendBranchACarrier_at_first_one`
   - `descendBranchACarrier_after_first_one`
   - `descendBranchACarrier_golden_mean`
   - `stepTwoShiftedCarrier_prefix_zero`
   - `stepTwoShiftedCarrier_at_first_one`
   - `stepTwoShiftedCarrier_after_first_one`
   - `stepTwoShiftedCarrier_golden_mean`
2. **`BranchA_SliceCertificates.lean` (`0 sorryAx`)**:
   - `reconLeft_zero_prefix_val`
   - `reconLeft_diag_k2`
   - `reconLeft_diag_k3`
   - `reconLeft_diag_k4`
   - `reconLeft_diag_k5`
   - `reconLeft_diag_k5_even_false`
   - `delta0_branch_a_exclusion` ($\Delta = 0$)
   - `delta1_branch_a_exclusion` ($\Delta = 1$)
   - `delta3_branch_a_exclusion` ($\Delta = 3$)
   - `delta4_branch_a_exclusion` ($\Delta = 4$)
   - `delta2_branch_a_exclusion_non_div4` ($\Delta = 2, n \not\equiv 0 \pmod 4$)
3. **`PeriodTwo_SpacetimeBridge.lean` (`0 sorryAx`)**:
   - `exists_first_one_of_not_all_false`
   - `not_all_false_of_subDiagSurvives`
   - `exists_first_one_of_subDiagSurvives`
   - `branch_b_zeroFirst_two_prefix_four_zero`
   - `branch_b_zeroFirst_two_has_first_one_of_survives`
4. **`GeneralPeriod_Routes.lean` (`0 sorryAx`)**:
   - `no_band_collision_within_causal_subcone`
5. **`ProblemTwo_ProbabilityBridge.lean` (`0 sorryAx`)**:
   - `standard_problem2_alone_does_not_imply_problem1`
-/

/-- Pure `0 sorryAx` version of `branch_b_zeroFirst_two_has_first_one` taking `hSurv2` explicitly. -/
theorem branch_b_zeroFirst_two_has_first_one_of_survives
    (b : Nat → Bool) (M : Nat)
    (hB : BranchBCandidateSurvives b M)
    (hSurv2 : SubDiagSurvives (zeroFirst 2 b) M) :
    ∃ (n Delta : Nat),
      4 ≤ n ∧
      M = 2 * n + Delta ∧
      (∀ i : Nat, i < n → (zeroFirst 2 b) i = false) ∧
      (zeroFirst 2 b) n = true ∧
      (zeroFirst 2 b) (n + 1) = false := by
  have hM1 : 1 ≤ M := by
    have hM8 : 8 ≤ M := hB.1
    omega
  have hGM2 : GoldenMean (zeroFirst 2 b) :=
    zeroFirst_preserves_golden_mean 2 b hB.2.2.2.2.2.1
  obtain ⟨n, Delta, hM, hPref, hOne, hNext⟩ :=
    exists_first_one_of_subDiagSurvives (zeroFirst 2 b) M hM1 hGM2 hSurv2
  have hPref4 := branch_b_zeroFirst_two_prefix_four_zero b M hB
  have hn4 : 4 ≤ n := by
    by_cases h4 : 4 ≤ n
    · exact h4
    · exfalso
      have hFalse := hPref4 n (by omega)
      rw [hFalse] at hOne
      contradiction
  exact ⟨n, Delta, hn4, hM, hPref, hOne, hNext⟩

#print axioms reconLeft_shift_carrier
#print axioms subDiag_shift_carrier
#print axioms branch_a_left_shift_plus_four_descent
#print axioms descendBranchACarrier_prefix_zero
#print axioms descendBranchACarrier_at_first_one
#print axioms descendBranchACarrier_after_first_one
#print axioms descendBranchACarrier_golden_mean
#print axioms stepTwoShiftedCarrier_prefix_zero
#print axioms stepTwoShiftedCarrier_at_first_one
#print axioms stepTwoShiftedCarrier_after_first_one
#print axioms stepTwoShiftedCarrier_golden_mean
#print axioms reconLeft_diag_k2
#print axioms reconLeft_diag_k3
#print axioms reconLeft_diag_k4
#print axioms reconLeft_diag_k5
#print axioms delta0_branch_a_exclusion
#print axioms delta1_branch_a_exclusion
#print axioms delta3_branch_a_exclusion
#print axioms delta4_branch_a_exclusion
#print axioms delta2_branch_a_exclusion_non_div4
#print axioms exists_first_one_of_subDiagSurvives
#print axioms branch_b_zeroFirst_two_has_first_one_of_survives
#print axioms branch_c_alternating_triangle_rigidity
#print axioms fault_line_initial_defect
#print axioms branch_a_carrier_shift_invariant
#print axioms branch_a_normalized_delta_invariant
#print axioms no_band_collision_within_causal_subcone
#print axioms standard_problem2_alone_does_not_imply_problem1

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches.ErrorTriage
