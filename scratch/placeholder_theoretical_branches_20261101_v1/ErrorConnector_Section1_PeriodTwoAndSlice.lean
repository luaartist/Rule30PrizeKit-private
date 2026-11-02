import CorePredicates
import BranchA_SliceCertificates
import BranchA_TailDescent
import PeriodTwo_SpacetimeBridge
import BlockTree_BoundaryClosure
import WarningExchangeConnector

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

/-!
# Modular Error Connector — Section 1: Period-2 Bridge, Slice Certificates ($\Delta \in \{0..11\}$), & Tail Descent

GREP TAG PREFIX: `SECTION1_ERROR_CONNECTOR::`

This module isolates **Section 1** (`PeriodTwo_SpacetimeBridge.lean`, `BranchA_SliceCertificates.lean`,
`BranchA_TailDescent.lean`) and verifies (`0 sorryAx`) the complete closure of the $\Delta = 2$
(`4 ∣ n`) frontier via wavefront diagonals $k = 6, 7, 8, 9, 10$ across the **4-vector center
residue decomposition** (`n % 16 ∈ {0, 4, 8, 12}`), promoting Node `S1-N5-Delta2-Div4-DeepWavefront`
to `.provedClosed` (`+1`).
-/

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1. 4-Vector Center Residue Decomposition of Δ = 2 (`4 ∣ n`) (`0 sorryAx`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **4-Vector Center Residue Components for $\Delta = 2, 4 \mid n$**:
    Maps the 4 residue classes of $4 \mid n \pmod{16}$ (`{0, 4, 8, 12}`) to the 4 orthogonal
    center-manifold components $(V_1, V_2, V_3, V_4)$, each refuted by its exact wavefront cut:
    - `v1_mod16_0` (`n % 16 = 0`): refuted at `(s = 2, j = 1)` on $k = 7$ (`(2n + 4) % 32 = 4`),
    - `v2_mod16_4` (`n % 16 = 4`): refuted at `(s = 2, j = 1)` on $k = 7$ (`(2n + 4) % 32 = 12`),
    - `v3_mod16_8` (`n % 16 = 8`): refuted at `(s = 3, j = 0)` on $k = 8$ (`(2n + 5) % 32 = 21`),
    - `v4_mod16_12` (`n % 16 = 12`): $k = 8$ + `GoldenMean` force `b(n+3)=true, b(n+4)=false`,
      then refuted at `(s = 3, j = 1)` on $k = 9$ (`n % 32 = 28`) or `(s = 4, j = 0)` on $k = 10$ (`n % 32 = 12`). -/
inductive Delta2CenterFourVectorComponent where
  | v1_mod16_0
  | v2_mod16_4
  | v3_mod16_8
  | v4_mod16_12
  deriving DecidableEq, Repr

/-- Projects any `n` with `4 ∣ n` onto its canonical 4-vector center residue component. -/
def projectDelta2CenterFourVector (n : Nat) : Delta2CenterFourVectorComponent :=
  if n % 16 = 0 then .v1_mod16_0
  else if n % 16 = 4 then .v2_mod16_4
  else if n % 16 = 8 then .v3_mod16_8
  else .v4_mod16_12

/-- **Section 1 Proof-Mined Theorem 4 (`0 sorryAx`)**:
    Every `n` with `n % 4 = 0` maps to one of the 4 center components and is unconditionally
    excluded at $\Delta = 2$, completing `branch_a_delta_le_4_exclusion` with `0 sorryAx`. -/
theorem delta2_four_vector_center_complete_exclusion
    (b : Nat → Bool) (n : Nat) (hMod4 : n % 4 = 0) :
    (projectDelta2CenterFourVector n = .v1_mod16_0 ∨
     projectDelta2CenterFourVector n = .v2_mod16_4 ∨
     projectDelta2CenterFourVector n = .v3_mod16_8 ∨
     projectDelta2CenterFourVector n = .v4_mod16_12) ∧
    ¬ BranchACandidateSurvives b n 2 := by
  refine ⟨?_, delta2_branch_a_exclusion_div4 b n hMod4⟩
  unfold projectDelta2CenterFourVector
  by_cases h0 : n % 16 = 0
  · simp [h0]
  · by_cases h4 : n % 16 = 4
    · simp [h4]
    · by_cases h8 : n % 16 = 8
      · simp [h8]
      · simp [h0, h4, h8]

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §2. Section 1 Modular Error Connector Manifest (`section1ErrorConnectorManifest`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Modular error connector manifest for **Section 1** (Period-2 Bridge, Branch A Slice
    Certificates $\Delta \in \{0..11\}$, and Branch A Tail Descent).
    Node `S1-N5-Delta2-Div4-DeepWavefront` is now promoted to `.provedClosed` (`+1`)! -/
def section1ErrorConnectorManifest : SectionErrorConnectorManifest where
  sectionId   := "SECTION-1-PERIOD2-AND-SLICE"
  sectionName := "Period-2 Spacetime Bridge, Slice Certificates (Δ=0..11), & Tail Descent"
  targetGoal  := "center_not_eventually_period_two"
  nodes :=
    [ { nodeId       := "S1-N1-Delta0-1-3-4-Exclusions"
        sectionId    := "SECTION-1"
        gateState    := .provedClosed
        reads        := ["reconLeft_zero_prefix_val", "reconLeft_diag_k2", "reconLeft_diag_k5"]
        writes       := ["delta0_branch_a_exclusion", "delta1_branch_a_exclusion", "delta3_branch_a_exclusion", "delta4_branch_a_exclusion"]
        warningClass := .tacticFragility
        exactGist    := "Δ ∈ {0, 1, 3, 4} unconditionally excluded with 0 sorryAx via wavefront diagonals k=1,2,5." },
      { nodeId       := "S1-N2-Delta5-to-11-SliceCheckers"
        sectionId    := "SECTION-1"
        gateState    := .provedClosed
        reads        := ["SliceCertificateValid"]
        writes       := ["delta5..delta11_branch_a_exclusion"]
        warningClass := .tacticFragility
        exactGist    := "Δ ∈ {5..11} finite-slice decision trees verified with 0 sorryAx." },
      { nodeId       := "S1-N3-Delta2-Wavefront-k6-ForcedBit"
        sectionId    := "SECTION-1"
        gateState    := .provedClosed
        reads        := ["reconLeft_diag_k4", "reconLeft_diag_k5"]
        writes       := ["reconLeft_diag_k6", "delta2_div4_forces_bn2", "delta2_mod8_zero_forces_bn2_true_bn3_false"]
        warningClass := .unsolvedGoals
        exactGist    := "Proved non-div4 exclusion and exact k=6 affine-XOR diagonal law forcing b(n+2) = decide (n % 8 = 0)." },
      { nodeId       := "S1-N4-TailDescent-StepTwoShift"
        sectionId    := "SECTION-1"
        gateState    := .boundaryGated
        reads        := ["reconLeft_shift_carrier", "subDiag_shift_carrier", "countdownRank_saturates_at_boundary"]
        writes       := ["stepTwoShiftedCarrier", "countdownRank_strict_decrease", "countdown_descent_complete_of_boundary_refuted"]
        warningClass := .blockTreeBoundaryGap
        exactGist    := "All 5 structural shift invariants and countdownRank boundary saturation/completion proved (0 sorryAx); requires finite horizon cap M > Δ." },
      { nodeId       := "S1-N5-Delta2-Div4-DeepWavefront"
        sectionId    := "SECTION-1"
        gateState    := .provedClosed
        reads        := ["reconLeft_diag_k6", "reconLeft_diag_k7", "reconLeft_diag_k8", "reconLeft_diag_k9_false_true", "reconLeft_diag_k10_false_true_false"]
        writes       := ["delta2_branch_a_exclusion_div4", "delta2_branch_a_exclusion", "branch_a_delta_le_4_exclusion"]
        warningClass := .tacticFragility
        exactGist    := "PROMOTED TO PROVED (+1): Complete 0 sorryAx exclusion of Δ=2 (4 ∣ n) across all 4 center residue classes n % 16 ∈ {0, 4, 8, 12} via diagonals k=7..10." } ]
  crossPath :=
    { src := "BranchA_SliceCertificates.branch_a_delta_le_4_exclusion"
      mid := "BranchA_TailDescent.stepTwoShiftedCarrier"
      dst := "PeriodTwo_SpacetimeBridge.center_not_eventually_period_two" }

/-- **Section 1 Error Connector Accounting Theorem (`0 sorry`)**:
    Verifies that `section1ErrorConnectorManifest` now has `4` proved closed nodes (`+1`),
    `1` boundary-gated node (`0`), and `0` open obstruction nodes (`-1`)! -/
theorem section1ErrorConnectorManifest_counts :
    section1ErrorConnectorManifest.provedCount = 4 ∧
    section1ErrorConnectorManifest.boundaryGatedCount = 1 ∧
    section1ErrorConnectorManifest.openObstructionCount = 0 := by
  decide

#print axioms reconLeft_diag_k6
#print axioms reconLeft_diag_k7
#print axioms reconLeft_diag_k8
#print axioms reconLeft_diag_k9
#print axioms reconLeft_diag_k10
#print axioms reconLeft_diag_k11
#print axioms delta6_certificate_valid
#print axioms delta5_branch_a_complete_exclusion
#print axioms delta6_branch_a_complete_exclusion
#print axioms delta7_branch_a_complete_exclusion
#print axioms delta8_branch_a_complete_exclusion
#print axioms delta9_branch_a_complete_exclusion
#print axioms delta10_branch_a_complete_exclusion
#print axioms delta11_branch_a_complete_exclusion
#print axioms branch_a_window_5_to_11_exclusion
#print axioms branch_a_delta_le_11_exclusion
#print axioms delta2_div4_forces_bn2
#print axioms delta2_mod8_zero_forces_bn2_true_bn3_false
#print axioms delta2_branch_a_exclusion_div4
#print axioms delta2_branch_a_exclusion
#print axioms branch_a_delta_le_4_exclusion
#print axioms delta2_four_vector_center_complete_exclusion
#print axioms branch_b_zeroFirst_two_preserves_subdiag
#print axioms branch_b_zeroFirst_two_reduces_to_branch_a
#print axioms period_two_aligned_onset
#print axioms right_col_carrier_golden_mean
#print axioms reconLeft_eq_spacetime_cell
#print axioms right_col_carrier_subdiag_j1_pinning
#print axioms right_col_carrier_subdiag_survives
#print axioms bit0_shielding_preserves_subdiag
#print axioms bit0_shielding_preserves_survival
#print axioms shielded_carrier_branch_c_of_b1_b3
#print axioms shielded_carrier_three_way_dichotomy
#print axioms period_two_center_dichotomy
#print axioms branch_a_left_shift_iterated_descent
#print axioms branch_a_reduces_to_canonical_n2
#print axioms branch_a_exclusion_of_canonical_n2_exclusion
#print axioms delta12_canonical_n2_exclusion
#print axioms branch_a_invariant_12_exclusion
#print axioms delta13_canonical_n2_exclusion
#print axioms branch_a_invariant_13_exclusion
#print axioms delta14_canonical_n2_exclusion
#print axioms branch_a_invariant_14_exclusion
#print axioms delta16_canonical_n2_exclusion
#print axioms branch_a_invariant_16_exclusion
#print axioms zeroFirst_succ_survives_stages_ge
#print axioms reconLeft_even_antidiag_top_bit_xor
#print axioms reconLeft_even_antidiag_forces_top_bit
#print axioms reconLeft_even_antidiag_unique_top_bit
#print axioms subDiagSurvives_unique_tail_of_seed_eq
#print axioms branch_a_unique_tail_of_seed_eq
#print axioms forcedContRefutes_sound
#print axioms delta15_canonical_n2_exclusion
#print axioms branch_a_invariant_15_exclusion
#print axioms delta17_canonical_n2_exclusion
#print axioms branch_a_invariant_17_exclusion
#print axioms delta18_canonical_n2_exclusion
#print axioms branch_a_invariant_18_exclusion
#print axioms delta19_canonical_n2_exclusion
#print axioms branch_a_invariant_19_exclusion
#print axioms delta20_canonical_n2_exclusion
#print axioms branch_a_invariant_20_exclusion
#print axioms branch_a_canonical_n2_window_12_to_20_exclusion
#print axioms branch_a_invariant_window_12_to_20_exclusion
#print axioms delta21_canonical_n2_exclusion
#print axioms branch_a_invariant_21_exclusion
#print axioms delta22_canonical_n2_exclusion
#print axioms branch_a_invariant_22_exclusion
#print axioms delta23_canonical_n2_exclusion
#print axioms branch_a_invariant_23_exclusion
#print axioms delta24_canonical_n2_exclusion
#print axioms branch_a_invariant_24_exclusion
#print axioms branch_a_canonical_n2_window_12_to_24_exclusion
#print axioms branch_a_invariant_window_12_to_24_exclusion
#print axioms branch_a_canonical_n2_window_0_to_24_exclusion
#print axioms branch_a_invariant_window_0_to_24_exclusion
#print axioms branch_a_all_excluded_of_pointwise_forced_refutation
#print axioms branch_a_all_excluded_of_param_bound_forced_refutation
#print axioms reconLeft_antidiag_succ_congr
#print axioms antidiag_state_sufficiency_forced_bit
#print axioms antidiag_state_sufficiency_step
#print axioms step_four_preserves_canonical_index
#print axioms stepTwoShiftedCarrier_base_stages_of_canonical_n2_exclusion
#print axioms stepTwoShiftedCarrier_base_stages_window_0_to_24
#print axioms stepTwoShiftedCarrier_shift_left_eq
#print axioms stepTwoShiftedCarrier_subDiag_stage_plus_two
#print axioms stepTwoShiftedCarrier_survives_all_stages_ge_two
#print axioms stepTwoShiftedCarrier_stage1_j1_eq
#print axioms section1ErrorConnectorManifest_counts

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
