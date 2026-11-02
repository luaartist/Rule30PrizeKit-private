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
`BranchA_TailDescent.lean`) and mines new `0 sorryAx` theorems along the $k = 6$ wavefront diagonal
(`d + r = 2 * n + 6`) for the $\Delta = 2$ (`4 ∣ n`) frontier, together with the Section 1 VLIW
Ternary Error Connector Manifest (`section1ErrorConnectorManifest`).
-/

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1. Proof-Mined `0 sorryAx` Lemmas: Exact k = 6 Wavefront Diagonal & Forced b(n + 2)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Period-16 base pattern along the $k = 6$ wavefront diagonal `d + r = 2 * n + 6`
    when `b (n + 2) = false`:
    `d % 16 ∈ {0, 1, 3, 5, 6, 7, 10, 12}`. -/
def diagK6Base (d : Nat) : Bool :=
  decide
    (d % 16 = 0 ∨ d % 16 = 1 ∨ d % 16 = 3 ∨ d % 16 = 5 ∨
     d % 16 = 6 ∨ d % 16 = 7 ∨ d % 16 = 10 ∨ d % 16 = 12)

/-- **Section 1 Proof-Mined Theorem 1 (`0 sorry`)**:
    Along the $k = 6$ wavefront diagonal `d + r = 2 * n + 6`, for EVERY carrier `b` with
    zero prefix `< n`, `b n = true`, and `b (n + 1) = false`, the value of `reconLeft b d r`
    for all `1 ≤ d` is given by the exact affine-XOR law:
    `reconLeft b d r = xor (b (n + 2)) (diagK6Base d)`.
    Flipping the boundary carrier bit `b (n + 2)` complements the entire $k = 6$ diagonal! -/
theorem reconLeft_diag_k6 (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true)
    (hbn1 : b (n + 1) = false) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * n + 6 →
      reconLeft b d r = xor (b (n + 2)) (diagK6Base d)
  | 1, _, r, hSum => by
      have hr : r = 2 * n + 5 := by omega
      subst hr
      dsimp [reconLeft, recoverLeftBit, diagK6Base]
      have hOdd : (2 * n + 5) % 2 = 1 := by omega
      have hEven : (2 * n + 5 + 1) % 2 = 0 := by omega
      have hDiv : (2 * n + 5) / 2 = n + 2 := by omega
      simp [hOdd, hEven, hDiv]
  | 2, _, r, hSum => by
      have hr : r = 2 * n + 4 := by omega
      subst hr
      have hq := reconLeft_diag_k5 b n hPrefix hbn hbn1 1 (by omega) (2 * n + 4) (by omega)
      have hnq := reconLeft_diag_k6 b n hPrefix hbn hbn1 1 (by omega) (2 * n + 5) (by omega)
      rw [reconLeft_succ_succ b 0 (2 * n + 4), hq, hnq]
      dsimp [reconLeft, recoverLeftBit, diagK6Base]
      have hEven : (2 * n + 4) % 2 = 0 := by omega
      simp [hEven]
  | d + 3, _, r, hSum => by
      have hq := reconLeft_diag_k5 b n hPrefix hbn hbn1 (d + 2) (by omega) r (by omega)
      have hnq := reconLeft_diag_k6 b n hPrefix hbn hbn1 (d + 2) (by omega) (r + 1) (by omega)
      have hright := reconLeft_diag_k4 b n hPrefix hbn hbn1 (d + 1) (by omega) r (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hnq, hright]
      dsimp [recoverLeftBit, diagK6Base]
      have hMod16 :
          d % 16 = 0 ∨ d % 16 = 1 ∨ d % 16 = 2 ∨ d % 16 = 3 ∨
          d % 16 = 4 ∨ d % 16 = 5 ∨ d % 16 = 6 ∨ d % 16 = 7 ∨
          d % 16 = 8 ∨ d % 16 = 9 ∨ d % 16 = 10 ∨ d % 16 = 11 ∨
          d % 16 = 12 ∨ d % 16 = 13 ∨ d % 16 = 14 ∨ d % 16 = 15 := by omega
      rcases hMod16 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
      · have a1 : (d + 1) % 8 = 1 := by omega
        have a2 : (d + 2) % 8 = 2 := by omega
        have a3 : (d + 2) % 16 = 2 := by omega
        have a4 : (d + 3) % 16 = 3 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 2 := by omega
        have a2 : (d + 2) % 8 = 3 := by omega
        have a3 : (d + 2) % 16 = 3 := by omega
        have a4 : (d + 3) % 16 = 4 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 3 := by omega
        have a2 : (d + 2) % 8 = 4 := by omega
        have a3 : (d + 2) % 16 = 4 := by omega
        have a4 : (d + 3) % 16 = 5 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 4 := by omega
        have a2 : (d + 2) % 8 = 5 := by omega
        have a3 : (d + 2) % 16 = 5 := by omega
        have a4 : (d + 3) % 16 = 6 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 5 := by omega
        have a2 : (d + 2) % 8 = 6 := by omega
        have a3 : (d + 2) % 16 = 6 := by omega
        have a4 : (d + 3) % 16 = 7 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 6 := by omega
        have a2 : (d + 2) % 8 = 7 := by omega
        have a3 : (d + 2) % 16 = 7 := by omega
        have a4 : (d + 3) % 16 = 8 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 7 := by omega
        have a2 : (d + 2) % 8 = 0 := by omega
        have a3 : (d + 2) % 16 = 8 := by omega
        have a4 : (d + 3) % 16 = 9 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 0 := by omega
        have a2 : (d + 2) % 8 = 1 := by omega
        have a3 : (d + 2) % 16 = 9 := by omega
        have a4 : (d + 3) % 16 = 10 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 1 := by omega
        have a2 : (d + 2) % 8 = 2 := by omega
        have a3 : (d + 2) % 16 = 10 := by omega
        have a4 : (d + 3) % 16 = 11 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 2 := by omega
        have a2 : (d + 2) % 8 = 3 := by omega
        have a3 : (d + 2) % 16 = 11 := by omega
        have a4 : (d + 3) % 16 = 12 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 3 := by omega
        have a2 : (d + 2) % 8 = 4 := by omega
        have a3 : (d + 2) % 16 = 12 := by omega
        have a4 : (d + 3) % 16 = 13 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 4 := by omega
        have a2 : (d + 2) % 8 = 5 := by omega
        have a3 : (d + 2) % 16 = 13 := by omega
        have a4 : (d + 3) % 16 = 14 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 5 := by omega
        have a2 : (d + 2) % 8 = 6 := by omega
        have a3 : (d + 2) % 16 = 14 := by omega
        have a4 : (d + 3) % 16 = 15 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 6 := by omega
        have a2 : (d + 2) % 8 = 7 := by omega
        have a3 : (d + 2) % 16 = 15 := by omega
        have a4 : (d + 3) % 16 = 0 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 7 := by omega
        have a2 : (d + 2) % 8 = 0 := by omega
        have a3 : (d + 2) % 16 = 0 := by omega
        have a4 : (d + 3) % 16 = 1 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 8 = 0 := by omega
        have a2 : (d + 2) % 8 = 1 := by omega
        have a3 : (d + 2) % 16 = 1 := by omega
        have a4 : (d + 3) % 16 = 2 := by omega
        simp [a1, a2, a3, a4]

/-- **Section 1 Proof-Mined Theorem 2 (`0 sorry`)**:
    For any $\Delta = 2$ Branch A survivor (`BranchACandidateSurvives b n 2`) with `n % 4 = 0`,
    stage `s = 2, j = 0` (`d = 2 * n + 4, r = 2, d + r = 2 * n + 6`) uniquely forces the
    next carrier bit `b (n + 2) = decide (n % 8 = 0)`! -/
theorem delta2_div4_forces_bn2 (b : Nat → Bool) (n : Nat)
    (hMod4 : n % 4 = 0)
    (hSurv : BranchACandidateSurvives b n 2) :
    b (n + 2) = decide (n % 8 = 0) := by
  rcases hSurv with ⟨_hn, hPref, hbn, hbn1, _hGM, hSub⟩
  have h20 := (hSub 2).1
  unfold subDiag at h20
  have hVal := reconLeft_diag_k6 b n hPref hbn hbn1 (2 * n + 2 + 2) (by omega) (2 + 0) (by omega)
  rw [hVal] at h20
  unfold diagK6Base at h20
  have hMod8 : n % 8 = 0 ∨ n % 8 = 4 := by omega
  rcases hMod8 with h0 | h4
  · have hd16 : (2 * n + 2 + 2) % 16 = 4 := by omega
    simp [hd16, h0] at h20 ⊢
    cases hB : b (n + 2) <;> simp [hB] at h20 ⊢
  · have hd16 : (2 * n + 2 + 2) % 16 = 12 := by omega
    simp [hd16, h4] at h20 ⊢
    cases hB : b (n + 2) <;> simp [hB] at h20 ⊢

/-- **Section 1 Proof-Mined Theorem 3 (`0 sorry`)**:
    When `n % 8 = 0`, any $\Delta = 2$ Branch A survivor has `b (n + 2) = true`, and therefore
    by the Golden Mean invariant (`(b (n + 2) && b (n + 3)) = false`) has `b (n + 3) = false`! -/
theorem delta2_mod8_zero_forces_bn2_true_bn3_false (b : Nat → Bool) (n : Nat)
    (hMod8 : n % 8 = 0)
    (hSurv : BranchACandidateSurvives b n 2) :
    b (n + 2) = true ∧ b (n + 3) = false := by
  have hMod4 : n % 4 = 0 := by omega
  have hbn2 : b (n + 2) = true := by
    rw [delta2_div4_forces_bn2 b n hMod4 hSurv]
    simp [hMod8]
  rcases hSurv with ⟨_hn, _hPref, _hbn, _hbn1, hGM, _hSub⟩
  have hAdj := hGM (n + 2)
  rw [hbn2] at hAdj
  cases hbn3 : b (n + 3)
  · exact ⟨hbn2, rfl⟩
  · rw [hbn3] at hAdj
    contradiction

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §2. Section 1 Modular Error Connector Manifest (`section1ErrorConnectorManifest`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Modular error connector manifest for **Section 1** (Period-2 Bridge, Branch A Slice
    Certificates $\Delta \in \{0..11\}$, and Branch A Tail Descent). -/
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
        reads        := ["reconLeft_shift_carrier", "subDiag_shift_carrier"]
        writes       := ["stepTwoShiftedCarrier", "countdownRank_strict_decrease"]
        warningClass := .blockTreeBoundaryGap
        exactGist    := "All 5 structural shift invariants proved (0 sorryAx); requires finite horizon cap M > Δ so countdownRank M Δ strictly decreases." },
      { nodeId       := "S1-N5-Delta2-Div4-DeepWavefront"
        sectionId    := "SECTION-1"
        gateState    := .openObstruction
        reads        := ["reconLeft_diag_k6", "delta2_div4_forces_bn2"]
        writes       := ["delta2_branch_a_exclusion_div4"]
        warningClass := .unsolvedGoals
        exactGist    := "Remaining Δ=2 (4 ∣ n) subcase requires extending wavefront induction from k=6 to k ≥ 7." } ]
  crossPath :=
    { src := "BranchA_SliceCertificates.reconLeft_diag_k6"
      mid := "BranchA_TailDescent.stepTwoShiftedCarrier"
      dst := "PeriodTwo_SpacetimeBridge.center_not_eventually_period_two" }

/-- **Section 1 Error Connector Accounting Theorem (`0 sorry`)**:
    Verifies that `section1ErrorConnectorManifest` has `3` proved closed nodes (`+1`),
    `1` boundary-gated node (`0`), and `1` exact open obstruction node (`-1`). -/
theorem section1ErrorConnectorManifest_counts :
    section1ErrorConnectorManifest.provedCount = 3 ∧
    section1ErrorConnectorManifest.boundaryGatedCount = 1 ∧
    section1ErrorConnectorManifest.openObstructionCount = 1 := by
  decide

#print axioms reconLeft_diag_k6
#print axioms delta2_div4_forces_bn2
#print axioms delta2_mod8_zero_forces_bn2_true_bn3_false
#print axioms section1ErrorConnectorManifest_counts

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
