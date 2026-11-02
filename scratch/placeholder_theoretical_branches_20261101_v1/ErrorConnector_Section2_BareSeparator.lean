import CorePredicates
import BranchC_BareSeparator
import WarningExchangeConnector

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

/-!
# Modular Error Connector — Section 2: Branch C Bare Separator (`R30-BR-130`) & Fault-Wavefront Propagation

GREP TAG PREFIX: `SECTION2_ERROR_CONNECTOR::`

This module isolates **Section 2** (`BranchC_BareSeparator.lean`) and mines a major new
`0 sorryAx` structural theorem for Route C-A:

1. **`recoverLeftBit_not_next` (`0 sorry`)**:
   In `recoverLeftBit q right next_q = xor next_q (q || right)`, negating `next_q` unconditionally
   negates the output for all `q, right : Bool`.
2. **`fault_line_exact_complement_all_d` (`0 sorry`)**:
   Because every cell `(d', r')` strictly to the upper-left of the fault wavefront `d + r = 2 * k0 + 4`
   satisfies `d' + r' ≤ 2 * k0 + 3` (where `reconLeft b d' r' = alternatingTriangleValue d' r'` by
   `branch_c_alternating_triangle_rigidity`), the initial defect at `(1, 2 * k0 + 3)` propagates
   **without attenuation** along the **entire** fault line `d + r = 2 * k0 + 4` for all `1 ≤ d`:
   `reconLeft b d r = !(alternatingTriangleValue d r)`.
3. **`fault_line_defect_all_d` (`0 sorry`)**:
   Establishes `FaultLineDefectAt b k0 d r` for **every** `(d, r)` with `1 ≤ d` and `d + r = 2 * k0 + 4`!
4. **Section 2 Modular Error Connector Manifest (`section2ErrorConnectorManifest`)**.
-/

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1. Proof-Mined `0 sorryAx` Theorems: Universal Fault-Line Defect Propagation
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Section 2 Proof-Mined Lemma 1 (`0 sorry`)**:
    Negating `next_q` in `recoverLeftBit q right next_q` unconditionally negates the result. -/
theorem recoverLeftBit_not_next (q right next_q : Bool) :
    recoverLeftBit q right (!next_q) = !(recoverLeftBit q right next_q) := by
  unfold recoverLeftBit
  cases q <;> cases right <;> cases next_q <;> rfl

/-- **Section 2 Proof-Mined Theorem 2 (`0 sorry`)**:
    Along the entire separator fault wavefront `d + r = 2 * k0 + 4`, for every `1 ≤ d`,
    `reconLeft b d r` is the exact Boolean complement `!(alternatingTriangleValue d r)`. -/
theorem fault_line_exact_complement_all_d
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * k0 + 4 →
      reconLeft b d r = !(alternatingTriangleValue d r)
  | 1, _, r, hSum => by
      have hr : r = 2 * k0 + 3 := by omega
      subst hr
      unfold alternatingTriangleValue alternatingPrefixCarrier
      dsimp [reconLeft, recoverLeftBit]
      have hOdd : (2 * k0 + 3) % 2 = 1 := by omega
      have hEvenNext : (2 * k0 + 3 + 1) % 2 = 0 := by omega
      have hDiv : (2 * k0 + 3) / 2 = k0 + 1 := by omega
      have hk1Odd : (k0 + 1) % 2 = 1 := by omega
      simp [hOdd, hEvenNext, hDiv, hz1, hk1Odd]
  | 2, _, r, hSum => by
      have hr : r = 2 * k0 + 2 := by omega
      subst hr
      have hq := hTri 1 (2 * k0 + 2) (by omega)
      have hright := hTri 0 (2 * k0 + 2) (by omega)
      have hnq := fault_line_exact_complement_all_d b k0 hEven hTri hz1 1 (by omega) (2 * k0 + 3) (by omega)
      rw [reconLeft_succ_succ b 0 (2 * k0 + 2), hq, hright, hnq, recoverLeftBit_not_next]
      rfl
  | d + 3, _, r, hSum => by
      have hq := hTri (d + 2) r (by omega)
      have hright := hTri (d + 1) r (by omega)
      have hnq := fault_line_exact_complement_all_d b k0 hEven hTri hz1 (d + 2) (by omega) (r + 1) (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hright, hnq, recoverLeftBit_not_next]
      rfl

/-- **Section 2 Proof-Mined Theorem 3 (`0 sorry`)**:
    Every point `(d, r)` with `1 ≤ d` on the fault wavefront `d + r = 2 * k0 + 4` carries a
    strict `FaultLineDefectAt b k0 d r` (`reconLeft b d r ≠ alternatingTriangleValue d r`). -/
theorem fault_line_defect_all_d
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (d r : Nat) (hd : 1 ≤ d) (hSum : d + r = 2 * k0 + 4) :
    FaultLineDefectAt b k0 d r := by
  refine ⟨hSum, ?_⟩
  have hComp := fault_line_exact_complement_all_d b k0 hEven hTri hz1 d hd r hSum
  rw [hComp]
  cases alternatingTriangleValue d r <;> decide

/-- **Section 2 Proof-Mined Corollary 4 (`0 sorry`)**:
    Any surviving Branch C candidate `BranchCSurvives b M k0` has a strict fault-line defect
    all the way down to the bottom edge `(d, r) = (2 * k0 + 4, 0)`. -/
theorem branch_c_bottom_edge_fault_defect
    (b : Nat → Bool) (M k0 : Nat)
    (hSurv : BranchCSurvives b M k0) :
    FaultLineDefectAt b k0 (2 * k0 + 4) 0 := by
  have hTri := branch_c_alternating_triangle_rigidity b M k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  exact fault_line_defect_all_d b k0 hEven hTri hz1 (2 * k0 + 4) 0 (by omega) (by omega)

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §2. Section 2 Modular Error Connector Manifest (`section2ErrorConnectorManifest`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Modular error connector manifest for **Section 2** (`BranchC_BareSeparator.lean`). -/
def section2ErrorConnectorManifest : SectionErrorConnectorManifest where
  sectionId   := "SECTION-2-BARE-SEPARATOR"
  sectionName := "Branch C Bare Separator (R30-BR-130) & Fault-Wavefront Propagation"
  targetGoal  := "branch_c_bare_separator_exclusion"
  nodes :=
    [ { nodeId       := "S2-N1-AlternatingTriangleRigidity"
        sectionId    := "SECTION-2"
        gateState    := .provedClosed
        reads        := ["reconLeft_cone_locality"]
        writes       := ["branch_c_alternating_triangle_rigidity"]
        warningClass := .tacticFragility
        exactGist    := "Proved (0 sorryAx): reconLeft b d r = alternatingTriangleValue d r for all d + r ≤ 2*k0 + 3." },
      { nodeId       := "S2-N2-UniversalFaultLinePropagation"
        sectionId    := "SECTION-2"
        gateState    := .provedClosed
        reads        := ["branch_c_alternating_triangle_rigidity", "recoverLeftBit_not_next"]
        writes       := ["fault_line_exact_complement_all_d", "fault_line_defect_all_d", "branch_c_bottom_edge_fault_defect"]
        warningClass := .unsolvedGoals
        exactGist    := "Proved (0 sorryAx): Defect at (1, 2*k0+3) propagates unattenuated along the entire fault line d + r = 2*k0 + 4 to (2*k0+4, 0)." },
      { nodeId       := "S2-N3-GoldenMeanRefutesAdjacentOnes"
        sectionId    := "SECTION-2"
        gateState    := .provedClosed
        reads        := ["GoldenMean"]
        writes       := ["no_adjacent_ones_of_golden_mean", "branch_c_subdiag_bounded_pinch"]
        warningClass := .tacticFragility
        exactGist    := "Proved (0 sorryAx): Any forced adjacent 11 pair in the tail contradicts GoldenMean b." },
      { nodeId       := "S2-N4-RouteCC-NormalizedShiftAdapter"
        sectionId    := "SECTION-2"
        gateState    := .boundaryGated
        reads        := ["fault_line_defect_all_d"]
        writes       := ["branch_c_bare_separator_exclusion_via_route_cc"]
        warningClass := .branchDuckingFallback
        exactGist    := "Conditional reduction shifting past the bare separator 2*k0 + 4 into Branch A." },
      { nodeId       := "S2-N5-PostFaultTailPinning"
        sectionId    := "SECTION-2"
        gateState    := .openObstruction
        reads        := ["fault_line_exact_complement_all_d", "branch_c_subdiag_bounded_pinch"]
        writes       := ["defect_propagation_forces_adjacent_ones"]
        warningClass := .unsolvedGoals
        exactGist    := "Remaining step: propagate from d + r = 2*k0 + 4 across stages s ≤ branchCHorizon M k0 to force b(i)=b(i+1)=true." } ]
  crossPath :=
    { src := "ErrorConnector_Section2_BareSeparator.fault_line_defect_all_d"
      mid := "BranchC_BareSeparator.no_adjacent_ones_of_golden_mean"
      dst := "PeriodTwo_SpacetimeBridge.center_not_eventually_period_two" }

/-- **Section 2 Error Connector Accounting Theorem (`0 sorry`)**:
    Verifies that `section2ErrorConnectorManifest` has `3` proved closed nodes (`+1`),
    `1` boundary-gated node (`0`), and `1` exact open obstruction node (`-1`). -/
theorem section2ErrorConnectorManifest_counts :
    section2ErrorConnectorManifest.provedCount = 3 ∧
    section2ErrorConnectorManifest.boundaryGatedCount = 1 ∧
    section2ErrorConnectorManifest.openObstructionCount = 1 := by
  decide

#print axioms recoverLeftBit_not_next
#print axioms fault_line_exact_complement_all_d
#print axioms fault_line_defect_all_d
#print axioms branch_c_bottom_edge_fault_defect
#print axioms section2ErrorConnectorManifest_counts

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
