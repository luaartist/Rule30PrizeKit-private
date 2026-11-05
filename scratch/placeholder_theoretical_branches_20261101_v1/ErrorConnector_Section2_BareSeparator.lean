import CorePredicates
import BranchC_BareSeparator
import BranchA_TailDescent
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

/-- **Section 2 Proof-Mined Theorem 5 (`0 sorry`)**:
    Tail-free rigidity up to diagonal `d + r ≤ 2 * k0 + 5`: because `reconLeft b d r` only reads
    carrier indices `i` with `2 * i + 2 ≤ d + r`, any cell with `d + r ≤ 2 * k0 + 5` only depends
    on `i ≤ k0 + 1`, which are completely fixed by `BranchCSurvives`. -/
theorem branch_c_diag5_tail_free_rigidity
    (b b' : Nat → Bool) (M M' k0 : Nat)
    (hSurv : BranchCSurvives b M k0)
    (hSurv' : BranchCSurvives b' M' k0)
    (d r : Nat) (hdr : d + r ≤ 2 * k0 + 5) :
    reconLeft b d r = reconLeft b' d r := by
  apply reconLeft_cone_locality b b' d r
  intro i hi
  by_cases hik0 : i < k0
  · rw [hSurv.2.2.2.1 i hik0, hSurv'.2.2.2.1 i hik0]
  · by_cases hiEq0 : i = k0
    · rw [hiEq0, hSurv.2.2.2.2.1, hSurv'.2.2.2.2.1]
    · have hiEq1 : i = k0 + 1 := by omega
      rw [hiEq1, hSurv.2.2.2.2.2.1, hSurv'.2.2.2.2.2.1]

/-- **Section 2 Proof-Mined Theorem 6 (`0 sorry`)**:
    Complete, unconditional exclusion of `M = 2 * k0 + 1` in Branch C across ALL `k0`!
    At `M = 2 * k0 + 1`, all three stage-0/1 probes `(M, 0)`, `(M, 1)`, `(M + 1, 1)` satisfy
    `d + r ≤ 2 * k0 + 3`, where `branch_c_alternating_triangle_rigidity` + the `7 × 4` toroidal
    periodicity `alternatingTriangleValue_mod_seven_four` refute survival across all `M % 7 ∈ {0..6}`. -/
theorem branch_c_delta1_complete_exclusion
    (b : Nat → Bool) (k0 : Nat) :
    ¬ BranchCSurvives b (2 * k0 + 1) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 1) k0 hSurv
  have h00 : subDiag b (2 * k0 + 1) 0 0 = alternatingTriangleValue ((2 * k0 + 1) % 7) 0 := by
    unfold subDiag
    rw [Nat.add_zero, Nat.add_zero, hTri (2 * k0 + 1) 0 (by omega)]
    exact alternatingTriangleValue_mod_seven_four (2 * k0 + 1) 0
  have h10 : subDiag b (2 * k0 + 1) 1 0 = alternatingTriangleValue ((2 * k0 + 1) % 7) 1 := by
    unfold subDiag
    rw [Nat.add_zero, Nat.zero_add, hTri (2 * k0 + 1) 1 (by omega)]
    exact alternatingTriangleValue_mod_seven_four (2 * k0 + 1) 1
  have h01 : subDiag b (2 * k0 + 1) 0 1 = alternatingTriangleValue ((2 * k0 + 1 + 1) % 7) 1 := by
    unfold subDiag
    rw [Nat.add_zero, hTri (2 * k0 + 1 + 1) 1 (by omega)]
    exact alternatingTriangleValue_mod_seven_four (2 * k0 + 1 + 1) 1
  have hs0 := hSurv.2.2.2.2.2.2.2.2 0
  have hs1 := hSurv.2.2.2.2.2.2.2.2 1
  have hM7 : (2 * k0 + 1) % 7 = 0 ∨ (2 * k0 + 1) % 7 = 1 ∨ (2 * k0 + 1) % 7 = 2 ∨
             (2 * k0 + 1) % 7 = 3 ∨ (2 * k0 + 1) % 7 = 4 ∨ (2 * k0 + 1) % 7 = 5 ∨
             (2 * k0 + 1) % 7 = 6 := by omega
  rcases hM7 with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6
  · have h := hs0.2; rw [h10, hm0] at h; revert h; decide
  · have h := hs1.1; have hm1' : (2 * k0 + 1 + 1) % 7 = 2 := by omega
    rw [h01, hm1'] at h; revert h; decide
  · have h := hs0.1; rw [h00, hm2] at h; revert h; decide
  · have h := hs0.2; rw [h10, hm3] at h; revert h; decide
  · have h := hs0.2; rw [h10, hm4] at h; revert h; decide
  · have h := hs0.2; rw [h10, hm5] at h; revert h; decide
  · have h := hs0.2; rw [h10, hm6] at h; revert h; decide

/-- **Section 2 Proof-Mined Theorem 7 (`0 sorry`)**:
    Complete stage-0 exclusion of `M = 2 * k0 + 2` across all 6/7 residue classes `(2 * k0 + 2) % 7 ≠ 1`. -/
theorem branch_c_delta2_non_mod7_1_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod : (2 * k0 + 2) % 7 ≠ 1) :
    ¬ BranchCSurvives b (2 * k0 + 2) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 2) k0 hSurv
  have h00 : subDiag b (2 * k0 + 2) 0 0 = alternatingTriangleValue ((2 * k0 + 2) % 7) 0 := by
    unfold subDiag
    rw [Nat.add_zero, Nat.add_zero, hTri (2 * k0 + 2) 0 (by omega)]
    exact alternatingTriangleValue_mod_seven_four (2 * k0 + 2) 0
  have h10 : subDiag b (2 * k0 + 2) 1 0 = alternatingTriangleValue ((2 * k0 + 2) % 7) 1 := by
    unfold subDiag
    rw [Nat.add_zero, Nat.zero_add, hTri (2 * k0 + 2) 1 (by omega)]
    exact alternatingTriangleValue_mod_seven_four (2 * k0 + 2) 1
  have hs0 := hSurv.2.2.2.2.2.2.2.2 0
  have hM7 : (2 * k0 + 2) % 7 = 0 ∨ (2 * k0 + 2) % 7 = 2 ∨ (2 * k0 + 2) % 7 = 3 ∨
             (2 * k0 + 2) % 7 = 4 ∨ (2 * k0 + 2) % 7 = 5 ∨ (2 * k0 + 2) % 7 = 6 := by omega
  rcases hM7 with hm0 | hm2 | hm3 | hm4 | hm5 | hm6
  · have h := hs0.2; rw [h10, hm0] at h; revert h; decide
  · have h := hs0.1; rw [h00, hm2] at h; revert h; decide
  · have h := hs0.2; rw [h10, hm3] at h; revert h; decide
  · have h := hs0.2; rw [h10, hm4] at h; revert h; decide
  · have h := hs0.2; rw [h10, hm5] at h; revert h; decide
  · have h := hs0.2; rw [h10, hm6] at h; revert h; decide

/-- **Section 2 Proof-Mined Theorem 8 (`0 sorry`)**:
    Stage-0 exclusion of `M = 2 * k0 + 3` (`Δ_C = 3`) for `(2 * k0 + 3) % 7 ∈ {1, 2}` (`k0 % 7 ∈ {3, 6}`):
    - `(2 * k0 + 3) % 7 = 2` (`k0 % 7 = 3`) fails at `(M, 0)` inside the alternating triangle `d + r = 2 * k0 + 3`.
    - `(2 * k0 + 3) % 7 = 1` (`k0 % 7 = 6`) fails at `(M, 1)` on the fault line `d + r = 2 * k0 + 4` via `fault_line_exact_complement_all_d`. -/
theorem branch_c_delta3_stage0_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod : (2 * k0 + 3) % 7 = 1 ∨ (2 * k0 + 3) % 7 = 2) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have h00 : subDiag b (2 * k0 + 3) 0 0 = alternatingTriangleValue ((2 * k0 + 3) % 7) 0 := by
    unfold subDiag
    rw [Nat.add_zero, Nat.add_zero, hTri (2 * k0 + 3) 0 (by omega)]
    exact alternatingTriangleValue_mod_seven_four (2 * k0 + 3) 0
  have h10 : subDiag b (2 * k0 + 3) 1 0 = !(alternatingTriangleValue ((2 * k0 + 3) % 7) 1) := by
    unfold subDiag
    rw [Nat.add_zero, Nat.zero_add]
    rw [fault_line_exact_complement_all_d b k0 hEven hTri hz1 (2 * k0 + 3) (by omega) 1 (by omega)]
    rw [alternatingTriangleValue_mod_seven_four (2 * k0 + 3) 1]
  have hs0 := hSurv.2.2.2.2.2.2.2.2 0
  rcases hMod with hm1 | hm2
  · have h := hs0.2; rw [h10, hm1] at h; revert h; decide
  · have h := hs0.1; rw [h00, hm2] at h; revert h; decide

/-- **Section 2 Proof-Mined Theorem 9 (`0 sorry`)**:
    Stage-0 fault-line exclusion of `M = 2 * k0 + 4` across all 6/7 residue classes `(2 * k0 + 4) % 7 ≠ 2`!
    At `M = 2 * k0 + 4`, `(M, 0)` lies directly on the fault wavefront `d + r = 2 * k0 + 4`, where
    `subDiag b (2 * k0 + 4) 0 0 = !(alternatingTriangleValue ((2 * k0 + 4) % 7) 0) = false` whenever
    `(2 * k0 + 4) % 7 ∈ {0, 1, 3, 4, 5, 6}`. -/
theorem branch_c_delta4_non_mod7_2_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod : (2 * k0 + 4) % 7 ≠ 2) :
    ¬ BranchCSurvives b (2 * k0 + 4) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 4) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have h00 : subDiag b (2 * k0 + 4) 0 0 = !(alternatingTriangleValue ((2 * k0 + 4) % 7) 0) := by
    unfold subDiag
    rw [Nat.add_zero, Nat.add_zero]
    rw [fault_line_exact_complement_all_d b k0 hEven hTri hz1 (2 * k0 + 4) (by omega) 0 (by omega)]
    rw [alternatingTriangleValue_mod_seven_four (2 * k0 + 4) 0]
  have hs0 := (hSurv.2.2.2.2.2.2.2.2 0).1
  have hM7 : (2 * k0 + 4) % 7 = 0 ∨ (2 * k0 + 4) % 7 = 1 ∨ (2 * k0 + 4) % 7 = 3 ∨
             (2 * k0 + 4) % 7 = 4 ∨ (2 * k0 + 4) % 7 = 5 ∨ (2 * k0 + 4) % 7 = 6 := by omega
  rcases hM7 with hm0 | hm1 | hm3 | hm4 | hm5 | hm6
  · rw [h00, hm0] at hs0; revert hs0; decide
  · rw [h00, hm1] at hs0; revert hs0; decide
  · rw [h00, hm3] at hs0; revert hs0; decide
  · rw [h00, hm4] at hs0; revert hs0; decide
  · rw [h00, hm5] at hs0; revert hs0; decide
  · rw [h00, hm6] at hs0; revert hs0; decide

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1B. Track C: Zero-Free-Seed Uniqueness & `diag5Wave` Period-28 Anti-Periodicity (`0 sorryAx`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Section 2 Proof-Mined Theorem 10 (`0 sorry`) — Branch C Zero-Free-Seed Uniqueness**:
    For every `M ≤ 2 * k0 + 5` (covering all `Δ_C ∈ {1, 2, 3, 4, 5}` where `M = 2 * k0 + Δ_C`),
    the initial seed bound `m_0 = (M - 1) / 2` satisfies `m_0 ≤ k0 + 2`. Since `BranchCSurvives`
    completely fixes all carrier bits `b i` for `i < k0 + 2` (with **zero free seed bits**),
    any two surviving carriers `a, b` at `(M, k0)` are identical across all `i : Nat`! -/
theorem branch_c_unique_tail_of_le_five
    (a b : Nat → Bool) (M k0 : Nat)
    (hLe : M ≤ 2 * k0 + 5)
    (hSurvA : BranchCSurvives a M k0)
    (hSurvB : BranchCSurvives b M k0) :
    ∀ i : Nat, a i = b i := by
  have h1M : 1 ≤ M := by
    have := hSurvA.1
    have := hSurvA.2.2.1
    omega
  apply subDiagSurvives_unique_tail_of_seed_eq a b M h1M
    hSurvA.2.2.2.2.2.2.2.2 hSurvB.2.2.2.2.2.2.2.2
  intro i hi
  have hiBound : i < k0 + 2 := by omega
  by_cases hik0 : i < k0
  · rw [hSurvA.2.2.2.1 i hik0, hSurvB.2.2.2.1 i hik0]
  · by_cases hiEq0 : i = k0
    · rw [hiEq0, hSurvA.2.2.2.2.1, hSurvB.2.2.2.2.1]
    · have hiEq1 : i = k0 + 1 := by omega
      rw [hiEq1, hSurvA.2.2.2.2.2.1, hSurvB.2.2.2.2.2.1]

/-- Universal step-source term along the `d + r = 2 * k0 + 5` diagonal:
    combines the fault-line value `!(alternatingTriangleValue (d + 1) r)` on `d + 1 + r = 2 * k0 + 4`
    with the alternating-triangle value `alternatingTriangleValue d r` on `d + r = 2 * k0 + 3`. -/
def diag5StepTerm (d r : Nat) : Bool :=
  (!(alternatingTriangleValue (d + 1) r)) || alternatingTriangleValue d r

/-- Universal closed-form recurrence for `reconLeft b d r` along the tail-free diagonal
    `d + r = 2 * k0 + 5` (`1 ≤ d`). -/
def diag5Wave : Nat → Nat → Bool
  | 0, r => decide (r % 2 = 0)
  | 1, _ => true
  | d + 2, r => xor (diag5Wave (d + 1) (r + 1)) (diag5StepTerm d r)

/-- **Section 2 Proof-Mined Theorem 11 (`0 sorry`) — Exact Closed-Form Wave Along `d + r = 2 * k0 + 5`**:
    For any carrier `b` satisfying the Branch C prefix hypotheses up to `k0 + 1`, every cell `(d, r)`
    with `1 ≤ d` and `d + r = 2 * k0 + 5` satisfies `reconLeft b d r = diag5Wave d r`. -/
theorem diag5Wave_eq_reconLeft
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * k0 + 5 →
      reconLeft b d r = diag5Wave d r
  | 1, _, r, hSum => by
      have hr : r = 2 * k0 + 4 := by omega
      subst hr
      dsimp [reconLeft, recoverLeftBit, diag5Wave]
      have hEvenR : (2 * k0 + 4) % 2 = 0 := by omega
      have hOddNext : ¬ (2 * k0 + 4 + 1) % 2 = 0 := by omega
      simp [hEvenR, hOddNext]
  | d + 2, _, r, hSum => by
      rw [reconLeft_succ_succ b d r]
      have hq := fault_line_exact_complement_all_d b k0 hEven hTri hz1 (d + 1) (by omega) r (by omega)
      have hright := hTri d r (by omega)
      have hnq := diag5Wave_eq_reconLeft b k0 hEven hTri hz1 (d + 1) (by omega) (r + 1) (by omega)
      rw [hq, hright, hnq]
      rfl

theorem diag5StepTerm_row_add_four (d r : Nat) :
    diag5StepTerm d (r + 4) = diag5StepTerm d r := by
  unfold diag5StepTerm
  rw [alternatingTriangleValue_row_add_four (d + 1) r,
      alternatingTriangleValue_row_add_four d r]

theorem diag5StepTerm_add_28 (d r : Nat) :
    diag5StepTerm (d + 28) r = diag5StepTerm d r := by
  unfold diag5StepTerm
  rw [alternatingTriangleValue_mod_seven_four (d + 28 + 1) r,
      alternatingTriangleValue_mod_seven_four (d + 1) r,
      alternatingTriangleValue_mod_seven_four (d + 28) r,
      alternatingTriangleValue_mod_seven_four d r]
  have h1 : (d + 28 + 1) % 7 = (d + 1) % 7 := by omega
  have h0 : (d + 28) % 7 = d % 7 := by omega
  rw [h1, h0]

/-- **Section 2 Proof-Mined Lemma 12 (`0 sorry`) — Row Period 4 of `diag5Wave`**: -/
theorem diag5Wave_row_add_four :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), diag5Wave d (r + 4) = diag5Wave d r
  | 1, _, _ => rfl
  | d + 2, _, r => by
      dsimp [diag5Wave]
      have hIH := diag5Wave_row_add_four (d + 1) (by omega) (r + 1)
      have hR : r + 4 + 1 = (r + 1) + 4 := by omega
      rw [hR, hIH, diag5StepTerm_row_add_four d r]

theorem diag5Wave_row_mod_four (d r : Nat) (hd : 1 ≤ d) :
    diag5Wave d r = diag5Wave d (r % 4) := by
  have hStep : ∀ (q r0 : Nat), diag5Wave d (r0 + 4 * q) = diag5Wave d r0 := by
    intro q
    induction q with
    | zero => intro r0; rfl
    | succ q ih =>
        intro r0
        have hAdd : r0 + 4 * (q + 1) = (r0 + 4 * q) + 4 := by omega
        rw [hAdd, diag5Wave_row_add_four d hd (r0 + 4 * q), ih r0]
  have hDecomp : r = r % 4 + 4 * (r / 4) := (Nat.mod_add_div r 4).symm
  conv => lhs; rw [hDecomp]
  exact hStep (r / 4) (r % 4)

theorem diag5Wave_succ_succ (d r : Nat) :
    diag5Wave (d + 2) r = xor (diag5Wave (d + 1) (r + 1)) (diag5StepTerm d r) := rfl

/-- **Section 2 Proof-Mined Theorem 13 (`0 sorry`) — Depth-28 Anti-Periodicity of `diag5Wave`**:
    Shifting depth `d` by `28` (`lcm(7, 4)`) along `diag5Wave` unconditionally negates the wave value
    for all `1 ≤ d` and all `r`: `diag5Wave (d + 28) r = !(diag5Wave d r)`! -/
theorem diag5Wave_depth_add_28 :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), diag5Wave (d + 28) r = !(diag5Wave d r)
  | 1, _, r => by
      rw [diag5Wave_row_mod_four 29 r (by omega), diag5Wave_row_mod_four 1 r (by omega)]
      have hRem : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
      rcases hRem with h0 | h1 | h2 | h3
      · rw [h0]; decide
      · rw [h1]; decide
      · rw [h2]; decide
      · rw [h3]; decide
  | d + 2, _, r => by
      have hL : (d + 2) + 28 = (d + 28) + 2 := by omega
      rw [hL, diag5Wave_succ_succ (d + 28) r, diag5Wave_succ_succ d r]
      have hIH := diag5Wave_depth_add_28 (d + 1) (by omega) (r + 1)
      have hMid : d + 28 + 1 = (d + 1) + 28 := by omega
      rw [hMid, hIH, diag5StepTerm_add_28 d r]
      cases diag5Wave (d + 1) (r + 1) <;> cases diag5StepTerm d r <;> rfl

/-- **Section 2 Proof-Mined Corollary 14 (`0 sorry`) — Depth-56 Periodicity of `diag5Wave`**: -/
theorem diag5Wave_depth_add_56 (d r : Nat) (hd : 1 ≤ d) :
    diag5Wave (d + 56) r = diag5Wave d r := by
  have hL : d + 56 = (d + 28) + 28 := by omega
  rw [hL, diag5Wave_depth_add_28 (d + 28) (by omega) r, diag5Wave_depth_add_28 d hd r, Bool.not_not]

theorem diag5Wave_add_56_mul (d0 r : Nat) (hd0 : 1 ≤ d0) :
    ∀ (q : Nat), diag5Wave (d0 + 56 * q) r = diag5Wave d0 r
  | 0 => rfl
  | q + 1 => by
      have hAdd : d0 + 56 * (q + 1) = (d0 + 56 * q) + 56 := by omega
      rw [hAdd, diag5Wave_depth_add_56 (d0 + 56 * q) r (by omega), diag5Wave_add_56_mul d0 r hd0 q]

/-- **Section 2 Proof-Mined Theorem 15 (`0 sorry`) — Exceptional Sub-Family `k0 % 28 = 6` Exclusion at `M = 2 * k0 + 4`**:
    In the unique mod-7 class `k0 % 7 = 6` (`(2 * k0 + 4) % 7 = 2`) where stage `s = 0, j = 0` is `true`,
    every even `k0` with `k0 % 28 = 6` has `subDiag b (2 * k0 + 4) 1 0 = diag5Wave 16 1 = false` at
    stage `s = 0, j = 1`! -/
theorem branch_c_delta4_mod28_6_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod28 : k0 % 28 = 6) :
    ¬ BranchCSurvives b (2 * k0 + 4) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 4) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have h10 : subDiag b (2 * k0 + 4) 1 0 = diag5Wave 16 1 := by
    unfold subDiag
    rw [Nat.add_zero, Nat.zero_add]
    rw [diag5Wave_eq_reconLeft b k0 hEven hTri hz1 (2 * k0 + 4) (by omega) 1 (by omega)]
    have hDecomp : 2 * k0 + 4 = 16 + 56 * (k0 / 28) := by omega
    rw [hDecomp]
    exact diag5Wave_add_56_mul 16 1 (by omega) (k0 / 28)
  have hs0_1 := (hSurv.2.2.2.2.2.2.2.2 0).2
  rw [h10] at hs0_1
  revert hs0_1; decide

/-- **Section 2 Proof-Mined Corollary 16 (`0 sorry`) — 13/14 Exclusion of Even `k0` at `M = 2 * k0 + 4`**:
    Combines `branch_c_delta4_non_mod7_2_exclusion` and `branch_c_delta4_mod28_6_exclusion`:
    at `M = 2 * k0 + 4`, EVERY `k0` with `k0 % 28 ≠ 20` is unconditionally excluded at stage `s = 0`! -/
theorem branch_c_delta4_non_mod28_20_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod28 : k0 % 28 ≠ 20) :
    ¬ BranchCSurvives b (2 * k0 + 4) k0 := by
  intro hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  by_cases h7 : (2 * k0 + 4) % 7 = 2
  · have h6 : k0 % 28 = 6 := by omega
    exact branch_c_delta4_mod28_6_exclusion b k0 h6 hSurv
  · exact branch_c_delta4_non_mod7_2_exclusion b k0 h7 hSurv

/-- **Section 2 Proof-Mined Theorem 17 (`0 sorry`) — Exceptional Sub-Family `k0 % 28 = 24` Exclusion at `M = 2 * k0 + 2`**:
    In the unique mod-7 class `k0 % 7 = 3` (`(2 * k0 + 2) % 7 = 1`) where stage `s = 0` is `true`,
    every `k0` with `k0 % 28 = 24` has `subDiag b (2 * k0 + 2) 1 1 = diag5Wave 51 2 = false` at
    stage `s = 1, j = 1` (`d = 2 * k0 + 3, r = 2`, `d + r = 2 * k0 + 5`)! -/
theorem branch_c_delta2_mod28_24_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod28 : k0 % 28 = 24) :
    ¬ BranchCSurvives b (2 * k0 + 2) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 2) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have h11 : subDiag b (2 * k0 + 2) 1 1 = !(diag5Wave 23 2) := by
    unfold subDiag
    rw [diag5Wave_eq_reconLeft b k0 hEven hTri hz1 (2 * k0 + 2 + 1) (by omega) (1 + 1) (by omega)]
    have hDecomp : 2 * k0 + 2 + 1 = (23 + 28) + 56 * (k0 / 28) := by omega
    have hR : 1 + 1 = 2 := rfl
    rw [hDecomp, hR, diag5Wave_add_56_mul (23 + 28) 2 (by omega) (k0 / 28)]
    exact diag5Wave_depth_add_28 23 (by omega) 2
  have hs1_1 := (hSurv.2.2.2.2.2.2.2.2 1).2
  rw [h11] at hs1_1
  revert hs1_1; decide

/-- **Section 2 Proof-Mined Corollary 18 (`0 sorry`) — 13/14 Exclusion of Even `k0` at `M = 2 * k0 + 2`**:
    Combines `branch_c_delta2_non_mod7_1_exclusion` and `branch_c_delta2_mod28_24_exclusion`:
    at `M = 2 * k0 + 2`, EVERY `k0` with `k0 % 28 ≠ 10` is unconditionally excluded within stage `s ≤ 1`! -/
theorem branch_c_delta2_non_mod28_10_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod28 : k0 % 28 ≠ 10) :
    ¬ BranchCSurvives b (2 * k0 + 2) k0 := by
  intro hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  by_cases h7 : (2 * k0 + 2) % 7 = 1
  · have h24 : k0 % 28 = 24 := by omega
    exact branch_c_delta2_mod28_24_exclusion b k0 h24 hSurv
  · exact branch_c_delta2_non_mod7_1_exclusion b k0 h7 hSurv

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1C. 5-Bit Post-Fault Transducer (`postFaultVec`), Period-224 Reduction,
--      Complete `Δ_C = 2` (`M = 2 * k0 + 2`) Closure & `Δ_C = 4` Mod-112 Hierarchy
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

@[inline] def strictBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with
  | true => k true
  | false => k false

theorem strictBool_eq {α : Type} (b : Bool) (k : Bool → α) :
    strictBool b k = k b := by
  cases b <;> rfl

/-- 5-bit post-fault wavefront state tracking `reconLeft b (t + m) r` for `m ∈ {1, 2, 3, 4, 5}`
    at a common row `r = 2 * k0 + 4 - t` (so `d + r = 2 * k0 + 4 + m`). -/
structure PostFaultState where
  v1 : Bool
  v2 : Bool
  v3 : Bool
  v4 : Bool
  v5 : Bool
  deriving DecidableEq, Repr

/-- Universal initial state of `PostFaultState` at `t = 0` (`r = 2 * k0 + 4`),
    parameterized by the first two tail bits `b2 = b (k0 + 2)` and `b3 = b (k0 + 3)`. -/
def postFaultInit (b2 b3 : Bool) : PostFaultState :=
  ⟨true, b2, !b2, b3, !b2⟩

/-- Fast `O(1)` lookup table for `alternatingTriangleValue (d % 7) (r % 4)`, avoiding recursive `reconLeft` unfolding inside `decide`. -/
def fastAltTri : Nat → Nat → Bool
  | 0, 0 => true  | 0, 1 => false | 0, 2 => true  | 0, _ => false
  | 1, 0 => true  | 1, 1 => true  | 1, 2 => true  | 1, _ => false
  | 2, 0 => false | 2, 1 => false | 2, 2 => true  | 2, _ => true
  | 3, 0 => true  | 3, 1 => false | 3, 2 => false | 3, _ => true
  | 4, 0 => true  | 4, 1 => false | 4, 2 => false | 4, _ => false
  | 5, 0 => true  | 5, 1 => false | 5, 2 => false | 5, _ => false
  | _, 0 => true  | _, 1 => false | _, 2 => false | _, _ => true

private theorem fastAltTri_check :
    ∀ d < 7, ∀ r < 4, fastAltTri d r = alternatingTriangleValue d r := by
  decide

theorem fastAltTri_eq (d r : Nat) (hd : d < 7) (hr : r < 4) :
    fastAltTri d r = alternatingTriangleValue d r :=
  fastAltTri_check d hd r hr

/-- One-step causal transition of the 5-bit post-fault state from `(t, r + 1)` to `(t + 1, r)`,
    driven solely by `f0 = alternatingTriangleValue (t % 7) (r % 4)` and
    `f1 = !(alternatingTriangleValue ((t + 1) % 7) (r % 4))`. -/
def postFaultStep (t r : Nat) (s : PostFaultState) : PostFaultState :=
  match s with
  | ⟨v1, v2, v3, v4, v5⟩ =>
    let f0 := fastAltTri (t % 7) (r % 4)
    let f1 := !(fastAltTri ((t + 1) % 7) (r % 4))
    strictBool (recoverLeftBit f1 f0 v1) fun n1 =>
    strictBool (recoverLeftBit n1 f1 v2) fun n2 =>
    strictBool (recoverLeftBit n2 n1 v3) fun n3 =>
    strictBool (recoverLeftBit n3 n2 v4) fun n4 =>
    strictBool (recoverLeftBit n4 n3 v5) fun n5 =>
    ⟨n1, n2, n3, n4, n5⟩

theorem postFaultStep_eq (t r : Nat) (s : PostFaultState) :
    postFaultStep t r s =
      let f0 := alternatingTriangleValue (t % 7) (r % 4)
      let f1 := !(alternatingTriangleValue ((t + 1) % 7) (r % 4))
      let n1 := recoverLeftBit f1 f0 s.v1
      let n2 := recoverLeftBit n1 f1 s.v2
      let n3 := recoverLeftBit n2 n1 s.v3
      let n4 := recoverLeftBit n3 n2 s.v4
      let n5 := recoverLeftBit n4 n3 s.v5
      ⟨n1, n2, n3, n4, n5⟩ := by
  rcases s with ⟨v1, v2, v3, v4, v5⟩
  unfold postFaultStep
  dsimp only
  repeat rw [strictBool_eq]
  rw [fastAltTri_eq (t % 7) (r % 4) (by omega) (by omega),
      fastAltTri_eq ((t + 1) % 7) (r % 4) (by omega) (by omega)]

/-- Universal 5-bit post-fault transducer at elapsed time `t` and row `r` (`t + r = 2 * k0 + 4`). -/
def postFaultVec (b2 b3 : Bool) : Nat → Nat → PostFaultState
  | 0, _ => postFaultInit b2 b3
  | t + 1, r => postFaultStep t r (postFaultVec b2 b3 t (r + 1))

theorem postFaultVec_succ (b2 b3 : Bool) (t r : Nat) :
    postFaultVec b2 b3 (t + 1) r = postFaultStep t r (postFaultVec b2 b3 t (r + 1)) := rfl

/-- Even-row shift invariance of `reconLeft`: shifting row `r` by `2 * k` shifts carrier indices by `k`. -/
theorem reconLeft_shift_even (b : Nat → Bool) (k : Nat) :
    ∀ (d r : Nat), reconLeft b d (2 * k + r) = reconLeft (fun i => b (k + i)) d r
  | 0, r => by
      dsimp [reconLeft]
      have hPar : (2 * k + r) % 2 = r % 2 := by omega
      rw [hPar]
  | 1, r => by
      dsimp [reconLeft]
      have hPar0 : (2 * k + r) % 2 = r % 2 := by omega
      have hPar1 : (2 * k + r + 1) % 2 = (r + 1) % 2 := by omega
      have hDiv : (2 * k + r) / 2 = k + r / 2 := by omega
      rw [hPar0, hPar1, hDiv]
  | d + 2, r => by
      rw [reconLeft_succ_succ b d (2 * k + r),
          reconLeft_succ_succ (fun i => b (k + i)) d r]
      have hAdd : 2 * k + r + 1 = 2 * k + (r + 1) := by omega
      rw [hAdd,
          reconLeft_shift_even b k (d + 1) r,
          reconLeft_shift_even b k d r,
          reconLeft_shift_even b k (d + 1) (r + 1)]

theorem reconLeft_at_row_2k0_add_4 (b : Nat → Bool) (k0 m : Nat) (hm : m ≤ 5) :
    reconLeft b m (2 * k0 + 4) =
      reconLeft (fun i => if i = 0 then b (k0 + 2) else b (k0 + 3)) m 0 := by
  have hRow : 2 * k0 + 4 = 2 * (k0 + 2) + 0 := by omega
  rw [hRow, reconLeft_shift_even b (k0 + 2) m 0]
  apply reconLeft_cone_locality
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp
  · have hi1 : i = 1 := by omega
    subst hi1; simp

/-- **Section 2 Proof-Mined Theorem 19 (`0 sorry`) — Exact 5-Diagonal Post-Fault Transducer Equivalence**:
    For any carrier `b` satisfying the Branch C prefix hypotheses up to `k0 + 1`, at every elapsed step `t`
    and row `r` with `t + r = 2 * k0 + 4`, the 5 post-fault diagonals `d = t + 1 .. t + 5`
    (`d + r = 2 * k0 + 5 .. 2 * k0 + 9`) equal `postFaultVec (b (k0 + 2)) (b (k0 + 3)) t r`. -/
theorem postFaultVec_eq_reconLeft
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false) :
    ∀ (t r : Nat), t + r = 2 * k0 + 4 →
      postFaultVec (b (k0 + 2)) (b (k0 + 3)) t r =
        ⟨reconLeft b (t + 1) r,
         reconLeft b (t + 2) r,
         reconLeft b (t + 3) r,
         reconLeft b (t + 4) r,
         reconLeft b (t + 5) r⟩
  | 0, r, hSum => by
      have hr : r = 2 * k0 + 4 := by omega
      subst hr
      simp only [Nat.zero_add]
      rw [reconLeft_at_row_2k0_add_4 b k0 1 (by omega),
          reconLeft_at_row_2k0_add_4 b k0 2 (by omega),
          reconLeft_at_row_2k0_add_4 b k0 3 (by omega),
          reconLeft_at_row_2k0_add_4 b k0 4 (by omega),
          reconLeft_at_row_2k0_add_4 b k0 5 (by omega)]
      unfold postFaultVec postFaultInit
      cases (b (k0 + 2)) <;> cases (b (k0 + 3)) <;> decide
  | t + 1, r, hSum => by
      have hIH := postFaultVec_eq_reconLeft b k0 hEven hTri hz1 t (r + 1) (by omega)
      dsimp only [postFaultVec]
      rw [hIH, postFaultStep_eq]
      dsimp only
      have hf0 : alternatingTriangleValue (t % 7) (r % 4) = reconLeft b t r := by
        rw [← alternatingTriangleValue_mod_seven_four t r]
        exact (hTri t r (by omega)).symm
      have hf1 : (!alternatingTriangleValue ((t + 1) % 7) (r % 4)) = reconLeft b (t + 1) r := by
        rw [← alternatingTriangleValue_mod_seven_four (t + 1) r]
        exact (fault_line_exact_complement_all_d b k0 hEven hTri hz1 (t + 1) (by omega) r (by omega)).symm
      rw [hf0, hf1]
      rw [← reconLeft_succ_succ b t r]
      rw [← reconLeft_succ_succ b (t + 1) r]
      rw [← reconLeft_succ_succ b (t + 2) r]
      rw [← reconLeft_succ_succ b (t + 3) r]
      rw [← reconLeft_succ_succ b (t + 4) r]

theorem postFaultStep_row_add_four (t r : Nat) (s : PostFaultState) :
    postFaultStep t (r + 4) s = postFaultStep t r s := by
  rw [postFaultStep_eq, postFaultStep_eq]
  have hR : (r + 4) % 4 = r % 4 := by omega
  rw [hR]

theorem postFaultStep_add_28 (t r : Nat) (s : PostFaultState) :
    postFaultStep (t + 28) r s = postFaultStep t r s := by
  rw [postFaultStep_eq, postFaultStep_eq]
  have h0 : (t + 28) % 7 = t % 7 := by omega
  have h1 : (t + 28 + 1) % 7 = (t + 1) % 7 := by omega
  rw [h0, h1]

theorem postFaultVec_row_add_four (b2 b3 : Bool) :
    ∀ (t r : Nat), postFaultVec b2 b3 t (r + 4) = postFaultVec b2 b3 t r
  | 0, _ => rfl
  | t + 1, r => by
      dsimp only [postFaultVec]
      have hR : r + 4 + 1 = (r + 1) + 4 := by omega
      rw [hR, postFaultVec_row_add_four b2 b3 t (r + 1), postFaultStep_row_add_four t r]

theorem postFaultVec_row_mod_four (b2 b3 : Bool) (t r : Nat) :
    postFaultVec b2 b3 t r = postFaultVec b2 b3 t (r % 4) := by
  have hStep : ∀ (q r0 : Nat), postFaultVec b2 b3 t (r0 + 4 * q) = postFaultVec b2 b3 t r0 := by
    intro q
    induction q with
    | zero => intro r0; rfl
    | succ q ih =>
        intro r0
        have hAdd : r0 + 4 * (q + 1) = (r0 + 4 * q) + 4 := by omega
        rw [hAdd, postFaultVec_row_add_four b2 b3 t (r0 + 4 * q), ih r0]
  have hDecomp : r = r % 4 + 4 * (r / 4) := (Nat.mod_add_div r 4).symm
  conv => lhs; rw [hDecomp]
  exact hStep (r / 4) (r % 4)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Section 2 Proof-Mined Theorem 20 (`0 sorry`) — Exact Period-224 Theorem for the 5-Bit Post-Fault Transducer**:
    For every `b2, b3 : Bool`, every `t ≥ 0`, and every `r`, shifting elapsed steps `t` by `224 = 8 × 28`
    returns `postFaultVec` to the exact same 5-bit state! -/
theorem postFaultVec_add_224 (b2 b3 : Bool) :
    ∀ (t r : Nat), postFaultVec b2 b3 (t + 224) r = postFaultVec b2 b3 t r
  | 0, r => by
      rw [postFaultVec_row_mod_four b2 b3 224 r, postFaultVec_row_mod_four b2 b3 0 r]
      have hRem : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
      rcases hRem with h0 | h1 | h2 | h3
      · rw [h0]; cases b2 <;> cases b3 <;> decide
      · rw [h1]; cases b2 <;> cases b3 <;> decide
      · rw [h2]; cases b2 <;> cases b3 <;> decide
      · rw [h3]; cases b2 <;> cases b3 <;> decide
  | t + 1, r => by
      have hL : (t + 1) + 224 = (t + 224) + 1 := by omega
      rw [hL, postFaultVec_succ b2 b3 (t + 224) r, postFaultVec_succ b2 b3 t r]
      rw [postFaultVec_add_224 b2 b3 t (r + 1)]
      have h224 : t + 224 = (((((((t + 28) + 28) + 28) + 28) + 28) + 28) + 28) + 28 := by omega
      rw [h224]
      repeat rw [postFaultStep_add_28]

theorem postFaultVec_add_224_mul (b2 b3 : Bool) (t0 r : Nat) :
    ∀ (q : Nat), postFaultVec b2 b3 (t0 + 224 * q) r = postFaultVec b2 b3 t0 r
  | 0 => rfl
  | q + 1 => by
      have hAdd : t0 + 224 * (q + 1) = (t0 + 224 * q) + 224 := by omega
      rw [hAdd, postFaultVec_add_224 b2 b3 (t0 + 224 * q) r, postFaultVec_add_224_mul b2 b3 t0 r q]

theorem postFaultVec_mod_224_four (b2 b3 : Bool) (t r : Nat) :
    postFaultVec b2 b3 t r = postFaultVec b2 b3 (t % 224) (r % 4) := by
  rw [postFaultVec_row_mod_four b2 b3 t r]
  have hDecomp : t = t % 224 + 224 * (t / 224) := (Nat.mod_add_div t 224).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec_add_224_mul b2 b3 (t % 224) (r % 4) (t / 224)

theorem reconLeft_eq_postFaultVec_v2
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 2) r = (postFaultVec (b (k0 + 2)) (b (k0 + 3)) (t % 224) (r % 4)).v2 := by
  have hVec := postFaultVec_eq_reconLeft b k0 hEven hTri hz1 t r hSum
  have hProj := congrArg PostFaultState.v2 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec_mod_224_four]

theorem reconLeft_eq_postFaultVec_v3
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 3) r = (postFaultVec (b (k0 + 2)) (b (k0 + 3)) (t % 224) (r % 4)).v3 := by
  have hVec := postFaultVec_eq_reconLeft b k0 hEven hTri hz1 t r hSum
  have hProj := congrArg PostFaultState.v3 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec_mod_224_four]

theorem reconLeft_eq_postFaultVec_v4
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 4) r = (postFaultVec (b (k0 + 2)) (b (k0 + 3)) (t % 224) (r % 4)).v4 := by
  have hVec := postFaultVec_eq_reconLeft b k0 hEven hTri hz1 t r hSum
  have hProj := congrArg PostFaultState.v4 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec_mod_224_four]

theorem reconLeft_eq_postFaultVec_v5
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 5) r = (postFaultVec (b (k0 + 2)) (b (k0 + 3)) (t % 224) (r % 4)).v5 := by
  have hVec := postFaultVec_eq_reconLeft b k0 hEven hTri hz1 t r hSum
  have hProj := congrArg PostFaultState.v5 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec_mod_224_four]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Section 2 Proof-Mined Theorem 21 (`0 sorry`) — Complete Exclusion of the `k0 % 28 = 10` Residual Family at `M = 2 * k0 + 2`**:
    Across all 4 mod-112 subclasses `k0 % 112 ∈ {10, 38, 66, 94}` of `k0 % 28 = 10`,
    every Golden-Mean admissible pair `(b (k0 + 2), b (k0 + 3)) ∈ {(false, false), (false, true), (true, false)}`
    is unconditionally refuted within stages `s ∈ {2, 3}`! -/
theorem branch_c_delta2_mod28_10_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod28 : k0 % 28 = 10) :
    ¬ BranchCSurvives b (2 * k0 + 2) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 2) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM2 : (b (k0 + 2) && b (k0 + 3)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 2)
  have hs2_0 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * k0 + 2) % 224) 2).v2 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 2).1
    unfold subDiag at h
    rw [Nat.add_zero] at h
    rw [reconLeft_eq_postFaultVec_v2 b k0 hEven hTri hz1 (2 * k0 + 2) 2 (by omega)] at h
    exact h
  have hs2_1 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * k0 + 1) % 224) 3).v3 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 2).2
    unfold subDiag at h
    have hD : 2 * k0 + 2 + 2 = (2 * k0 + 1) + 3 := by omega
    have hR : 2 + 1 = 3 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v3 b k0 hEven hTri hz1 (2 * k0 + 1) 3 (by omega)] at h
    exact h
  have hs3_0 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * k0 + 1) % 224) 3).v4 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 3).1
    unfold subDiag at h
    have hD : 2 * k0 + 2 + 3 = (2 * k0 + 1) + 4 := by omega
    have hR : 3 + 0 = 3 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v4 b k0 hEven hTri hz1 (2 * k0 + 1) 3 (by omega)] at h
    exact h
  have hs3_1 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * k0) % 224) 0).v5 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 3).2
    unfold subDiag at h
    have hD : 2 * k0 + 2 + 3 = (2 * k0) + 5 := by omega
    have hR : 3 + 1 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v5 b k0 hEven hTri hz1 (2 * k0) 4 (by omega)] at h
    exact h
  have hMod112 : k0 % 112 = 10 ∨ k0 % 112 = 38 ∨ k0 % 112 = 66 ∨ k0 % 112 = 94 := by omega
  rcases hMod112 with h10 | h38 | h66 | h94
  · have ht2 : (2 * k0 + 2) % 224 = 22 := by omega
    have ht1 : (2 * k0 + 1) % 224 = 21 := by omega
    have ht0 : (2 * k0) % 224 = 20 := by omega
    rw [ht2] at hs2_0; rw [ht1] at hs2_1 hs3_0; rw [ht0] at hs3_1
    revert hs2_0 hs2_1 hs3_0 hs3_1 hGM2
    generalize b (k0 + 2) = b2; generalize b (k0 + 3) = b3
    cases b2 <;> cases b3 <;> decide
  · have ht2 : (2 * k0 + 2) % 224 = 78 := by omega
    have ht1 : (2 * k0 + 1) % 224 = 77 := by omega
    have ht0 : (2 * k0) % 224 = 76 := by omega
    rw [ht2] at hs2_0; rw [ht1] at hs2_1 hs3_0; rw [ht0] at hs3_1
    revert hs2_0 hs2_1 hs3_0 hs3_1 hGM2
    generalize b (k0 + 2) = b2; generalize b (k0 + 3) = b3
    cases b2 <;> cases b3 <;> decide
  · have ht2 : (2 * k0 + 2) % 224 = 134 := by omega
    have ht1 : (2 * k0 + 1) % 224 = 133 := by omega
    have ht0 : (2 * k0) % 224 = 132 := by omega
    rw [ht2] at hs2_0; rw [ht1] at hs2_1 hs3_0; rw [ht0] at hs3_1
    revert hs2_0 hs2_1 hs3_0 hs3_1 hGM2
    generalize b (k0 + 2) = b2; generalize b (k0 + 3) = b3
    cases b2 <;> cases b3 <;> decide
  · have ht2 : (2 * k0 + 2) % 224 = 190 := by omega
    have ht1 : (2 * k0 + 1) % 224 = 189 := by omega
    have ht0 : (2 * k0) % 224 = 188 := by omega
    rw [ht2] at hs2_0; rw [ht1] at hs2_1 hs3_0; rw [ht0] at hs3_1
    revert hs2_0 hs2_1 hs3_0 hs3_1 hGM2
    generalize b (k0 + 2) = b2; generalize b (k0 + 3) = b3
    cases b2 <;> cases b3 <;> decide

/-- **Section 2 Proof-Mined Theorem 22 (`0 sorry`) — Complete Unconditional Exclusion of `Δ_C = 2` (`M = 2 * k0 + 2`)**:
    Combines `branch_c_delta2_non_mod28_10_exclusion` (`k0 % 28 ≠ 10`) and
    `branch_c_delta2_mod28_10_exclusion` (`k0 % 28 = 10`) to exclude **100% of all `k0 : Nat`**
    at offset `M = 2 * k0 + 2`! -/
theorem branch_c_delta2_complete_exclusion
    (b : Nat → Bool) (k0 : Nat) :
    ¬ BranchCSurvives b (2 * k0 + 2) k0 := by
  by_cases h10 : k0 % 28 = 10
  · exact branch_c_delta2_mod28_10_exclusion b k0 h10
  · exact branch_c_delta2_non_mod28_10_exclusion b k0 h10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Section 2 Proof-Mined Theorem 23 (`0 sorry`) — Sub-Family `k0 % 56 = 48` Exclusion at `M = 2 * k0 + 4`**:
    Within the residual class `k0 % 28 = 20` at `M = 2 * k0 + 4`, every `k0` with `k0 % 56 = 48`
    (`k0 % 112 ∈ {48, 104}`) is unconditionally excluded at stage `s = 1`! -/
theorem branch_c_delta4_mod56_48_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod56 : k0 % 56 = 48) :
    ¬ BranchCSurvives b (2 * k0 + 4) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 4) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hs1_0 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * k0 + 3) % 224) 1).v2 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 1).1
    unfold subDiag at h
    have hD : 2 * k0 + 4 + 1 = (2 * k0 + 3) + 2 := by omega
    have hR : 1 + 0 = 1 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v2 b k0 hEven hTri hz1 (2 * k0 + 3) 1 (by omega)] at h
    exact h
  have hs1_1 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * k0 + 2) % 224) 2).v3 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 1).2
    unfold subDiag at h
    have hD : 2 * k0 + 4 + 1 = (2 * k0 + 2) + 3 := by omega
    have hR : 1 + 1 = 2 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v3 b k0 hEven hTri hz1 (2 * k0 + 2) 2 (by omega)] at h
    exact h
  have hMod112 : k0 % 112 = 48 ∨ k0 % 112 = 104 := by omega
  rcases hMod112 with h48 | h104
  · have ht3 : (2 * k0 + 3) % 224 = 99 := by omega
    have ht2 : (2 * k0 + 2) % 224 = 98 := by omega
    rw [ht3] at hs1_0; rw [ht2] at hs1_1
    revert hs1_0 hs1_1
    generalize b (k0 + 2) = b2; generalize b (k0 + 3) = b3
    cases b2 <;> cases b3 <;> decide
  · have ht3 : (2 * k0 + 3) % 224 = 211 := by omega
    have ht2 : (2 * k0 + 2) % 224 = 210 := by omega
    rw [ht3] at hs1_0; rw [ht2] at hs1_1
    revert hs1_0 hs1_1
    generalize b (k0 + 2) = b2; generalize b (k0 + 3) = b3
    cases b2 <;> cases b3 <;> decide

/-- **Section 2 Proof-Mined Corollary 24 (`0 sorry`) — 27/28 Exclusion of Even `k0` at `M = 2 * k0 + 4`**:
    Every `k0` with `k0 % 56 ≠ 20` is unconditionally excluded within stage `s ≤ 1` at `M = 2 * k0 + 4`! -/
theorem branch_c_delta4_non_mod56_20_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod56 : k0 % 56 ≠ 20) :
    ¬ BranchCSurvives b (2 * k0 + 4) k0 := by
  intro hSurv
  by_cases h28 : k0 % 28 = 20
  · have h48 : k0 % 56 = 48 := by omega
    exact branch_c_delta4_mod56_48_exclusion b k0 h48 hSurv
  · exact branch_c_delta4_non_mod28_20_exclusion b k0 h28 hSurv

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Section 2 Proof-Mined Theorem 25 (`0 sorry`) — Sub-Family `k0 % 112 = 76` Exclusion at `M = 2 * k0 + 4`**:
    Within `k0 % 56 = 20`, every `k0` with `k0 % 112 = 76` is unconditionally excluded within stage `s ≤ 2`! -/
theorem branch_c_delta4_mod112_76_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod112 : k0 % 112 = 76) :
    ¬ BranchCSurvives b (2 * k0 + 4) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 4) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM2 : (b (k0 + 2) && b (k0 + 3)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 2)
  have hs1_0 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * k0 + 3) % 224) 1).v2 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 1).1
    unfold subDiag at h
    have hD : 2 * k0 + 4 + 1 = (2 * k0 + 3) + 2 := by omega
    have hR : 1 + 0 = 1 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v2 b k0 hEven hTri hz1 (2 * k0 + 3) 1 (by omega)] at h
    exact h
  have hs1_1 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * k0 + 2) % 224) 2).v3 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 1).2
    unfold subDiag at h
    have hD : 2 * k0 + 4 + 1 = (2 * k0 + 2) + 3 := by omega
    have hR : 1 + 1 = 2 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v3 b k0 hEven hTri hz1 (2 * k0 + 2) 2 (by omega)] at h
    exact h
  have hs2_0 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * k0 + 2) % 224) 2).v4 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 2).1
    unfold subDiag at h
    have hD : 2 * k0 + 4 + 2 = (2 * k0 + 2) + 4 := by omega
    have hR : 2 + 0 = 2 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v4 b k0 hEven hTri hz1 (2 * k0 + 2) 2 (by omega)] at h
    exact h
  have hs2_1 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * k0 + 1) % 224) 3).v5 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 2).2
    unfold subDiag at h
    have hD : 2 * k0 + 4 + 2 = (2 * k0 + 1) + 5 := by omega
    have hR : 2 + 1 = 3 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v5 b k0 hEven hTri hz1 (2 * k0 + 1) 3 (by omega)] at h
    exact h
  have ht3 : (2 * k0 + 3) % 224 = 155 := by omega
  have ht2 : (2 * k0 + 2) % 224 = 154 := by omega
  have ht1 : (2 * k0 + 1) % 224 = 153 := by omega
  rw [ht3] at hs1_0; rw [ht2] at hs1_1 hs2_0; rw [ht1] at hs2_1
  revert hs1_0 hs1_1 hs2_0 hs2_1 hGM2
  generalize b (k0 + 2) = b2; generalize b (k0 + 3) = b3
  cases b2 <;> cases b3 <;> decide

/-- **Section 2 Proof-Mined Corollary 26 (`0 sorry`) — 55/56 Exclusion of Even `k0` at `M = 2 * k0 + 4`**:
    Combines `branch_c_delta4_non_mod56_20_exclusion` and `branch_c_delta4_mod112_76_exclusion`:
    every `k0` with `k0 % 112 ≠ 20` (55 of 56 even residue classes mod 112) is unconditionally
    excluded within stage `s ≤ 2` at `M = 2 * k0 + 4`! -/
theorem branch_c_delta4_non_mod112_20_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod112 : k0 % 112 ≠ 20) :
    ¬ BranchCSurvives b (2 * k0 + 4) k0 := by
  intro hSurv
  by_cases h56 : k0 % 56 = 20
  · have h76 : k0 % 112 = 76 := by omega
    exact branch_c_delta4_mod112_76_exclusion b k0 h76 hSurv
  · exact branch_c_delta4_non_mod56_20_exclusion b k0 h56 hSurv

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Section 2 Proof-Mined Lemma 27 (`0 sorry`) — Stage-1 Bit Forcing for `k0 % 112 = 20` at `M = 2 * k0 + 4`**:
    Whenever `k0 % 112 = 20` and `BranchCSurvives b (2 * k0 + 4) k0`, stage `s = 1` uniquely forces
    `b (k0 + 2) = true` and `b (k0 + 3) = false`. -/
theorem branch_c_delta4_mod112_20_forces_b2_b3
    (b : Nat → Bool) (k0 : Nat)
    (hMod112 : k0 % 112 = 20)
    (hSurv : BranchCSurvives b (2 * k0 + 4) k0) :
    b (k0 + 2) = true ∧ b (k0 + 3) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 4) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM2 : (b (k0 + 2) && b (k0 + 3)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 2)
  have hs1_0 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * k0 + 3) % 224) 1).v2 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 1).1
    unfold subDiag at h
    have hD : 2 * k0 + 4 + 1 = (2 * k0 + 3) + 2 := by omega
    have hR : 1 + 0 = 1 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v2 b k0 hEven hTri hz1 (2 * k0 + 3) 1 (by omega)] at h
    exact h
  have hs1_1 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * k0 + 2) % 224) 2).v3 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 1).2
    unfold subDiag at h
    have hD : 2 * k0 + 4 + 1 = (2 * k0 + 2) + 3 := by omega
    have hR : 1 + 1 = 2 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v3 b k0 hEven hTri hz1 (2 * k0 + 2) 2 (by omega)] at h
    exact h
  have ht3 : (2 * k0 + 3) % 224 = 43 := by omega
  have ht2 : (2 * k0 + 2) % 224 = 42 := by omega
  rw [ht3] at hs1_0; rw [ht2] at hs1_1
  revert hs1_0 hs1_1 hGM2
  generalize b (k0 + 2) = b2; generalize b (k0 + 3) = b3
  cases b2 <;> cases b3 <;> decide

/-- 9-diagonal post-fault state tracking `d + r = 2 * k0 + 5 .. 2 * k0 + 13`
    when `b (k0 + 2) = true` and `b (k0 + 3) = false`. -/
structure PostFaultState9 where
  v1 : Bool
  v2 : Bool
  v3 : Bool
  v4 : Bool
  v5 : Bool
  v6 : Bool
  v7 : Bool
  v8 : Bool
  v9 : Bool
  deriving DecidableEq, Repr

def postFaultInit9 (b4 b5 : Bool) : PostFaultState9 :=
  ⟨true, true, false, false, false, !b4, true, xor b4 b5, !(b4 && b5)⟩

def postFaultStep9 (t r : Nat) (s : PostFaultState9) : PostFaultState9 :=
  match s with
  | ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ =>
    let f0 := fastAltTri (t % 7) (r % 4)
    let f1 := !(fastAltTri ((t + 1) % 7) (r % 4))
    strictBool (recoverLeftBit f1 f0 v1) fun n1 =>
    strictBool (recoverLeftBit n1 f1 v2) fun n2 =>
    strictBool (recoverLeftBit n2 n1 v3) fun n3 =>
    strictBool (recoverLeftBit n3 n2 v4) fun n4 =>
    strictBool (recoverLeftBit n4 n3 v5) fun n5 =>
    strictBool (recoverLeftBit n5 n4 v6) fun n6 =>
    strictBool (recoverLeftBit n6 n5 v7) fun n7 =>
    strictBool (recoverLeftBit n7 n6 v8) fun n8 =>
    strictBool (recoverLeftBit n8 n7 v9) fun n9 =>
    ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩

theorem postFaultStep9_eq (t r : Nat) (s : PostFaultState9) :
    postFaultStep9 t r s =
      let f0 := alternatingTriangleValue (t % 7) (r % 4)
      let f1 := !(alternatingTriangleValue ((t + 1) % 7) (r % 4))
      let n1 := recoverLeftBit f1 f0 s.v1
      let n2 := recoverLeftBit n1 f1 s.v2
      let n3 := recoverLeftBit n2 n1 s.v3
      let n4 := recoverLeftBit n3 n2 s.v4
      let n5 := recoverLeftBit n4 n3 s.v5
      let n6 := recoverLeftBit n5 n4 s.v6
      let n7 := recoverLeftBit n6 n5 s.v7
      let n8 := recoverLeftBit n7 n6 s.v8
      let n9 := recoverLeftBit n8 n7 s.v9
      ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := by
  rcases s with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩
  unfold postFaultStep9
  dsimp only
  repeat rw [strictBool_eq]
  rw [fastAltTri_eq (t % 7) (r % 4) (by omega) (by omega),
      fastAltTri_eq ((t + 1) % 7) (r % 4) (by omega) (by omega)]

def postFaultVec9 (b4 b5 : Bool) : Nat → Nat → PostFaultState9
  | 0, _ => postFaultInit9 b4 b5
  | t + 1, r => postFaultStep9 t r (postFaultVec9 b4 b5 t (r + 1))

theorem postFaultVec9_succ (b4 b5 : Bool) (t r : Nat) :
    postFaultVec9 b4 b5 (t + 1) r = postFaultStep9 t r (postFaultVec9 b4 b5 t (r + 1)) := rfl

theorem reconLeft_at_row_2k0_add_4_9 (b : Nat → Bool) (k0 m : Nat)
    (hb2 : b (k0 + 2) = true) (hb3 : b (k0 + 3) = false) (hm : m ≤ 9) :
    reconLeft b m (2 * k0 + 4) =
      reconLeft (fun i =>
        if i = 0 then true
        else if i = 1 then false
        else if i = 2 then b (k0 + 4)
        else b (k0 + 5)) m 0 := by
  have hRow : 2 * k0 + 4 = 2 * (k0 + 2) + 0 := by omega
  rw [hRow, reconLeft_shift_even b (k0 + 2) m 0]
  apply reconLeft_cone_locality
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hb2]
  · by_cases hi1 : i = 1
    · subst hi1
      have hIdx : k0 + 2 + 1 = k0 + 3 := by omega
      simp [hIdx, hb3]
    · by_cases hi2 : i = 2
      · subst hi2
        have hIdx : k0 + 2 + 2 = k0 + 4 := by omega
        simp [hIdx]
      · have hi3 : i = 3 := by omega
        subst hi3
        have hIdx : k0 + 2 + 3 = k0 + 5 := by omega
        simp [hIdx]

/-- **Section 2 Proof-Mined Theorem 28 (`0 sorry`) — Exact 9-Diagonal Post-Fault Transducer Equivalence**: -/
theorem postFaultVec9_eq_reconLeft
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hb2 : b (k0 + 2) = true)
    (hb3 : b (k0 + 3) = false) :
    ∀ (t r : Nat), t + r = 2 * k0 + 4 →
      postFaultVec9 (b (k0 + 4)) (b (k0 + 5)) t r =
        ⟨reconLeft b (t + 1) r,
         reconLeft b (t + 2) r,
         reconLeft b (t + 3) r,
         reconLeft b (t + 4) r,
         reconLeft b (t + 5) r,
         reconLeft b (t + 6) r,
         reconLeft b (t + 7) r,
         reconLeft b (t + 8) r,
         reconLeft b (t + 9) r⟩
  | 0, r, hSum => by
      have hr : r = 2 * k0 + 4 := by omega
      subst hr
      simp only [Nat.zero_add]
      rw [reconLeft_at_row_2k0_add_4_9 b k0 1 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9 b k0 2 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9 b k0 3 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9 b k0 4 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9 b k0 5 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9 b k0 6 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9 b k0 7 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9 b k0 8 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9 b k0 9 hb2 hb3 (by omega)]
      unfold postFaultVec9 postFaultInit9
      cases (b (k0 + 4)) <;> cases (b (k0 + 5)) <;> decide
  | t + 1, r, hSum => by
      have hIH := postFaultVec9_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 t (r + 1) (by omega)
      dsimp only [postFaultVec9]
      rw [hIH, postFaultStep9_eq]
      dsimp only
      have hf0 : alternatingTriangleValue (t % 7) (r % 4) = reconLeft b t r := by
        rw [← alternatingTriangleValue_mod_seven_four t r]
        exact (hTri t r (by omega)).symm
      have hf1 : (!alternatingTriangleValue ((t + 1) % 7) (r % 4)) = reconLeft b (t + 1) r := by
        rw [← alternatingTriangleValue_mod_seven_four (t + 1) r]
        exact (fault_line_exact_complement_all_d b k0 hEven hTri hz1 (t + 1) (by omega) r (by omega)).symm
      rw [hf0, hf1]
      rw [← reconLeft_succ_succ b t r]
      rw [← reconLeft_succ_succ b (t + 1) r]
      rw [← reconLeft_succ_succ b (t + 2) r]
      rw [← reconLeft_succ_succ b (t + 3) r]
      rw [← reconLeft_succ_succ b (t + 4) r]
      rw [← reconLeft_succ_succ b (t + 5) r]
      rw [← reconLeft_succ_succ b (t + 6) r]
      rw [← reconLeft_succ_succ b (t + 7) r]
      rw [← reconLeft_succ_succ b (t + 8) r]

theorem postFaultStep9_row_add_four (t r : Nat) (s : PostFaultState9) :
    postFaultStep9 t (r + 4) s = postFaultStep9 t r s := by
  rw [postFaultStep9_eq, postFaultStep9_eq]
  have hR : (r + 4) % 4 = r % 4 := by omega
  rw [hR]

theorem postFaultStep9_add_28 (t r : Nat) (s : PostFaultState9) :
    postFaultStep9 (t + 28) r s = postFaultStep9 t r s := by
  rw [postFaultStep9_eq, postFaultStep9_eq]
  have h0 : (t + 28) % 7 = t % 7 := by omega
  have h1 : (t + 28 + 1) % 7 = (t + 1) % 7 := by omega
  rw [h0, h1]

theorem postFaultStep9_add_224 (t r : Nat) (s : PostFaultState9) :
    postFaultStep9 (t + 224) r s = postFaultStep9 t r s := by
  have h224 : t + 224 = (((((((t + 28) + 28) + 28) + 28) + 28) + 28) + 28) + 28 := by omega
  rw [h224]
  repeat rw [postFaultStep9_add_28]

theorem postFaultVec9_row_add_four (b4 b5 : Bool) :
    ∀ (t r : Nat), postFaultVec9 b4 b5 t (r + 4) = postFaultVec9 b4 b5 t r
  | 0, _ => rfl
  | t + 1, r => by
      dsimp only [postFaultVec9]
      have hR : r + 4 + 1 = (r + 1) + 4 := by omega
      rw [hR, postFaultVec9_row_add_four b4 b5 t (r + 1), postFaultStep9_row_add_four t r]

theorem postFaultVec9_row_mod_four (b4 b5 : Bool) (t r : Nat) :
    postFaultVec9 b4 b5 t r = postFaultVec9 b4 b5 t (r % 4) := by
  have hStep : ∀ (q r0 : Nat), postFaultVec9 b4 b5 t (r0 + 4 * q) = postFaultVec9 b4 b5 t r0 := by
    intro q
    induction q with
    | zero => intro r0; rfl
    | succ q ih =>
        intro r0
        have hAdd : r0 + 4 * (q + 1) = (r0 + 4 * q) + 4 := by omega
        rw [hAdd, postFaultVec9_row_add_four b4 b5 t (r0 + 4 * q), ih r0]
  have hDecomp : r = r % 4 + 4 * (r / 4) := (Nat.mod_add_div r 4).symm
  conv => lhs; rw [hDecomp]
  exact hStep (r / 4) (r % 4)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem postFaultVec9_896_r0 (b4 b5 : Bool) :
    postFaultVec9 b4 b5 896 0 = postFaultVec9 b4 b5 0 0 := by
  cases b4 <;> cases b5 <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem postFaultVec9_896_r1 (b4 b5 : Bool) :
    postFaultVec9 b4 b5 896 1 = postFaultVec9 b4 b5 0 1 := by
  cases b4 <;> cases b5 <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem postFaultVec9_896_r2 (b4 b5 : Bool) :
    postFaultVec9 b4 b5 896 2 = postFaultVec9 b4 b5 0 2 := by
  cases b4 <;> cases b5 <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem postFaultVec9_896_r3 (b4 b5 : Bool) :
    postFaultVec9 b4 b5 896 3 = postFaultVec9 b4 b5 0 3 := by
  cases b4 <;> cases b5 <;> decide

/-- **Section 2 Proof-Mined Theorem 29 (`0 sorry`) — Period-896 Property of the 9-Bit Post-Fault Transducer**:
    Shifting elapsed steps `t` by `896 = 32 × 28` preserves `postFaultVec9` for all `b4, b5, t, r`. -/
theorem postFaultVec9_add_896 (b4 b5 : Bool) :
    ∀ (t r : Nat), postFaultVec9 b4 b5 (t + 896) r = postFaultVec9 b4 b5 t r
  | 0, r => by
      rw [postFaultVec9_row_mod_four b4 b5 896 r, postFaultVec9_row_mod_four b4 b5 0 r]
      have hRem : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
      rcases hRem with h0 | h1 | h2 | h3
      · rw [h0]; exact postFaultVec9_896_r0 b4 b5
      · rw [h1]; exact postFaultVec9_896_r1 b4 b5
      · rw [h2]; exact postFaultVec9_896_r2 b4 b5
      · rw [h3]; exact postFaultVec9_896_r3 b4 b5
  | t + 1, r => by
      have hL : (t + 1) + 896 = (t + 896) + 1 := by omega
      rw [hL, postFaultVec9_succ b4 b5 (t + 896) r, postFaultVec9_succ b4 b5 t r]
      rw [postFaultVec9_add_896 b4 b5 t (r + 1)]
      have h896 : t + 896 = (((t + 224) + 224) + 224) + 224 := by omega
      rw [h896]
      repeat rw [postFaultStep9_add_224]

theorem postFaultVec9_add_896_mul (b4 b5 : Bool) (t0 r : Nat) :
    ∀ (q : Nat), postFaultVec9 b4 b5 (t0 + 896 * q) r = postFaultVec9 b4 b5 t0 r
  | 0 => rfl
  | q + 1 => by
      have hAdd : t0 + 896 * (q + 1) = (t0 + 896 * q) + 896 := by omega
      rw [hAdd, postFaultVec9_add_896 b4 b5 (t0 + 896 * q) r, postFaultVec9_add_896_mul b4 b5 t0 r q]

theorem postFaultVec9_mod_896_four (b4 b5 : Bool) (t r : Nat) :
    postFaultVec9 b4 b5 t r = postFaultVec9 b4 b5 (t % 896) (r % 4) := by
  rw [postFaultVec9_row_mod_four b4 b5 t r]
  have hDecomp : t = t % 896 + 896 * (t / 896) := (Nat.mod_add_div t 896).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec9_add_896_mul b4 b5 (t % 896) (r % 4) (t / 896)

theorem reconLeft_eq_postFaultVec9_v6
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false) (hb2 : b (k0 + 2) = true) (hb3 : b (k0 + 3) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 6) r = (postFaultVec9 (b (k0 + 4)) (b (k0 + 5)) (t % 896) (r % 4)).v6 := by
  have hVec := postFaultVec9_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 t r hSum
  have hProj := congrArg PostFaultState9.v6 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec9_mod_896_four]

theorem reconLeft_eq_postFaultVec9_v7
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false) (hb2 : b (k0 + 2) = true) (hb3 : b (k0 + 3) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 7) r = (postFaultVec9 (b (k0 + 4)) (b (k0 + 5)) (t % 896) (r % 4)).v7 := by
  have hVec := postFaultVec9_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 t r hSum
  have hProj := congrArg PostFaultState9.v7 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec9_mod_896_four]

theorem reconLeft_eq_postFaultVec9_v8
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false) (hb2 : b (k0 + 2) = true) (hb3 : b (k0 + 3) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 8) r = (postFaultVec9 (b (k0 + 4)) (b (k0 + 5)) (t % 896) (r % 4)).v8 := by
  have hVec := postFaultVec9_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 t r hSum
  have hProj := congrArg PostFaultState9.v8 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec9_mod_896_four]

theorem reconLeft_eq_postFaultVec9_v9
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false) (hb2 : b (k0 + 2) = true) (hb3 : b (k0 + 3) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 9) r = (postFaultVec9 (b (k0 + 4)) (b (k0 + 5)) (t % 896) (r % 4)).v9 := by
  have hVec := postFaultVec9_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 t r hSum
  have hProj := congrArg PostFaultState9.v9 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec9_mod_896_four]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Theorem 30 (`0 sorry`) — Complete Exclusion of the `k0 % 112 = 20` Residual Family at `M = 2 * k0 + 4`**:
    Across all 4 mod-448 subclasses `k0 % 448 ∈ {20, 132, 244, 356}` of `k0 % 112 = 20`,
    every pair `(b (k0 + 4), b (k0 + 5))` is unconditionally refuted within stages `s ∈ {3, 4}`! -/
theorem branch_c_delta4_mod112_20_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod112 : k0 % 112 = 20) :
    ¬ BranchCSurvives b (2 * k0 + 4) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 4) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta4_mod112_20_forces_b2_b3 b k0 hMod112 hSurv with ⟨hb2, hb3⟩
  have hs3_0 : (postFaultVec9 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0 + 1) % 896) 3).v6 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 3).1
    unfold subDiag at h
    have hD : 2 * k0 + 4 + 3 = (2 * k0 + 1) + 6 := by omega
    have hR : 3 + 0 = 3 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_v6 b k0 hEven hTri hz1 hb2 hb3 (2 * k0 + 1) 3 (by omega)] at h
    exact h
  have hs3_1 : (postFaultVec9 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0) % 896) 0).v7 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 3).2
    unfold subDiag at h
    have hD : 2 * k0 + 4 + 3 = (2 * k0) + 7 := by omega
    have hR : 3 + 1 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_v7 b k0 hEven hTri hz1 hb2 hb3 (2 * k0) 4 (by omega)] at h
    exact h
  have hs4_0 : (postFaultVec9 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0) % 896) 0).v8 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 4).1
    unfold subDiag at h
    have hD : 2 * k0 + 4 + 4 = (2 * k0) + 8 := by omega
    have hR : 4 + 0 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_v8 b k0 hEven hTri hz1 hb2 hb3 (2 * k0) 4 (by omega)] at h
    exact h
  have hs4_1 : (postFaultVec9 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0 - 1) % 896) 1).v9 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 4).2
    unfold subDiag at h
    have hD : 2 * k0 + 4 + 4 = (2 * k0 - 1) + 9 := by omega
    have hR : 4 + 1 = 5 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_v9 b k0 hEven hTri hz1 hb2 hb3 (2 * k0 - 1) 5 (by omega)] at h
    exact h
  have hMod448 : k0 % 448 = 20 ∨ k0 % 448 = 132 ∨ k0 % 448 = 244 ∨ k0 % 448 = 356 := by omega
  rcases hMod448 with h20 | h132 | h244 | h356
  · have ht1 : (2 * k0 + 1) % 896 = 41 := by omega
    have ht0 : (2 * k0) % 896 = 40 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 39 := by omega
    rw [ht1] at hs3_0; rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1
    revert hs3_0 hs3_1 hs4_0 hs4_1
    generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
    cases b4 <;> cases b5 <;> decide
  · have ht1 : (2 * k0 + 1) % 896 = 265 := by omega
    have ht0 : (2 * k0) % 896 = 264 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 263 := by omega
    rw [ht1] at hs3_0; rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1
    revert hs3_0 hs3_1 hs4_0 hs4_1
    generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
    cases b4 <;> cases b5 <;> decide
  · have ht1 : (2 * k0 + 1) % 896 = 489 := by omega
    have ht0 : (2 * k0) % 896 = 488 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 487 := by omega
    rw [ht1] at hs3_0; rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1
    revert hs3_0 hs3_1 hs4_0 hs4_1
    generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
    cases b4 <;> cases b5 <;> decide
  · have ht1 : (2 * k0 + 1) % 896 = 713 := by omega
    have ht0 : (2 * k0) % 896 = 712 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 711 := by omega
    rw [ht1] at hs3_0; rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1
    revert hs3_0 hs3_1 hs4_0 hs4_1
    generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
    cases b4 <;> cases b5 <;> decide

/-- **Section 2 Proof-Mined Theorem 31 (`0 sorry`) — Complete Unconditional Exclusion of `Δ_C = 4` (`M = 2 * k0 + 4`)**:
    Combines `branch_c_delta4_mod112_20_exclusion` (`k0 % 112 = 20`) and
    `branch_c_delta4_non_mod112_20_exclusion` (`k0 % 112 ≠ 20`) to exclude **all `k0 : Nat`**
    at offset `M = 2 * k0 + 4`! -/
theorem branch_c_delta4_complete_exclusion
    (b : Nat → Bool) (k0 : Nat) :
    ¬ BranchCSurvives b (2 * k0 + 4) k0 := by
  by_cases h20 : k0 % 112 = 20
  · exact branch_c_delta4_mod112_20_exclusion b k0 h20
  · exact branch_c_delta4_non_mod112_20_exclusion b k0 h20

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1D. Branch C `Δ_C = 3` (`M = 2 * k0 + 3`) Stage-3 Post-Fault Reduction,
--      Complete Mod-7 Family Exclusions (`k0 % 7 ∈ {0, 3, 5, 6}`), and
--      51/56 Mod-112 & 103/224 Mod-224 Exclusions (`0 sorryAx`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

theorem reconLeft_eq_postFaultVec_v1
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 1) r = (postFaultVec (b (k0 + 2)) (b (k0 + 3)) (t % 224) (r % 4)).v1 := by
  have hVec := postFaultVec_eq_reconLeft b k0 hEven hTri hz1 t r hSum
  have hProj := congrArg PostFaultState.v1 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec_mod_224_four]

/-- Combined stage `s ≤ 3` necessity predicate for `M = 2 * k0 + 3` (`Δ_C = 3`),
    indexed purely by `m112 = k0 % 112` and `(b2, b3) = (b (k0 + 2), b (k0 + 3))`. -/
def delta3SurvivesStage3 (m112 : Nat) (b2 b3 : Bool) : Bool :=
  !(b2 && b3) &&
  alternatingTriangleValue ((2 * m112 + 3) % 7) 0 &&
  !(alternatingTriangleValue ((2 * m112 + 3) % 7) 1) &&
  (postFaultVec b2 b3 ((2 * m112 + 3) % 224) 1).v1 &&
  (postFaultVec b2 b3 ((2 * m112 + 2) % 224) 2).v2 &&
  (postFaultVec b2 b3 ((2 * m112 + 2) % 224) 2).v3 &&
  (postFaultVec b2 b3 ((2 * m112 + 1) % 224) 3).v4 &&
  (postFaultVec b2 b3 ((2 * m112 + 1) % 224) 3).v5

/-- Ground boolean certificate that all pairs `(b2, b3)` are refuted by stage `s ≤ 3`
    at `M = 2 * k0 + 3` (`Δ_C = 3`) for residue class `m = k0 % 112`. -/
def delta3Stage3RefutesMod112 (m : Nat) : Bool :=
  !delta3SurvivesStage3 m false false &&
  !delta3SurvivesStage3 m false true &&
  !delta3SurvivesStage3 m true false &&
  !delta3SurvivesStage3 m true true

theorem not_delta3SurvivesStage3_of_refutesMod112
    (m : Nat) (b2 b3 : Bool)
    (hRef : delta3Stage3RefutesMod112 m = true)
    (hSurv : delta3SurvivesStage3 m b2 b3 = true) :
    False := by
  unfold delta3Stage3RefutesMod112 at hRef
  cases b2 <;> cases b3 <;>
    (revert hRef hSurv;
     generalize delta3SurvivesStage3 m false false = s00;
     generalize delta3SurvivesStage3 m false true = s01;
     generalize delta3SurvivesStage3 m true false = s10;
     generalize delta3SurvivesStage3 m true true = s11;
     cases s00 <;> cases s01 <;> cases s10 <;> cases s11 <;> decide)

/-- **Section 2 Proof-Mined Theorem 32 (`0 sorry`) — Stage-3 Mod-112 Reduction for `Δ_C = 3` (`M = 2 * k0 + 3`)**:
    Every `k0 : Nat` surviving `BranchCSurvives b (2 * k0 + 3) k0` satisfies
    `delta3SurvivesStage3 (k0 % 112) (b (k0 + 2)) (b (k0 + 3)) = true`. -/
theorem branch_c_delta3_stage3_necessity
    (b : Nat → Bool) (k0 : Nat)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    delta3SurvivesStage3 (k0 % 112) (b (k0 + 2)) (b (k0 + 3)) = true := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM2 : (b (k0 + 2) && b (k0 + 3)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 2)
  have hm7 : (2 * k0 + 3) % 7 = (2 * (k0 % 112) + 3) % 7 := by omega
  have ht3 : (2 * k0 + 3) % 224 = (2 * (k0 % 112) + 3) % 224 := by omega
  have ht2 : (2 * k0 + 2) % 224 = (2 * (k0 % 112) + 2) % 224 := by omega
  have ht1 : (2 * k0 + 1) % 224 = (2 * (k0 % 112) + 1) % 224 := by omega
  have hs0_0 : alternatingTriangleValue ((2 * (k0 % 112) + 3) % 7) 0 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 0).1
    unfold subDiag at h
    rw [Nat.add_zero, Nat.add_zero, hTri (2 * k0 + 3) 0 (by omega),
        alternatingTriangleValue_mod_seven_four (2 * k0 + 3) 0, hm7] at h
    exact h
  have hs0_1 : (!(alternatingTriangleValue ((2 * (k0 % 112) + 3) % 7) 1)) = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 0).2
    unfold subDiag at h
    rw [Nat.add_zero, Nat.zero_add,
        fault_line_exact_complement_all_d b k0 hEven hTri hz1 (2 * k0 + 3) (by omega) 1 (by omega),
        alternatingTriangleValue_mod_seven_four (2 * k0 + 3) 1, hm7] at h
    exact h
  have hs1_0 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * (k0 % 112) + 3) % 224) 1).v1 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 1).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 1 = (2 * k0 + 3) + 1 := rfl
    have hR : 1 + 0 = 1 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v1 b k0 hEven hTri hz1 (2 * k0 + 3) 1 (by omega), ht3] at h
    exact h
  have hs1_1 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * (k0 % 112) + 2) % 224) 2).v2 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 1).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 1 = (2 * k0 + 2) + 2 := by omega
    have hR : 1 + 1 = 2 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v2 b k0 hEven hTri hz1 (2 * k0 + 2) 2 (by omega), ht2] at h
    exact h
  have hs2_0 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * (k0 % 112) + 2) % 224) 2).v3 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 2).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 2 = (2 * k0 + 2) + 3 := by omega
    have hR : 2 + 0 = 2 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v3 b k0 hEven hTri hz1 (2 * k0 + 2) 2 (by omega), ht2] at h
    exact h
  have hs2_1 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * (k0 % 112) + 1) % 224) 3).v4 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 2).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 2 = (2 * k0 + 1) + 4 := by omega
    have hR : 2 + 1 = 3 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v4 b k0 hEven hTri hz1 (2 * k0 + 1) 3 (by omega), ht1] at h
    exact h
  have hs3_0 : (postFaultVec (b (k0 + 2)) (b (k0 + 3)) ((2 * (k0 % 112) + 1) % 224) 3).v5 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 3).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 3 = (2 * k0 + 1) + 5 := by omega
    have hR : 3 + 0 = 3 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec_v5 b k0 hEven hTri hz1 (2 * k0 + 1) 3 (by omega), ht1] at h
    exact h
  unfold delta3SurvivesStage3
  rw [hGM2, hs0_0, hs0_1, hs1_0, hs1_1, hs2_0, hs2_1, hs3_0]
  rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Section 2 Proof-Mined Theorem 33 (`0 sorry`) — Complete Exclusion of `k0 % 7 = 5` (`k0 % 14 = 12`) at `Δ_C = 3`**:
    Every `k0` with `k0 % 7 = 5` (`k0 % 112 ∈ {12, 26, 40, 54, 68, 82, 96, 110}`) is unconditionally
    excluded within stage `s ≤ 3` at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod7_5_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod7 : k0 % 7 = 5) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hSt3 := branch_c_delta3_stage3_necessity b k0 hSurv
  have hRef : delta3Stage3RefutesMod112 (k0 % 112) = true := by
    have hm : k0 % 112 = 12 ∨ k0 % 112 = 26 ∨ k0 % 112 = 40 ∨ k0 % 112 = 54 ∨
              k0 % 112 = 68 ∨ k0 % 112 = 82 ∨ k0 % 112 = 96 ∨ k0 % 112 = 110 := by omega
    rcases hm with h | h | h | h | h | h | h | h <;> (rw [h]; decide)
  exact not_delta3SurvivesStage3_of_refutesMod112 (k0 % 112) (b (k0 + 2)) (b (k0 + 3)) hRef hSt3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Section 2 Proof-Mined Theorem 34 (`0 sorry`) — Complete Exclusion of `k0 % 7 = 0` (`k0 % 14 = 0`) at `Δ_C = 3`**:
    Every `k0` with `k0 % 7 = 0` (`k0 % 112 ∈ {0, 14, 28, 42, 56, 70, 84, 98}`) is unconditionally
    excluded within stage `s ≤ 3` at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod7_0_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod7 : k0 % 7 = 0) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hSt3 := branch_c_delta3_stage3_necessity b k0 hSurv
  have hRef : delta3Stage3RefutesMod112 (k0 % 112) = true := by
    have hm : k0 % 112 = 0 ∨ k0 % 112 = 14 ∨ k0 % 112 = 28 ∨ k0 % 112 = 42 ∨
              k0 % 112 = 56 ∨ k0 % 112 = 70 ∨ k0 % 112 = 84 ∨ k0 % 112 = 98 := by omega
    rcases hm with h | h | h | h | h | h | h | h <;> (rw [h]; decide)
  exact not_delta3SurvivesStage3_of_refutesMod112 (k0 % 112) (b (k0 + 2)) (b (k0 + 3)) hRef hSt3

/-- **Section 2 Proof-Mined Corollary 35 (`0 sorry`) — Complete Exclusion of 4/7 Mod-7 Families `k0 % 7 ∈ {0, 3, 5, 6}` at `Δ_C = 3`**:
    Combines stage-0 exclusion (`k0 % 7 ∈ {3, 6}`) with stage-3 post-fault exclusion (`k0 % 7 ∈ {0, 5}`)
    to unconditionally exclude 4 out of 7 complete mod-7 families at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod7_0_3_5_6_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod7 : k0 % 7 = 0 ∨ k0 % 7 = 3 ∨ k0 % 7 = 5 ∨ k0 % 7 = 6) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  rcases hMod7 with h0 | h3 | h5 | h6
  · exact branch_c_delta3_mod7_0_exclusion b k0 h0
  · exact branch_c_delta3_stage0_exclusion b k0 (by omega)
  · exact branch_c_delta3_mod7_5_exclusion b k0 h5
  · exact branch_c_delta3_stage0_exclusion b k0 (by omega)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Section 2 Proof-Mined Theorem 36 (`0 sorry`) — 6/8 Exclusion of `k0 % 14 = 2` (`k0 % 7 = 2`) at `Δ_C = 3`**:
    Within `k0 % 14 = 2`, every `k0` with `k0 % 112 ∉ {16, 72}` (`k0 % 112 ∈ {2, 30, 44, 58, 86, 100}`)
    is unconditionally excluded within stage `s ≤ 3` at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod14_2_stage3_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod14 : k0 % 14 = 2)
    (h16 : k0 % 112 ≠ 16) (h72 : k0 % 112 ≠ 72) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hSt3 := branch_c_delta3_stage3_necessity b k0 hSurv
  have hRef : delta3Stage3RefutesMod112 (k0 % 112) = true := by
    have hm : k0 % 112 = 2 ∨ k0 % 112 = 30 ∨ k0 % 112 = 44 ∨
              k0 % 112 = 58 ∨ k0 % 112 = 86 ∨ k0 % 112 = 100 := by omega
    rcases hm with h | h | h | h | h | h <;> (rw [h]; decide)
  exact not_delta3SurvivesStage3_of_refutesMod112 (k0 % 112) (b (k0 + 2)) (b (k0 + 3)) hRef hSt3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Section 2 Proof-Mined Theorem 37 (`0 sorry`) — 6/8 Exclusion of `k0 % 14 = 4` (`k0 % 7 = 4`) at `Δ_C = 3`**:
    Within `k0 % 14 = 4`, every `k0` with `k0 % 112 ∉ {32, 88}` (`k0 % 112 ∈ {4, 18, 46, 60, 74, 102}`)
    is unconditionally excluded within stage `s ≤ 3` at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod14_4_stage3_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod14 : k0 % 14 = 4)
    (h32 : k0 % 112 ≠ 32) (h88 : k0 % 112 ≠ 88) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hSt3 := branch_c_delta3_stage3_necessity b k0 hSurv
  have hRef : delta3Stage3RefutesMod112 (k0 % 112) = true := by
    have hm : k0 % 112 = 4 ∨ k0 % 112 = 18 ∨ k0 % 112 = 46 ∨
              k0 % 112 = 60 ∨ k0 % 112 = 74 ∨ k0 % 112 = 102 := by omega
    rcases hm with h | h | h | h | h | h <;> (rw [h]; decide)
  exact not_delta3SurvivesStage3_of_refutesMod112 (k0 % 112) (b (k0 + 2)) (b (k0 + 3)) hRef hSt3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Section 2 Proof-Mined Theorem 38 (`0 sorry`) — 7/8 Exclusion of `k0 % 14 = 8` (`k0 % 7 = 1`) at `Δ_C = 3`**:
    Within `k0 % 14 = 8`, every `k0` with `k0 % 112 ≠ 50` (`k0 % 112 ∈ {8, 22, 36, 64, 78, 92, 106}`)
    is unconditionally excluded within stage `s ≤ 3` at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod14_8_stage3_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod14 : k0 % 14 = 8)
    (h50 : k0 % 112 ≠ 50) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hSt3 := branch_c_delta3_stage3_necessity b k0 hSurv
  have hRef : delta3Stage3RefutesMod112 (k0 % 112) = true := by
    have hm : k0 % 112 = 8 ∨ k0 % 112 = 22 ∨ k0 % 112 = 36 ∨ k0 % 112 = 64 ∨
              k0 % 112 = 78 ∨ k0 % 112 = 92 ∨ k0 % 112 = 106 := by omega
    rcases hm with h | h | h | h | h | h | h <;> (rw [h]; decide)
  exact not_delta3SurvivesStage3_of_refutesMod112 (k0 % 112) (b (k0 + 2)) (b (k0 + 3)) hRef hSt3

/-- **Section 2 Proof-Mined Theorem 39 (`0 sorry`) — 51/56 Exclusion of Even `k0` (107/112 of All `k0`) at `Δ_C = 3` (`M = 2 * k0 + 3`)**:
    Across all 56 even residue classes mod 112, every `k0` with `k0 % 112 ∉ {16, 32, 50, 72, 88}`
    (51 out of 56 even residue classes mod 112, or 107 out of 112 of all `k0 : Nat`) is unconditionally
    excluded within stage `s ≤ 3` at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod112_51_of_56_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (h16 : k0 % 112 ≠ 16) (h32 : k0 % 112 ≠ 32) (h50 : k0 % 112 ≠ 50)
    (h72 : k0 % 112 ≠ 72) (h88 : k0 % 112 ≠ 88) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have h14 : k0 % 14 = 0 ∨ k0 % 14 = 2 ∨ k0 % 14 = 4 ∨ k0 % 14 = 6 ∨
             k0 % 14 = 8 ∨ k0 % 14 = 10 ∨ k0 % 14 = 12 := by omega
  rcases h14 with hm0 | hm2 | hm4 | hm6 | hm8 | hm10 | hm12
  · exact branch_c_delta3_mod7_0_exclusion b k0 (by omega) hSurv
  · exact branch_c_delta3_mod14_2_stage3_exclusion b k0 hm2 h16 h72 hSurv
  · exact branch_c_delta3_mod14_4_stage3_exclusion b k0 hm4 h32 h88 hSurv
  · exact branch_c_delta3_stage0_exclusion b k0 (by omega) hSurv
  · exact branch_c_delta3_mod14_8_stage3_exclusion b k0 hm8 h50 hSurv
  · exact branch_c_delta3_stage0_exclusion b k0 (by omega) hSurv
  · exact branch_c_delta3_mod7_5_exclusion b k0 (by omega) hSurv

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Section 2 Proof-Mined Lemma 40 (`0 sorry`) — Stage-3 Bit Forcing for `k0 % 112 = 50` at `M = 2 * k0 + 3`**:
    Whenever `k0 % 112 = 50` and `BranchCSurvives b (2 * k0 + 3) k0`, stage `s ≤ 3` uniquely forces
    `b (k0 + 2) = true` and `b (k0 + 3) = false`. -/
theorem branch_c_delta3_mod112_50_forces_b2_b3
    (b : Nat → Bool) (k0 : Nat)
    (hMod112 : k0 % 112 = 50)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = true ∧ b (k0 + 3) = false := by
  have hSt3 := branch_c_delta3_stage3_necessity b k0 hSurv
  rw [hMod112] at hSt3
  revert hSt3
  generalize b (k0 + 2) = b2; generalize b (k0 + 3) = b3
  cases b2 <;> cases b3 <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Theorem 41 (`0 sorry`) — Exclusion of `k0 % 224 = 50` (`k0 % 448 ∈ {50, 274}`) at `M = 2 * k0 + 3`**:
    Within `k0 % 112 = 50`, every `k0` with `k0 % 224 = 50` has forced prefix `(b2, b3) = (true, false)`
    and is unconditionally refuted across stages `s ∈ {3, 4}` (`v6` at `s = 3, j = 1` and `v7` at `s = 4, j = 0` of `postFaultVec9`)! -/
theorem branch_c_delta3_mod224_50_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod224 : k0 % 224 = 50) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod112_50_forces_b2_b3 b k0 (by omega) hSurv with ⟨hb2, hb3⟩
  have hs3_1 : (postFaultVec9 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0) % 896) 0).v6 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 3).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 3 = (2 * k0) + 6 := by omega
    have hR : 3 + 1 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_v6 b k0 hEven hTri hz1 hb2 hb3 (2 * k0) 4 (by omega)] at h
    exact h
  have hs4_0 : (postFaultVec9 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0) % 896) 0).v7 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 4).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 4 = (2 * k0) + 7 := by omega
    have hR : 4 + 0 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_v7 b k0 hEven hTri hz1 hb2 hb3 (2 * k0) 4 (by omega)] at h
    exact h
  have hMod448 : k0 % 448 = 50 ∨ k0 % 448 = 274 := by omega
  rcases hMod448 with h50 | h274
  · have ht0 : (2 * k0) % 896 = 100 := by omega
    rw [ht0] at hs3_1 hs4_0
    revert hs3_1 hs4_0
    generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
    cases b4 <;> cases b5 <;> decide
  · have ht0 : (2 * k0) % 896 = 548 := by omega
    rw [ht0] at hs3_1 hs4_0
    revert hs3_1 hs4_0
    generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
    cases b4 <;> cases b5 <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Section 2 Proof-Mined Lemma 42 (`0 sorry`) — Stage-3 Prefix Forcing `(b2, b3, b4) = (false, true, false)` for `k0 % 112 ∈ {72, 88}` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod112_72_88_forces_b2_b3_b4
    (b : Nat → Bool) (k0 : Nat)
    (hMod112 : k0 % 112 = 72 ∨ k0 % 112 = 88)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = false ∧ b (k0 + 3) = true ∧ b (k0 + 4) = false := by
  have hSt3 := branch_c_delta3_stage3_necessity b k0 hSurv
  have hGM3 : (b (k0 + 3) && b (k0 + 4)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 3)
  have hb23 : b (k0 + 2) = false ∧ b (k0 + 3) = true := by
    rcases hMod112 with h72 | h88
    · rw [h72] at hSt3; revert hSt3
      generalize b (k0 + 2) = b2; generalize b (k0 + 3) = b3
      cases b2 <;> cases b3 <;> decide
    · rw [h88] at hSt3; revert hSt3
      generalize b (k0 + 2) = b2; generalize b (k0 + 3) = b3
      cases b2 <;> cases b3 <;> decide
  have hb4 : b (k0 + 4) = false := by
    rw [hb23.2, Bool.true_and] at hGM3
    exact hGM3
  exact ⟨hb23.1, hb23.2, hb4⟩

/-- 10-diagonal post-fault state tracking `d + r = 2 * k0 + 5 .. 2 * k0 + 14`
    when `b (k0 + 2) = false`, `b (k0 + 3) = true`, and `b (k0 + 4) = false`. -/
structure PostFaultState10 where
  v1 : Bool
  v2 : Bool
  v3 : Bool
  v4 : Bool
  v5 : Bool
  v6 : Bool
  v7 : Bool
  v8 : Bool
  v9 : Bool
  v10 : Bool
  deriving DecidableEq, Repr

def postFaultInit10_010 (b5 b6 : Bool) : PostFaultState10 :=
  ⟨true, false, true, true, true, true, true, b5, !b5, xor b5 b6⟩

def postFaultStep10 (t r : Nat) (s : PostFaultState10) : PostFaultState10 :=
  match s with
  | ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ =>
    let f0 := fastAltTri (t % 7) (r % 4)
    let f1 := !(fastAltTri ((t + 1) % 7) (r % 4))
    strictBool (recoverLeftBit f1 f0 v1) fun n1 =>
    strictBool (recoverLeftBit n1 f1 v2) fun n2 =>
    strictBool (recoverLeftBit n2 n1 v3) fun n3 =>
    strictBool (recoverLeftBit n3 n2 v4) fun n4 =>
    strictBool (recoverLeftBit n4 n3 v5) fun n5 =>
    strictBool (recoverLeftBit n5 n4 v6) fun n6 =>
    strictBool (recoverLeftBit n6 n5 v7) fun n7 =>
    strictBool (recoverLeftBit n7 n6 v8) fun n8 =>
    strictBool (recoverLeftBit n8 n7 v9) fun n9 =>
    strictBool (recoverLeftBit n9 n8 v10) fun n10 =>
    ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩

theorem postFaultStep10_eq (t r : Nat) (s : PostFaultState10) :
    postFaultStep10 t r s =
      let f0 := alternatingTriangleValue (t % 7) (r % 4)
      let f1 := !(alternatingTriangleValue ((t + 1) % 7) (r % 4))
      let n1 := recoverLeftBit f1 f0 s.v1
      let n2 := recoverLeftBit n1 f1 s.v2
      let n3 := recoverLeftBit n2 n1 s.v3
      let n4 := recoverLeftBit n3 n2 s.v4
      let n5 := recoverLeftBit n4 n3 s.v5
      let n6 := recoverLeftBit n5 n4 s.v6
      let n7 := recoverLeftBit n6 n5 s.v7
      let n8 := recoverLeftBit n7 n6 s.v8
      let n9 := recoverLeftBit n8 n7 s.v9
      let n10 := recoverLeftBit n9 n8 s.v10
      ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := by
  rcases s with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩
  unfold postFaultStep10
  dsimp only
  repeat rw [strictBool_eq]
  rw [fastAltTri_eq (t % 7) (r % 4) (by omega) (by omega),
      fastAltTri_eq ((t + 1) % 7) (r % 4) (by omega) (by omega)]

def postFaultVec10_010 (b5 b6 : Bool) : Nat → Nat → PostFaultState10
  | 0, _ => postFaultInit10_010 b5 b6
  | t + 1, r => postFaultStep10 t r (postFaultVec10_010 b5 b6 t (r + 1))

theorem postFaultVec10_010_succ (b5 b6 : Bool) (t r : Nat) :
    postFaultVec10_010 b5 b6 (t + 1) r = postFaultStep10 t r (postFaultVec10_010 b5 b6 t (r + 1)) := rfl

theorem reconLeft_at_row_2k0_add_4_10_010 (b : Nat → Bool) (k0 m : Nat)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false)
    (hm : m ≤ 10) :
    reconLeft b m (2 * k0 + 4) =
      reconLeft (fun i =>
        if i = 0 then false
        else if i = 1 then true
        else if i = 2 then false
        else if i = 3 then b (k0 + 5)
        else b (k0 + 6)) m 0 := by
  have hRow : 2 * k0 + 4 = 2 * (k0 + 2) + 0 := by omega
  rw [hRow, reconLeft_shift_even b (k0 + 2) m 0]
  apply reconLeft_cone_locality
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hb2]
  · by_cases hi1 : i = 1
    · subst hi1
      have hIdx : k0 + 2 + 1 = k0 + 3 := by omega
      simp [hIdx, hb3]
    · by_cases hi2 : i = 2
      · subst hi2
        have hIdx : k0 + 2 + 2 = k0 + 4 := by omega
        simp [hIdx, hb4]
      · by_cases hi3 : i = 3
        · subst hi3
          have hIdx : k0 + 2 + 3 = k0 + 5 := by omega
          simp [hIdx]
        · have hi4 : i = 4 := by omega
          subst hi4
          have hIdx : k0 + 2 + 4 = k0 + 6 := by omega
          simp [hIdx]

theorem postFaultVec10_010_eq_reconLeft
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false) :
    ∀ (t r : Nat), t + r = 2 * k0 + 4 →
      postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) t r =
        ⟨reconLeft b (t + 1) r,
         reconLeft b (t + 2) r,
         reconLeft b (t + 3) r,
         reconLeft b (t + 4) r,
         reconLeft b (t + 5) r,
         reconLeft b (t + 6) r,
         reconLeft b (t + 7) r,
         reconLeft b (t + 8) r,
         reconLeft b (t + 9) r,
         reconLeft b (t + 10) r⟩
  | 0, r, hSum => by
      have hr : r = 2 * k0 + 4 := by omega
      subst hr
      simp only [Nat.zero_add]
      rw [reconLeft_at_row_2k0_add_4_10_010 b k0 1 hb2 hb3 hb4 (by omega),
          reconLeft_at_row_2k0_add_4_10_010 b k0 2 hb2 hb3 hb4 (by omega),
          reconLeft_at_row_2k0_add_4_10_010 b k0 3 hb2 hb3 hb4 (by omega),
          reconLeft_at_row_2k0_add_4_10_010 b k0 4 hb2 hb3 hb4 (by omega),
          reconLeft_at_row_2k0_add_4_10_010 b k0 5 hb2 hb3 hb4 (by omega),
          reconLeft_at_row_2k0_add_4_10_010 b k0 6 hb2 hb3 hb4 (by omega),
          reconLeft_at_row_2k0_add_4_10_010 b k0 7 hb2 hb3 hb4 (by omega),
          reconLeft_at_row_2k0_add_4_10_010 b k0 8 hb2 hb3 hb4 (by omega),
          reconLeft_at_row_2k0_add_4_10_010 b k0 9 hb2 hb3 hb4 (by omega),
          reconLeft_at_row_2k0_add_4_10_010 b k0 10 hb2 hb3 hb4 (by omega)]
      unfold postFaultVec10_010 postFaultInit10_010
      cases (b (k0 + 5)) <;> cases (b (k0 + 6)) <;> decide
  | t + 1, r, hSum => by
      have hIH := postFaultVec10_010_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 hb4 t (r + 1) (by omega)
      dsimp only [postFaultVec10_010]
      rw [hIH, postFaultStep10_eq]
      dsimp only
      have hf0 : alternatingTriangleValue (t % 7) (r % 4) = reconLeft b t r := by
        rw [← alternatingTriangleValue_mod_seven_four t r]
        exact (hTri t r (by omega)).symm
      have hf1 : (!alternatingTriangleValue ((t + 1) % 7) (r % 4)) = reconLeft b (t + 1) r := by
        rw [← alternatingTriangleValue_mod_seven_four (t + 1) r]
        exact (fault_line_exact_complement_all_d b k0 hEven hTri hz1 (t + 1) (by omega) r (by omega)).symm
      rw [hf0, hf1]
      rw [← reconLeft_succ_succ b t r]
      rw [← reconLeft_succ_succ b (t + 1) r]
      rw [← reconLeft_succ_succ b (t + 2) r]
      rw [← reconLeft_succ_succ b (t + 3) r]
      rw [← reconLeft_succ_succ b (t + 4) r]
      rw [← reconLeft_succ_succ b (t + 5) r]
      rw [← reconLeft_succ_succ b (t + 6) r]
      rw [← reconLeft_succ_succ b (t + 7) r]
      rw [← reconLeft_succ_succ b (t + 8) r]
      rw [← reconLeft_succ_succ b (t + 9) r]

theorem postFaultStep10_row_add_four (t r : Nat) (s : PostFaultState10) :
    postFaultStep10 t (r + 4) s = postFaultStep10 t r s := by
  rw [postFaultStep10_eq, postFaultStep10_eq]
  have hR : (r + 4) % 4 = r % 4 := by omega
  rw [hR]

theorem postFaultStep10_add_28 (t r : Nat) (s : PostFaultState10) :
    postFaultStep10 (t + 28) r s = postFaultStep10 t r s := by
  rw [postFaultStep10_eq, postFaultStep10_eq]
  have h0 : (t + 28) % 7 = t % 7 := by omega
  have h1 : (t + 28 + 1) % 7 = (t + 1) % 7 := by omega
  rw [h0, h1]

theorem postFaultStep10_add_224 (t r : Nat) (s : PostFaultState10) :
    postFaultStep10 (t + 224) r s = postFaultStep10 t r s := by
  have h224 : t + 224 = (((((((t + 28) + 28) + 28) + 28) + 28) + 28) + 28) + 28 := by omega
  rw [h224]
  repeat rw [postFaultStep10_add_28]

theorem postFaultVec10_010_row_add_four (b5 b6 : Bool) :
    ∀ (t r : Nat), postFaultVec10_010 b5 b6 t (r + 4) = postFaultVec10_010 b5 b6 t r
  | 0, _ => rfl
  | t + 1, r => by
      dsimp only [postFaultVec10_010]
      have hR : r + 4 + 1 = (r + 1) + 4 := by omega
      rw [hR, postFaultVec10_010_row_add_four b5 b6 t (r + 1), postFaultStep10_row_add_four t r]

theorem postFaultVec10_010_row_mod_four (b5 b6 : Bool) (t r : Nat) :
    postFaultVec10_010 b5 b6 t r = postFaultVec10_010 b5 b6 t (r % 4) := by
  have hStep : ∀ (q r0 : Nat), postFaultVec10_010 b5 b6 t (r0 + 4 * q) = postFaultVec10_010 b5 b6 t r0 := by
    intro q
    induction q with
    | zero => intro r0; rfl
    | succ q ih =>
        intro r0
        have hAdd : r0 + 4 * (q + 1) = (r0 + 4 * q) + 4 := by omega
        rw [hAdd, postFaultVec10_010_row_add_four b5 b6 t (r0 + 4 * q), ih r0]
  have hDecomp : r = r % 4 + 4 * (r / 4) := (Nat.mod_add_div r 4).symm
  conv => lhs; rw [hDecomp]
  exact hStep (r / 4) (r % 4)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem postFaultVec10_010_896_r0 (b5 b6 : Bool) :
    postFaultVec10_010 b5 b6 896 0 = postFaultVec10_010 b5 b6 0 0 := by
  cases b5 <;> cases b6 <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem postFaultVec10_010_896_r1 (b5 b6 : Bool) :
    postFaultVec10_010 b5 b6 896 1 = postFaultVec10_010 b5 b6 0 1 := by
  cases b5 <;> cases b6 <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem postFaultVec10_010_896_r2 (b5 b6 : Bool) :
    postFaultVec10_010 b5 b6 896 2 = postFaultVec10_010 b5 b6 0 2 := by
  cases b5 <;> cases b6 <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem postFaultVec10_010_896_r3 (b5 b6 : Bool) :
    postFaultVec10_010 b5 b6 896 3 = postFaultVec10_010 b5 b6 0 3 := by
  cases b5 <;> cases b6 <;> decide

theorem postFaultVec10_010_add_896 (b5 b6 : Bool) :
    ∀ (t r : Nat), postFaultVec10_010 b5 b6 (t + 896) r = postFaultVec10_010 b5 b6 t r
  | 0, r => by
      rw [postFaultVec10_010_row_mod_four b5 b6 896 r, postFaultVec10_010_row_mod_four b5 b6 0 r]
      have hRem : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
      rcases hRem with h0 | h1 | h2 | h3
      · rw [h0]; exact postFaultVec10_010_896_r0 b5 b6
      · rw [h1]; exact postFaultVec10_010_896_r1 b5 b6
      · rw [h2]; exact postFaultVec10_010_896_r2 b5 b6
      · rw [h3]; exact postFaultVec10_010_896_r3 b5 b6
  | t + 1, r => by
      have hL : (t + 1) + 896 = (t + 896) + 1 := by omega
      rw [hL, postFaultVec10_010_succ b5 b6 (t + 896) r, postFaultVec10_010_succ b5 b6 t r]
      rw [postFaultVec10_010_add_896 b5 b6 t (r + 1)]
      have h896 : t + 896 = (((t + 224) + 224) + 224) + 224 := by omega
      rw [h896]
      repeat rw [postFaultStep10_add_224]

theorem postFaultVec10_010_add_896_mul (b5 b6 : Bool) (t0 r : Nat) :
    ∀ (q : Nat), postFaultVec10_010 b5 b6 (t0 + 896 * q) r = postFaultVec10_010 b5 b6 t0 r
  | 0 => rfl
  | q + 1 => by
      have hAdd : t0 + 896 * (q + 1) = (t0 + 896 * q) + 896 := by omega
      rw [hAdd, postFaultVec10_010_add_896 b5 b6 (t0 + 896 * q) r, postFaultVec10_010_add_896_mul b5 b6 t0 r q]

theorem postFaultVec10_010_mod_896_four (b5 b6 : Bool) (t r : Nat) :
    postFaultVec10_010 b5 b6 t r = postFaultVec10_010 b5 b6 (t % 896) (r % 4) := by
  rw [postFaultVec10_010_row_mod_four b5 b6 t r]
  have hDecomp : t = t % 896 + 896 * (t / 896) := (Nat.mod_add_div t 896).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec10_010_add_896_mul b5 b6 (t % 896) (r % 4) (t / 896)

theorem reconLeft_eq_postFaultVec10_010_v6
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 6) r = (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) (t % 896) (r % 4)).v6 := by
  have hVec := postFaultVec10_010_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 hb4 t r hSum
  have hProj := congrArg PostFaultState10.v6 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec10_010_mod_896_four]

theorem reconLeft_eq_postFaultVec10_010_v7
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 7) r = (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) (t % 896) (r % 4)).v7 := by
  have hVec := postFaultVec10_010_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 hb4 t r hSum
  have hProj := congrArg PostFaultState10.v7 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec10_010_mod_896_four]

theorem reconLeft_eq_postFaultVec10_010_v8
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 8) r = (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) (t % 896) (r % 4)).v8 := by
  have hVec := postFaultVec10_010_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 hb4 t r hSum
  have hProj := congrArg PostFaultState10.v8 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec10_010_mod_896_four]

theorem reconLeft_eq_postFaultVec10_010_v9
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 9) r = (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) (t % 896) (r % 4)).v9 := by
  have hVec := postFaultVec10_010_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 hb4 t r hSum
  have hProj := congrArg PostFaultState10.v9 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec10_010_mod_896_four]

theorem reconLeft_eq_postFaultVec10_010_v10
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 10) r = (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) (t % 896) (r % 4)).v10 := by
  have hVec := postFaultVec10_010_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 hb4 t r hSum
  have hProj := congrArg PostFaultState10.v10 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec10_010_mod_896_four]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Theorem 43 (`0 sorry`) — Complete Exclusion of `k0 % 112 = 88` (`k0 % 448 ∈ {88, 200, 312, 424}`) at `M = 2 * k0 + 3` (`Δ_C = 3`)**:
    Every `k0` with `k0 % 112 = 88` is unconditionally refuted within stage `s ≤ 5` via `postFaultVec10_010`! -/
theorem branch_c_delta3_mod112_88_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod112 : k0 % 112 = 88) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM5 : (b (k0 + 5) && b (k0 + 6)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 5)
  rcases branch_c_delta3_mod112_72_88_forces_b2_b3_b4 b k0 (Or.inr hMod112) hSurv with ⟨hb2, hb3, hb4⟩
  have hs3_1 : (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) ((2 * k0) % 896) 0).v6 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 3).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 3 = (2 * k0) + 6 := by omega
    have hR : 3 + 1 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec10_010_v6 b k0 hEven hTri hz1 hb2 hb3 hb4 (2 * k0) 4 (by omega)] at h
    exact h
  have hs4_0 : (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) ((2 * k0) % 896) 0).v7 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 4).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 4 = (2 * k0) + 7 := by omega
    have hR : 4 + 0 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec10_010_v7 b k0 hEven hTri hz1 hb2 hb3 hb4 (2 * k0) 4 (by omega)] at h
    exact h
  have hs4_1 : (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) ((2 * k0 - 1) % 896) 1).v8 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 4).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 4 = (2 * k0 - 1) + 8 := by omega
    have hR : 4 + 1 = 5 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec10_010_v8 b k0 hEven hTri hz1 hb2 hb3 hb4 (2 * k0 - 1) 5 (by omega)] at h
    exact h
  have hs5_0 : (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) ((2 * k0 - 1) % 896) 1).v9 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 5).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 5 = (2 * k0 - 1) + 9 := by omega
    have hR : 5 + 0 = 5 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec10_010_v9 b k0 hEven hTri hz1 hb2 hb3 hb4 (2 * k0 - 1) 5 (by omega)] at h
    exact h
  have hs5_1 : (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) ((2 * k0 - 2) % 896) 2).v10 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 5).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 5 = (2 * k0 - 2) + 10 := by omega
    have hR : 5 + 1 = 6 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec10_010_v10 b k0 hEven hTri hz1 hb2 hb3 hb4 (2 * k0 - 2) 6 (by omega)] at h
    exact h
  have hMod448 : k0 % 448 = 88 ∨ k0 % 448 = 200 ∨ k0 % 448 = 312 ∨ k0 % 448 = 424 := by omega
  rcases hMod448 with h88 | h200 | h312 | h424
  · have ht0 : (2 * k0) % 896 = 176 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 175 := by omega
    rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1 hs5_0
    revert hs3_1 hs4_0 hs4_1 hs5_0 hGM5
    generalize b (k0 + 5) = b5; generalize b (k0 + 6) = b6
    cases b5 <;> cases b6 <;> decide
  · have ht0 : (2 * k0) % 896 = 400 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 399 := by omega
    rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1 hs5_0
    revert hs3_1 hs4_0 hs4_1 hs5_0 hGM5
    generalize b (k0 + 5) = b5; generalize b (k0 + 6) = b6
    cases b5 <;> cases b6 <;> decide
  · have ht0 : (2 * k0) % 896 = 624 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 623 := by omega
    have htm2 : (2 * k0 - 2) % 896 = 622 := by omega
    rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1 hs5_0; rw [htm2] at hs5_1
    revert hs3_1 hs4_0 hs4_1 hs5_0 hs5_1 hGM5
    generalize b (k0 + 5) = b5; generalize b (k0 + 6) = b6
    cases b5 <;> cases b6 <;> decide
  · have ht0 : (2 * k0) % 896 = 848 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 847 := by omega
    rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1 hs5_0
    revert hs3_1 hs4_0 hs4_1 hs5_0 hGM5
    generalize b (k0 + 5) = b5; generalize b (k0 + 6) = b6
    cases b5 <;> cases b6 <;> decide

/-- **Section 2 Proof-Mined Corollary 44 (`0 sorry`) — 52/56 Exclusion of Even `k0` (108/112 of All `k0`) at `Δ_C = 3` (`M = 2 * k0 + 3`)**:
    Combines `branch_c_delta3_mod112_51_of_56_exclusion` and `branch_c_delta3_mod112_88_exclusion`:
    every `k0` with `k0 % 112 ∉ {16, 32, 50, 72}` (52 out of 56 even residue classes mod 112) is
    unconditionally excluded within stage `s ≤ 5` at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod112_52_of_56_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (h16 : k0 % 112 ≠ 16) (h32 : k0 % 112 ≠ 32)
    (h50 : k0 % 112 ≠ 50) (h72 : k0 % 112 ≠ 72) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  by_cases h88 : k0 % 112 = 88
  · exact branch_c_delta3_mod112_88_exclusion b k0 h88
  · exact branch_c_delta3_mod112_51_of_56_exclusion b k0 h16 h32 h50 h72 h88

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Theorem 45 (`0 sorry`) — 3/4 Exclusion of `k0 % 112 = 72` (`k0 % 448 ∈ {72, 296, 408}`) at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod448_72_296_408_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod448 : k0 % 448 = 72 ∨ k0 % 448 = 296 ∨ k0 % 448 = 408) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM5 : (b (k0 + 5) && b (k0 + 6)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 5)
  rcases branch_c_delta3_mod112_72_88_forces_b2_b3_b4 b k0 (Or.inl (by omega)) hSurv with ⟨hb2, hb3, hb4⟩
  have hs3_1 : (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) ((2 * k0) % 896) 0).v6 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 3).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 3 = (2 * k0) + 6 := by omega
    have hR : 3 + 1 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec10_010_v6 b k0 hEven hTri hz1 hb2 hb3 hb4 (2 * k0) 4 (by omega)] at h
    exact h
  have hs4_0 : (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) ((2 * k0) % 896) 0).v7 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 4).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 4 = (2 * k0) + 7 := by omega
    have hR : 4 + 0 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec10_010_v7 b k0 hEven hTri hz1 hb2 hb3 hb4 (2 * k0) 4 (by omega)] at h
    exact h
  have hs4_1 : (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) ((2 * k0 - 1) % 896) 1).v8 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 4).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 4 = (2 * k0 - 1) + 8 := by omega
    have hR : 4 + 1 = 5 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec10_010_v8 b k0 hEven hTri hz1 hb2 hb3 hb4 (2 * k0 - 1) 5 (by omega)] at h
    exact h
  have hs5_0 : (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) ((2 * k0 - 1) % 896) 1).v9 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 5).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 5 = (2 * k0 - 1) + 9 := by omega
    have hR : 5 + 0 = 5 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec10_010_v9 b k0 hEven hTri hz1 hb2 hb3 hb4 (2 * k0 - 1) 5 (by omega)] at h
    exact h
  rcases hMod448 with h72 | h296 | h408
  · have ht0 : (2 * k0) % 896 = 144 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 143 := by omega
    rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1 hs5_0
    revert hs3_1 hs4_0 hs4_1 hs5_0 hGM5
    generalize b (k0 + 5) = b5; generalize b (k0 + 6) = b6
    cases b5 <;> cases b6 <;> decide
  · have ht0 : (2 * k0) % 896 = 592 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 591 := by omega
    rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1 hs5_0
    revert hs3_1 hs4_0 hs4_1 hs5_0 hGM5
    generalize b (k0 + 5) = b5; generalize b (k0 + 6) = b6
    cases b5 <;> cases b6 <;> decide
  · have ht0 : (2 * k0) % 896 = 816 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 815 := by omega
    rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1 hs5_0
    revert hs3_1 hs4_0 hs4_1 hs5_0 hGM5
    generalize b (k0 + 5) = b5; generalize b (k0 + 6) = b6
    cases b5 <;> cases b6 <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Section 2 Proof-Mined Lemma 46 (`0 sorry`) — Stage-3 Prefix Forcing `(b2, b3) = (false, false)` for `k0 % 112 ∈ {16, 32}` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod112_16_32_forces_b2_b3
    (b : Nat → Bool) (k0 : Nat)
    (hMod112 : k0 % 112 = 16 ∨ k0 % 112 = 32)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = false ∧ b (k0 + 3) = false := by
  have hSt3 := branch_c_delta3_stage3_necessity b k0 hSurv
  rcases hMod112 with h16 | h32
  · rw [h16] at hSt3; revert hSt3
    generalize b (k0 + 2) = b2; generalize b (k0 + 3) = b3
    cases b2 <;> cases b3 <;> decide
  · rw [h32] at hSt3; revert hSt3
    generalize b (k0 + 2) = b2; generalize b (k0 + 3) = b3
    cases b2 <;> cases b3 <;> decide

def postFaultInit9_00 (b4 b5 : Bool) : PostFaultState9 :=
  ⟨true, false, true, false, true, b4, !b4, xor b4 b5, true⟩

def postFaultVec9_00 (b4 b5 : Bool) : Nat → Nat → PostFaultState9
  | 0, _ => postFaultInit9_00 b4 b5
  | t + 1, r => postFaultStep9 t r (postFaultVec9_00 b4 b5 t (r + 1))

theorem postFaultVec9_00_succ (b4 b5 : Bool) (t r : Nat) :
    postFaultVec9_00 b4 b5 (t + 1) r = postFaultStep9 t r (postFaultVec9_00 b4 b5 t (r + 1)) := rfl

theorem reconLeft_at_row_2k0_add_4_9_00 (b : Nat → Bool) (k0 m : Nat)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = false) (hm : m ≤ 9) :
    reconLeft b m (2 * k0 + 4) =
      reconLeft (fun i =>
        if i = 0 then false
        else if i = 1 then false
        else if i = 2 then b (k0 + 4)
        else b (k0 + 5)) m 0 := by
  have hRow : 2 * k0 + 4 = 2 * (k0 + 2) + 0 := by omega
  rw [hRow, reconLeft_shift_even b (k0 + 2) m 0]
  apply reconLeft_cone_locality
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hb2]
  · by_cases hi1 : i = 1
    · subst hi1
      have hIdx : k0 + 2 + 1 = k0 + 3 := by omega
      simp [hIdx, hb3]
    · by_cases hi2 : i = 2
      · subst hi2
        have hIdx : k0 + 2 + 2 = k0 + 4 := by omega
        simp [hIdx]
      · have hi3 : i = 3 := by omega
        subst hi3
        have hIdx : k0 + 2 + 3 = k0 + 5 := by omega
        simp [hIdx]

theorem postFaultVec9_00_eq_reconLeft
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = false) :
    ∀ (t r : Nat), t + r = 2 * k0 + 4 →
      postFaultVec9_00 (b (k0 + 4)) (b (k0 + 5)) t r =
        ⟨reconLeft b (t + 1) r,
         reconLeft b (t + 2) r,
         reconLeft b (t + 3) r,
         reconLeft b (t + 4) r,
         reconLeft b (t + 5) r,
         reconLeft b (t + 6) r,
         reconLeft b (t + 7) r,
         reconLeft b (t + 8) r,
         reconLeft b (t + 9) r⟩
  | 0, r, hSum => by
      have hr : r = 2 * k0 + 4 := by omega
      subst hr
      simp only [Nat.zero_add]
      rw [reconLeft_at_row_2k0_add_4_9_00 b k0 1 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9_00 b k0 2 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9_00 b k0 3 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9_00 b k0 4 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9_00 b k0 5 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9_00 b k0 6 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9_00 b k0 7 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9_00 b k0 8 hb2 hb3 (by omega),
          reconLeft_at_row_2k0_add_4_9_00 b k0 9 hb2 hb3 (by omega)]
      unfold postFaultVec9_00 postFaultInit9_00
      cases (b (k0 + 4)) <;> cases (b (k0 + 5)) <;> decide
  | t + 1, r, hSum => by
      have hIH := postFaultVec9_00_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 t (r + 1) (by omega)
      dsimp only [postFaultVec9_00]
      rw [hIH, postFaultStep9_eq]
      dsimp only
      have hf0 : alternatingTriangleValue (t % 7) (r % 4) = reconLeft b t r := by
        rw [← alternatingTriangleValue_mod_seven_four t r]
        exact (hTri t r (by omega)).symm
      have hf1 : (!alternatingTriangleValue ((t + 1) % 7) (r % 4)) = reconLeft b (t + 1) r := by
        rw [← alternatingTriangleValue_mod_seven_four (t + 1) r]
        exact (fault_line_exact_complement_all_d b k0 hEven hTri hz1 (t + 1) (by omega) r (by omega)).symm
      rw [hf0, hf1]
      rw [← reconLeft_succ_succ b t r]
      rw [← reconLeft_succ_succ b (t + 1) r]
      rw [← reconLeft_succ_succ b (t + 2) r]
      rw [← reconLeft_succ_succ b (t + 3) r]
      rw [← reconLeft_succ_succ b (t + 4) r]
      rw [← reconLeft_succ_succ b (t + 5) r]
      rw [← reconLeft_succ_succ b (t + 6) r]
      rw [← reconLeft_succ_succ b (t + 7) r]
      rw [← reconLeft_succ_succ b (t + 8) r]

theorem postFaultVec9_00_row_add_four (b4 b5 : Bool) :
    ∀ (t r : Nat), postFaultVec9_00 b4 b5 t (r + 4) = postFaultVec9_00 b4 b5 t r
  | 0, _ => rfl
  | t + 1, r => by
      dsimp only [postFaultVec9_00]
      have hR : r + 4 + 1 = (r + 1) + 4 := by omega
      rw [hR, postFaultVec9_00_row_add_four b4 b5 t (r + 1), postFaultStep9_row_add_four t r]

theorem postFaultVec9_00_row_mod_four (b4 b5 : Bool) (t r : Nat) :
    postFaultVec9_00 b4 b5 t r = postFaultVec9_00 b4 b5 t (r % 4) := by
  have hStep : ∀ (q r0 : Nat), postFaultVec9_00 b4 b5 t (r0 + 4 * q) = postFaultVec9_00 b4 b5 t r0 := by
    intro q
    induction q with
    | zero => intro r0; rfl
    | succ q ih =>
        intro r0
        have hAdd : r0 + 4 * (q + 1) = (r0 + 4 * q) + 4 := by omega
        rw [hAdd, postFaultVec9_00_row_add_four b4 b5 t (r0 + 4 * q), ih r0]
  have hDecomp : r = r % 4 + 4 * (r / 4) := (Nat.mod_add_div r 4).symm
  conv => lhs; rw [hDecomp]
  exact hStep (r / 4) (r % 4)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem postFaultVec9_00_896_r0 (b4 b5 : Bool) :
    postFaultVec9_00 b4 b5 896 0 = postFaultVec9_00 b4 b5 0 0 := by
  cases b4 <;> cases b5 <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem postFaultVec9_00_896_r1 (b4 b5 : Bool) :
    postFaultVec9_00 b4 b5 896 1 = postFaultVec9_00 b4 b5 0 1 := by
  cases b4 <;> cases b5 <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem postFaultVec9_00_896_r2 (b4 b5 : Bool) :
    postFaultVec9_00 b4 b5 896 2 = postFaultVec9_00 b4 b5 0 2 := by
  cases b4 <;> cases b5 <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem postFaultVec9_00_896_r3 (b4 b5 : Bool) :
    postFaultVec9_00 b4 b5 896 3 = postFaultVec9_00 b4 b5 0 3 := by
  cases b4 <;> cases b5 <;> decide

theorem postFaultVec9_00_add_896 (b4 b5 : Bool) :
    ∀ (t r : Nat), postFaultVec9_00 b4 b5 (t + 896) r = postFaultVec9_00 b4 b5 t r
  | 0, r => by
      rw [postFaultVec9_00_row_mod_four b4 b5 896 r, postFaultVec9_00_row_mod_four b4 b5 0 r]
      have hRem : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
      rcases hRem with h0 | h1 | h2 | h3
      · rw [h0]; exact postFaultVec9_00_896_r0 b4 b5
      · rw [h1]; exact postFaultVec9_00_896_r1 b4 b5
      · rw [h2]; exact postFaultVec9_00_896_r2 b4 b5
      · rw [h3]; exact postFaultVec9_00_896_r3 b4 b5
  | t + 1, r => by
      have hL : (t + 1) + 896 = (t + 896) + 1 := by omega
      rw [hL, postFaultVec9_00_succ b4 b5 (t + 896) r, postFaultVec9_00_succ b4 b5 t r]
      rw [postFaultVec9_00_add_896 b4 b5 t (r + 1)]
      have h896 : t + 896 = (((t + 224) + 224) + 224) + 224 := by omega
      rw [h896]
      repeat rw [postFaultStep9_add_224]

theorem postFaultVec9_00_add_896_mul (b4 b5 : Bool) (t0 r : Nat) :
    ∀ (q : Nat), postFaultVec9_00 b4 b5 (t0 + 896 * q) r = postFaultVec9_00 b4 b5 t0 r
  | 0 => rfl
  | q + 1 => by
      have hAdd : t0 + 896 * (q + 1) = (t0 + 896 * q) + 896 := by omega
      rw [hAdd, postFaultVec9_00_add_896 b4 b5 (t0 + 896 * q) r, postFaultVec9_00_add_896_mul b4 b5 t0 r q]

theorem postFaultVec9_00_mod_896_four (b4 b5 : Bool) (t r : Nat) :
    postFaultVec9_00 b4 b5 t r = postFaultVec9_00 b4 b5 (t % 896) (r % 4) := by
  rw [postFaultVec9_00_row_mod_four b4 b5 t r]
  have hDecomp : t = t % 896 + 896 * (t / 896) := (Nat.mod_add_div t 896).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec9_00_add_896_mul b4 b5 (t % 896) (r % 4) (t / 896)

theorem reconLeft_eq_postFaultVec9_00_v6
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false) (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 6) r = (postFaultVec9_00 (b (k0 + 4)) (b (k0 + 5)) (t % 896) (r % 4)).v6 := by
  have hVec := postFaultVec9_00_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 t r hSum
  have hProj := congrArg PostFaultState9.v6 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec9_00_mod_896_four]

theorem reconLeft_eq_postFaultVec9_00_v7
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false) (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 7) r = (postFaultVec9_00 (b (k0 + 4)) (b (k0 + 5)) (t % 896) (r % 4)).v7 := by
  have hVec := postFaultVec9_00_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 t r hSum
  have hProj := congrArg PostFaultState9.v7 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec9_00_mod_896_four]

theorem reconLeft_eq_postFaultVec9_00_v8
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false) (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 8) r = (postFaultVec9_00 (b (k0 + 4)) (b (k0 + 5)) (t % 896) (r % 4)).v8 := by
  have hVec := postFaultVec9_00_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 t r hSum
  have hProj := congrArg PostFaultState9.v8 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec9_00_mod_896_four]

theorem reconLeft_eq_postFaultVec9_00_v9
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false) (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = false)
    (t r : Nat) (hSum : t + r = 2 * k0 + 4) :
    reconLeft b (t + 9) r = (postFaultVec9_00 (b (k0 + 4)) (b (k0 + 5)) (t % 896) (r % 4)).v9 := by
  have hVec := postFaultVec9_00_eq_reconLeft b k0 hEven hTri hz1 hb2 hb3 t r hSum
  have hProj := congrArg PostFaultState9.v9 hVec
  dsimp only at hProj
  rw [← hProj, postFaultVec9_00_mod_896_four]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Theorem 47 (`0 sorry`) — Exclusion of `k0 % 448 ∈ {16, 352, 32, 144}` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod448_16_352_32_144_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod448 : k0 % 448 = 16 ∨ k0 % 448 = 352 ∨ k0 % 448 = 32 ∨ k0 % 448 = 144) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM4 : (b (k0 + 4) && b (k0 + 5)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 4)
  rcases branch_c_delta3_mod112_16_32_forces_b2_b3 b k0 (by omega) hSurv with ⟨hb2, hb3⟩
  have hs3_1 : (postFaultVec9_00 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0) % 896) 0).v6 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 3).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 3 = (2 * k0) + 6 := by omega
    have hR : 3 + 1 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_00_v6 b k0 hEven hTri hz1 hb2 hb3 (2 * k0) 4 (by omega)] at h
    exact h
  have hs4_0 : (postFaultVec9_00 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0) % 896) 0).v7 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 4).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 4 = (2 * k0) + 7 := by omega
    have hR : 4 + 0 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_00_v7 b k0 hEven hTri hz1 hb2 hb3 (2 * k0) 4 (by omega)] at h
    exact h
  have hs4_1 : (postFaultVec9_00 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0 - 1) % 896) 1).v8 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 4).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 4 = (2 * k0 - 1) + 8 := by omega
    have hR : 4 + 1 = 5 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_00_v8 b k0 hEven hTri hz1 hb2 hb3 (2 * k0 - 1) 5 (by omega)] at h
    exact h
  have hs5_0 : (postFaultVec9_00 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0 - 1) % 896) 1).v9 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 5).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 5 = (2 * k0 - 1) + 9 := by omega
    have hR : 5 + 0 = 5 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_00_v9 b k0 hEven hTri hz1 hb2 hb3 (2 * k0 - 1) 5 (by omega)] at h
    exact h
  rcases hMod448 with h16 | h352 | h32 | h144
  · have ht0 : (2 * k0) % 896 = 32 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 31 := by omega
    rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1 hs5_0
    revert hs3_1 hs4_0 hs4_1 hs5_0 hGM4
    generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
    cases b4 <;> cases b5 <;> decide
  · have ht0 : (2 * k0) % 896 = 704 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 703 := by omega
    rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1 hs5_0
    revert hs3_1 hs4_0 hs4_1 hs5_0 hGM4
    generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
    cases b4 <;> cases b5 <;> decide
  · have ht0 : (2 * k0) % 896 = 64 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 63 := by omega
    rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1 hs5_0
    revert hs3_1 hs4_0 hs4_1 hs5_0 hGM4
    generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
    cases b4 <;> cases b5 <;> decide
  · have ht0 : (2 * k0) % 896 = 288 := by omega
    have htm1 : (2 * k0 - 1) % 896 = 287 := by omega
    rw [ht0] at hs3_1 hs4_0; rw [htm1] at hs4_1 hs5_0
    revert hs3_1 hs4_0 hs4_1 hs5_0 hGM4
    generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
    cases b4 <;> cases b5 <;> decide

/-- **Section 2 Proof-Mined Theorem 48 (`0 sorry`) — 217/224 Exclusion of Even `k0` (441/448 = 98.44% of All `k0`) at `Δ_C = 3` (`M = 2 * k0 + 3`)**:
    Every `k0 : Nat` with `k0 % 448 ∉ {128, 162, 184, 240, 256, 368, 386}` is unconditionally
    excluded within stage `s ≤ 5` at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod448_217_of_224_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (h128 : k0 % 448 ≠ 128) (h162 : k0 % 448 ≠ 162) (h184 : k0 % 448 ≠ 184)
    (h240 : k0 % 448 ≠ 240) (h256 : k0 % 448 ≠ 256) (h368 : k0 % 448 ≠ 368)
    (h386 : k0 % 448 ≠ 386) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  by_cases h16 : k0 % 112 = 16
  · have hm : k0 % 448 = 16 ∨ k0 % 448 = 352 := by omega
    rcases hm with h | h
    · exact branch_c_delta3_mod448_16_352_32_144_exclusion b k0 (Or.inl h) hSurv
    · exact branch_c_delta3_mod448_16_352_32_144_exclusion b k0 (Or.inr (Or.inl h)) hSurv
  · by_cases h32 : k0 % 112 = 32
    · have hm : k0 % 448 = 32 ∨ k0 % 448 = 144 := by omega
      rcases hm with h | h
      · exact branch_c_delta3_mod448_16_352_32_144_exclusion b k0 (Or.inr (Or.inr (Or.inl h))) hSurv
      · exact branch_c_delta3_mod448_16_352_32_144_exclusion b k0 (Or.inr (Or.inr (Or.inr h))) hSurv
    · by_cases h50 : k0 % 112 = 50
      · have hm : k0 % 224 = 50 := by omega
        exact branch_c_delta3_mod224_50_exclusion b k0 hm hSurv
      · by_cases h72 : k0 % 112 = 72
        · have hm : k0 % 448 = 72 ∨ k0 % 448 = 296 ∨ k0 % 448 = 408 := by omega
          exact branch_c_delta3_mod448_72_296_408_exclusion b k0 hm hSurv
        · exact branch_c_delta3_mod112_52_of_56_exclusion b k0 h16 h32 h50 h72 hSurv

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Lemma 49 (`0 sorry`) — Stage-5 Bit Forcing `(b4, b5) = (true, false)` for `k0 % 448 ∈ {240, 368}` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod448_240_368_forces_b4_b5
    (b : Nat → Bool) (k0 : Nat)
    (hMod448 : k0 % 448 = 240 ∨ k0 % 448 = 368)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = false ∧ b (k0 + 3) = false ∧ b (k0 + 4) = true ∧ b (k0 + 5) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM4 : (b (k0 + 4) && b (k0 + 5)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 4)
  rcases branch_c_delta3_mod112_16_32_forces_b2_b3 b k0 (by omega) hSurv with ⟨hb2, hb3⟩
  have hs3_1 : (postFaultVec9_00 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0) % 896) 0).v6 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 3).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 3 = (2 * k0) + 6 := by omega
    have hR : 3 + 1 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_00_v6 b k0 hEven hTri hz1 hb2 hb3 (2 * k0) 4 (by omega)] at h
    exact h
  have hs4_1 : (postFaultVec9_00 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0 - 1) % 896) 1).v8 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 4).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 4 = (2 * k0 - 1) + 8 := by omega
    have hR : 4 + 1 = 5 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_00_v8 b k0 hEven hTri hz1 hb2 hb3 (2 * k0 - 1) 5 (by omega)] at h
    exact h
  have hb45 : b (k0 + 4) = true ∧ b (k0 + 5) = false := by
    rcases hMod448 with h240 | h368
    · have ht0 : (2 * k0) % 896 = 480 := by omega
      have htm1 : (2 * k0 - 1) % 896 = 479 := by omega
      rw [ht0] at hs3_1; rw [htm1] at hs4_1
      revert hs3_1 hs4_1 hGM4
      generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
      cases b4 <;> cases b5 <;> decide
    · have ht0 : (2 * k0) % 896 = 736 := by omega
      have htm1 : (2 * k0 - 1) % 896 = 735 := by omega
      rw [ht0] at hs3_1; rw [htm1] at hs4_1
      revert hs3_1 hs4_1 hGM4
      generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
      cases b4 <;> cases b5 <;> decide
  exact ⟨hb2, hb3, hb45.1, hb45.2⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Lemma 50 (`0 sorry`) — Stage-5 Bit Forcing `(b4, b5) = (false, false)` for `k0 % 448 ∈ {128, 256}` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod448_128_256_forces_b4_b5
    (b : Nat → Bool) (k0 : Nat)
    (hMod448 : k0 % 448 = 128 ∨ k0 % 448 = 256)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = false ∧ b (k0 + 3) = false ∧ b (k0 + 4) = false ∧ b (k0 + 5) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM4 : (b (k0 + 4) && b (k0 + 5)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 4)
  rcases branch_c_delta3_mod112_16_32_forces_b2_b3 b k0 (by omega) hSurv with ⟨hb2, hb3⟩
  have hs3_1 : (postFaultVec9_00 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0) % 896) 0).v6 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 3).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 3 = (2 * k0) + 6 := by omega
    have hR : 3 + 1 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_00_v6 b k0 hEven hTri hz1 hb2 hb3 (2 * k0) 4 (by omega)] at h
    exact h
  have hs4_1 : (postFaultVec9_00 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0 - 1) % 896) 1).v8 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 4).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 4 = (2 * k0 - 1) + 8 := by omega
    have hR : 4 + 1 = 5 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_00_v8 b k0 hEven hTri hz1 hb2 hb3 (2 * k0 - 1) 5 (by omega)] at h
    exact h
  have hb45 : b (k0 + 4) = false ∧ b (k0 + 5) = false := by
    rcases hMod448 with h128 | h256
    · have ht0 : (2 * k0) % 896 = 256 := by omega
      have htm1 : (2 * k0 - 1) % 896 = 255 := by omega
      rw [ht0] at hs3_1; rw [htm1] at hs4_1
      revert hs3_1 hs4_1 hGM4
      generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
      cases b4 <;> cases b5 <;> decide
    · have ht0 : (2 * k0) % 896 = 512 := by omega
      have htm1 : (2 * k0 - 1) % 896 = 511 := by omega
      rw [ht0] at hs3_1; rw [htm1] at hs4_1
      revert hs3_1 hs4_1 hGM4
      generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
      cases b4 <;> cases b5 <;> decide
  exact ⟨hb2, hb3, hb45.1, hb45.2⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Lemma 51 (`0 sorry`) — Stage-5 Bit Forcing `(b4, b5) = (true, false)` for `k0 % 224 = 162` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod224_162_forces_b4_b5
    (b : Nat → Bool) (k0 : Nat)
    (hMod224 : k0 % 224 = 162)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = true ∧ b (k0 + 3) = false ∧ b (k0 + 4) = true ∧ b (k0 + 5) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM4 : (b (k0 + 4) && b (k0 + 5)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 4)
  rcases branch_c_delta3_mod112_50_forces_b2_b3 b k0 (by omega) hSurv with ⟨hb2, hb3⟩
  have hs3_1 : (postFaultVec9 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0) % 896) 0).v6 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 3).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 3 = (2 * k0) + 6 := by omega
    have hR : 3 + 1 = 4 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_v6 b k0 hEven hTri hz1 hb2 hb3 (2 * k0) 4 (by omega)] at h
    exact h
  have hs4_1 : (postFaultVec9 (b (k0 + 4)) (b (k0 + 5)) ((2 * k0 - 1) % 896) 1).v8 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 4).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 4 = (2 * k0 - 1) + 8 := by omega
    have hR : 4 + 1 = 5 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec9_v8 b k0 hEven hTri hz1 hb2 hb3 (2 * k0 - 1) 5 (by omega)] at h
    exact h
  have hb45 : b (k0 + 4) = true ∧ b (k0 + 5) = false := by
    have hMod448 : k0 % 448 = 162 ∨ k0 % 448 = 386 := by omega
    rcases hMod448 with h162 | h386
    · have ht0 : (2 * k0) % 896 = 324 := by omega
      have htm1 : (2 * k0 - 1) % 896 = 323 := by omega
      rw [ht0] at hs3_1; rw [htm1] at hs4_1
      revert hs3_1 hs4_1 hGM4
      generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
      cases b4 <;> cases b5 <;> decide
    · have ht0 : (2 * k0) % 896 = 772 := by omega
      have htm1 : (2 * k0 - 1) % 896 = 771 := by omega
      rw [ht0] at hs3_1; rw [htm1] at hs4_1
      revert hs3_1 hs4_1 hGM4
      generalize b (k0 + 4) = b4; generalize b (k0 + 5) = b5
      cases b4 <;> cases b5 <;> decide
  exact ⟨hb2, hb3, hb45.1, hb45.2⟩

/-- 11-diagonal post-fault state tracking `d + r = 2 * k0 + 5 .. 2 * k0 + 15`. -/
structure PostFaultState11 where
  v1 : Bool
  v2 : Bool
  v3 : Bool
  v4 : Bool
  v5 : Bool
  v6 : Bool
  v7 : Bool
  v8 : Bool
  v9 : Bool
  v10 : Bool
  v11 : Bool
  deriving DecidableEq, Repr

def postFaultInit11 (b2 b4 b6 : Bool) : PostFaultState11 :=
  ⟨true, b2, !b2, false, !b2, xor b2 b4, b2 || (!b4), b4, true, xor b4 b6, (!b4) && (!b6)⟩

def postFaultStep11 (t : Nat) (s : PostFaultState11) : PostFaultState11 :=
  match s with
  | ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ =>
    let r4 := 3 - (t % 4)
    let f0 := fastAltTri (t % 7) r4
    let f1 := !(fastAltTri ((t + 1) % 7) r4)
    strictBool (recoverLeftBit f1 f0 v1) fun n1 =>
    strictBool (recoverLeftBit n1 f1 v2) fun n2 =>
    strictBool (recoverLeftBit n2 n1 v3) fun n3 =>
    strictBool (recoverLeftBit n3 n2 v4) fun n4 =>
    strictBool (recoverLeftBit n4 n3 v5) fun n5 =>
    strictBool (recoverLeftBit n5 n4 v6) fun n6 =>
    strictBool (recoverLeftBit n6 n5 v7) fun n7 =>
    strictBool (recoverLeftBit n7 n6 v8) fun n8 =>
    strictBool (recoverLeftBit n8 n7 v9) fun n9 =>
    strictBool (recoverLeftBit n9 n8 v10) fun n10 =>
    strictBool (recoverLeftBit n10 n9 v11) fun n11 =>
    ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩

theorem postFaultStep11_eq (t : Nat) (s : PostFaultState11) :
    postFaultStep11 t s =
      let r4 := 3 - (t % 4)
      let f0 := alternatingTriangleValue (t % 7) r4
      let f1 := !(alternatingTriangleValue ((t + 1) % 7) r4)
      let n1 := recoverLeftBit f1 f0 s.v1
      let n2 := recoverLeftBit n1 f1 s.v2
      let n3 := recoverLeftBit n2 n1 s.v3
      let n4 := recoverLeftBit n3 n2 s.v4
      let n5 := recoverLeftBit n4 n3 s.v5
      let n6 := recoverLeftBit n5 n4 s.v6
      let n7 := recoverLeftBit n6 n5 s.v7
      let n8 := recoverLeftBit n7 n6 s.v8
      let n9 := recoverLeftBit n8 n7 s.v9
      let n10 := recoverLeftBit n9 n8 s.v10
      let n11 := recoverLeftBit n10 n9 s.v11
      ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := by
  rcases s with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩
  unfold postFaultStep11
  dsimp only
  repeat rw [strictBool_eq]
  rw [fastAltTri_eq (t % 7) (3 - (t % 4)) (by omega) (by omega),
      fastAltTri_eq ((t + 1) % 7) (3 - (t % 4)) (by omega) (by omega)]

def postFaultVec11 (b2 b4 b6 : Bool) : Nat → PostFaultState11
  | 0 => postFaultInit11 b2 b4 b6
  | t + 1 => postFaultStep11 t (postFaultVec11 b2 b4 b6 t)

theorem postFaultVec11_succ (b2 b4 b6 : Bool) (t : Nat) :
    postFaultVec11 b2 b4 b6 (t + 1) = postFaultStep11 t (postFaultVec11 b2 b4 b6 t) := rfl

theorem reconLeft_at_row_2k0_add_4_11 (b : Nat → Bool) (k0 m : Nat)
    (hb3 : b (k0 + 3) = false) (hb5 : b (k0 + 5) = false) (hm : m ≤ 11) :
    reconLeft b m (2 * k0 + 4) =
      reconLeft (fun i =>
        if i = 0 then b (k0 + 2)
        else if i = 1 then false
        else if i = 2 then b (k0 + 4)
        else if i = 3 then false
        else b (k0 + 6)) m 0 := by
  have hRow : 2 * k0 + 4 = 2 * (k0 + 2) + 0 := by omega
  rw [hRow, reconLeft_shift_even b (k0 + 2) m 0]
  apply reconLeft_cone_locality
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp
  · by_cases hi1 : i = 1
    · subst hi1
      have hIdx : k0 + 2 + 1 = k0 + 3 := by omega
      simp [hIdx, hb3]
    · by_cases hi2 : i = 2
      · subst hi2
        have hIdx : k0 + 2 + 2 = k0 + 4 := by omega
        simp [hIdx]
      · by_cases hi3 : i = 3
        · subst hi3
          have hIdx : k0 + 2 + 3 = k0 + 5 := by omega
          simp [hIdx, hb5]
        · have hi4 : i = 4 := by omega
          subst hi4
          have hIdx : k0 + 2 + 4 = k0 + 6 := by omega
          simp [hIdx]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Theorem 52 (`0 sorry`) — Universal `r`-Free 11-Diagonal Post-Fault Transducer Equivalence**: -/
theorem postFaultVec11_eq_reconLeft
    (b : Nat → Bool) (k0 : Nat)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hb3 : b (k0 + 3) = false) (hb5 : b (k0 + 5) = false) :
    ∀ (t r : Nat), t + r = 2 * k0 + 4 →
      postFaultVec11 (b (k0 + 2)) (b (k0 + 4)) (b (k0 + 6)) t =
        ⟨reconLeft b (t + 1) r,
         reconLeft b (t + 2) r,
         reconLeft b (t + 3) r,
         reconLeft b (t + 4) r,
         reconLeft b (t + 5) r,
         reconLeft b (t + 6) r,
         reconLeft b (t + 7) r,
         reconLeft b (t + 8) r,
         reconLeft b (t + 9) r,
         reconLeft b (t + 10) r,
         reconLeft b (t + 11) r⟩
  | 0, r, hSum => by
      have hr : r = 2 * k0 + 4 := by omega
      subst hr
      simp only [Nat.zero_add]
      rw [reconLeft_at_row_2k0_add_4_11 b k0 1 hb3 hb5 (by omega),
          reconLeft_at_row_2k0_add_4_11 b k0 2 hb3 hb5 (by omega),
          reconLeft_at_row_2k0_add_4_11 b k0 3 hb3 hb5 (by omega),
          reconLeft_at_row_2k0_add_4_11 b k0 4 hb3 hb5 (by omega),
          reconLeft_at_row_2k0_add_4_11 b k0 5 hb3 hb5 (by omega),
          reconLeft_at_row_2k0_add_4_11 b k0 6 hb3 hb5 (by omega),
          reconLeft_at_row_2k0_add_4_11 b k0 7 hb3 hb5 (by omega),
          reconLeft_at_row_2k0_add_4_11 b k0 8 hb3 hb5 (by omega),
          reconLeft_at_row_2k0_add_4_11 b k0 9 hb3 hb5 (by omega),
          reconLeft_at_row_2k0_add_4_11 b k0 10 hb3 hb5 (by omega),
          reconLeft_at_row_2k0_add_4_11 b k0 11 hb3 hb5 (by omega)]
      unfold postFaultVec11 postFaultInit11
      cases (b (k0 + 2)) <;> cases (b (k0 + 4)) <;> cases (b (k0 + 6)) <;> decide
  | t + 1, r, hSum => by
      have hIH := postFaultVec11_eq_reconLeft b k0 hEven hTri hz1 hb3 hb5 t (r + 1) (by omega)
      dsimp only [postFaultVec11]
      rw [hIH, postFaultStep11_eq]
      dsimp only
      have hr4 : 3 - (t % 4) = r % 4 := by omega
      have hf0 : alternatingTriangleValue (t % 7) (3 - (t % 4)) = reconLeft b t r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four t r]
        exact (hTri t r (by omega)).symm
      have hf1 : (!alternatingTriangleValue ((t + 1) % 7) (3 - (t % 4))) = reconLeft b (t + 1) r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four (t + 1) r]
        exact (fault_line_exact_complement_all_d b k0 hEven hTri hz1 (t + 1) (by omega) r (by omega)).symm
      rw [hf0, hf1]
      rw [← reconLeft_succ_succ b t r]
      rw [← reconLeft_succ_succ b (t + 1) r]
      rw [← reconLeft_succ_succ b (t + 2) r]
      rw [← reconLeft_succ_succ b (t + 3) r]
      rw [← reconLeft_succ_succ b (t + 4) r]
      rw [← reconLeft_succ_succ b (t + 5) r]
      rw [← reconLeft_succ_succ b (t + 6) r]
      rw [← reconLeft_succ_succ b (t + 7) r]
      rw [← reconLeft_succ_succ b (t + 8) r]
      rw [← reconLeft_succ_succ b (t + 9) r]
      rw [← reconLeft_succ_succ b (t + 10) r]

theorem postFaultStep11_add_28 (t : Nat) (s : PostFaultState11) :
    postFaultStep11 (t + 28) s = postFaultStep11 t s := by
  rw [postFaultStep11_eq, postFaultStep11_eq]
  have h0 : (t + 28) % 7 = t % 7 := by omega
  have h1 : (t + 28 + 1) % 7 = (t + 1) % 7 := by omega
  have h4 : (t + 28) % 4 = t % 4 := by omega
  rw [h0, h1, h4]

theorem postFaultStep11_add_224 (t : Nat) (s : PostFaultState11) :
    postFaultStep11 (t + 224) s = postFaultStep11 t s := by
  have h224 : t + 224 = (((((((t + 28) + 28) + 28) + 28) + 28) + 28) + 28) + 28 := by omega
  rw [h224]
  repeat rw [postFaultStep11_add_28]

theorem postFaultStep11_add_896 (t : Nat) (s : PostFaultState11) :
    postFaultStep11 (t + 896) s = postFaultStep11 t s := by
  have h896 : t + 896 = (((t + 224) + 224) + 224) + 224 := by omega
  rw [h896]
  repeat rw [postFaultStep11_add_224]

theorem postFaultStep11_add_1792 (t : Nat) (s : PostFaultState11) :
    postFaultStep11 (t + 1792) s = postFaultStep11 t s := by
  have h1792 : t + 1792 = (t + 896) + 896 := by omega
  rw [h1792]
  repeat rw [postFaultStep11_add_896]

theorem postFaultVec11_add_period (b2 b4 b6 : Bool) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState11), postFaultStep11 (t + P) s = postFaultStep11 t s)
    (hBase : postFaultVec11 b2 b4 b6 P = postFaultVec11 b2 b4 b6 0) :
    ∀ (t : Nat), postFaultVec11 b2 b4 b6 (t + P) = postFaultVec11 b2 b4 b6 t
  | 0 => by
      rw [Nat.zero_add]
      exact hBase
  | t + 1 => by
      have hL : (t + 1) + P = (t + P) + 1 := by omega
      rw [hL, postFaultVec11_succ b2 b4 b6 (t + P), postFaultVec11_succ b2 b4 b6 t]
      rw [postFaultVec11_add_period b2 b4 b6 P hStep hBase t, hStep t]

theorem postFaultVec11_add_period_mul (b2 b4 b6 : Bool) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState11), postFaultStep11 (t + P) s = postFaultStep11 t s)
    (hBase : postFaultVec11 b2 b4 b6 P = postFaultVec11 b2 b4 b6 0) (t0 : Nat) :
    ∀ (q : Nat), postFaultVec11 b2 b4 b6 (t0 + P * q) = postFaultVec11 b2 b4 b6 t0
  | 0 => rfl
  | q + 1 => by
      have hAdd : t0 + P * (q + 1) = (t0 + P * q) + P := by
        rw [Nat.mul_succ, Nat.add_assoc]
      rw [hAdd, postFaultVec11_add_period b2 b4 b6 P hStep hBase (t0 + P * q),
          postFaultVec11_add_period_mul b2 b4 b6 P hStep hBase t0 q]

theorem postFaultVec11_mod_period (b2 b4 b6 : Bool) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState11), postFaultStep11 (t + P) s = postFaultStep11 t s)
    (hBase : postFaultVec11 b2 b4 b6 P = postFaultVec11 b2 b4 b6 0) (t : Nat) :
    postFaultVec11 b2 b4 b6 t = postFaultVec11 b2 b4 b6 (t % P) := by
  have hDecomp : t = t % P + P * (t / P) := (Nat.mod_add_div t P).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec11_add_period_mul b2 b4 b6 P hStep hBase (t % P) (t / P)

-- (A) Period 896 for `(false, false, true, false, b6)` (`k0 % 448 ∈ {240, 368}`)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem postFaultVec11_0010_base (b6 : Bool) :
    postFaultVec11 false true b6 896 = postFaultVec11 false true b6 0 := by
  cases b6 <;> decide

theorem postFaultVec11_0010_add_896 (b6 : Bool) (t : Nat) :
    postFaultVec11 false true b6 (t + 896) = postFaultVec11 false true b6 t :=
  postFaultVec11_add_period false true b6 896 postFaultStep11_add_896 (postFaultVec11_0010_base b6) t

theorem postFaultVec11_0010_mod_896 (b6 : Bool) (t : Nat) :
    postFaultVec11 false true b6 t = postFaultVec11 false true b6 (t % 896) :=
  postFaultVec11_mod_period false true b6 896 postFaultStep11_add_896 (postFaultVec11_0010_base b6) t

-- (B) Period 1792 for `(false, false, false, false, b6)` (`k0 % 448 = 128`)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem postFaultVec11_0000_base (b6 : Bool) :
    postFaultVec11 false false b6 1792 = postFaultVec11 false false b6 0 := by
  cases b6 <;> decide

theorem postFaultVec11_0000_add_1792 (b6 : Bool) (t : Nat) :
    postFaultVec11 false false b6 (t + 1792) = postFaultVec11 false false b6 t :=
  postFaultVec11_add_period false false b6 1792 postFaultStep11_add_1792 (postFaultVec11_0000_base b6) t

theorem postFaultVec11_0000_mod_1792 (b6 : Bool) (t : Nat) :
    postFaultVec11 false false b6 t = postFaultVec11 false false b6 (t % 1792) :=
  postFaultVec11_mod_period false false b6 1792 postFaultStep11_add_1792 (postFaultVec11_0000_base b6) t

-- (C) Period 1792 for `(true, false, true, false, b6)` (`k0 % 448 = 162`)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem postFaultVec11_1010_base (b6 : Bool) :
    postFaultVec11 true true b6 1792 = postFaultVec11 true true b6 0 := by
  cases b6 <;> decide

theorem postFaultVec11_1010_add_1792 (b6 : Bool) (t : Nat) :
    postFaultVec11 true true b6 (t + 1792) = postFaultVec11 true true b6 t :=
  postFaultVec11_add_period true true b6 1792 postFaultStep11_add_1792 (postFaultVec11_1010_base b6) t

theorem postFaultVec11_1010_mod_1792 (b6 : Bool) (t : Nat) :
    postFaultVec11 true true b6 t = postFaultVec11 true true b6 (t % 1792) :=
  postFaultVec11_mod_period true true b6 1792 postFaultStep11_add_1792 (postFaultVec11_1010_base b6) t

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Theorem 53 (`0 sorry`) — Stage-6 Exclusion of `k0 % 448 ∈ {240, 368}` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod448_240_368_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod448 : k0 % 448 = 240 ∨ k0 % 448 = 368) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod448_240_368_forces_b4_b5 b k0 hMod448 hSurv with ⟨hb2, hb3, hb4, hb5⟩
  have hVec := postFaultVec11_eq_reconLeft b k0 hEven hTri hz1 hb3 hb5 (2 * k0 - 2) 6 (by omega)
  rw [hb2, hb4, postFaultVec11_0010_mod_896 (b (k0 + 6)) (2 * k0 - 2)] at hVec
  have hs5_1 : (postFaultVec11 false true (b (k0 + 6)) ((2 * k0 - 2) % 896)).v10 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 5).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 5 = (2 * k0 - 2) + 10 := by omega
    have hR : 5 + 1 = 6 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState11.v10 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hs6_0 : (postFaultVec11 false true (b (k0 + 6)) ((2 * k0 - 2) % 896)).v11 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 6).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 6 = (2 * k0 - 2) + 11 := by omega
    have hR : 6 + 0 = 6 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState11.v11 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  rcases hMod448 with h240 | h368
  · have htm2 : (2 * k0 - 2) % 896 = 478 := by omega
    rw [htm2] at hs5_1 hs6_0; revert hs5_1 hs6_0
    generalize b (k0 + 6) = b6; cases b6 <;> decide
  · have htm2 : (2 * k0 - 2) % 896 = 734 := by omega
    rw [htm2] at hs5_1 hs6_0; revert hs5_1 hs6_0
    generalize b (k0 + 6) = b6; cases b6 <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Theorem 54 (`0 sorry`) — Stage-6 Exclusion of `k0 % 448 = 128` (`k0 % 896 ∈ {128, 576}`) at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod448_128_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod448 : k0 % 448 = 128) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod448_128_256_forces_b4_b5 b k0 (Or.inl hMod448) hSurv with ⟨hb2, hb3, hb4, hb5⟩
  have hVec := postFaultVec11_eq_reconLeft b k0 hEven hTri hz1 hb3 hb5 (2 * k0 - 2) 6 (by omega)
  rw [hb2, hb4, postFaultVec11_0000_mod_1792 (b (k0 + 6)) (2 * k0 - 2)] at hVec
  have hs5_1 : (postFaultVec11 false false (b (k0 + 6)) ((2 * k0 - 2) % 1792)).v10 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 5).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 5 = (2 * k0 - 2) + 10 := by omega
    have hR : 5 + 1 = 6 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState11.v10 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hs6_0 : (postFaultVec11 false false (b (k0 + 6)) ((2 * k0 - 2) % 1792)).v11 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 6).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 6 = (2 * k0 - 2) + 11 := by omega
    have hR : 6 + 0 = 6 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState11.v11 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hMod896 : k0 % 896 = 128 ∨ k0 % 896 = 576 := by omega
  rcases hMod896 with h128 | h576
  · have htm2 : (2 * k0 - 2) % 1792 = 254 := by omega
    rw [htm2] at hs5_1 hs6_0; revert hs5_1 hs6_0
    generalize b (k0 + 6) = b6; cases b6 <;> decide
  · have htm2 : (2 * k0 - 2) % 1792 = 1150 := by omega
    rw [htm2] at hs5_1 hs6_0; revert hs5_1 hs6_0
    generalize b (k0 + 6) = b6; cases b6 <;> decide

/-- **Section 2 Proof-Mined Theorem 55 (`0 sorry`) — Complete 100% Exclusion of `k0 % 112 = 16` (`k0 % 448 ∈ {16, 128, 240, 352}`) at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod112_16_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod112 : k0 % 112 = 16) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hMod448 : k0 % 448 = 16 ∨ k0 % 448 = 128 ∨ k0 % 448 = 240 ∨ k0 % 448 = 352 := by omega
  rcases hMod448 with h16 | h128 | h240 | h352
  · exact branch_c_delta3_mod448_16_352_32_144_exclusion b k0 (Or.inl h16) hSurv
  · exact branch_c_delta3_mod448_128_exclusion b k0 h128 hSurv
  · exact branch_c_delta3_mod448_240_368_exclusion b k0 (Or.inl h240) hSurv
  · exact branch_c_delta3_mod448_16_352_32_144_exclusion b k0 (Or.inr (Or.inl h352)) hSurv

/-- **Section 2 Proof-Mined Corollary 56 (`0 sorry`) — 53/56 Exclusion of Even `k0` (109/112 of All `k0`) at `Δ_C = 3` (`M = 2 * k0 + 3`)**:
    Every `k0` with `k0 % 112 ∉ {32, 50, 72}` (53 out of 56 even residue classes mod 112) is
    unconditionally excluded within stage `s ≤ 6` at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod112_53_of_56_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (h32 : k0 % 112 ≠ 32) (h50 : k0 % 112 ≠ 50) (h72 : k0 % 112 ≠ 72) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  by_cases h16 : k0 % 112 = 16
  · exact branch_c_delta3_mod112_16_exclusion b k0 h16
  · exact branch_c_delta3_mod112_52_of_56_exclusion b k0 h16 h32 h50 h72

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Theorem 57 (`0 sorry`) — Stage-6 Exclusion of `k0 % 448 = 162` (`k0 % 896 ∈ {162, 610}`) at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod448_162_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod448 : k0 % 448 = 162) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod224_162_forces_b4_b5 b k0 (by omega) hSurv with ⟨hb2, hb3, hb4, hb5⟩
  have hVec := postFaultVec11_eq_reconLeft b k0 hEven hTri hz1 hb3 hb5 (2 * k0 - 2) 6 (by omega)
  rw [hb2, hb4, postFaultVec11_1010_mod_1792 (b (k0 + 6)) (2 * k0 - 2)] at hVec
  have hs5_1 : (postFaultVec11 true true (b (k0 + 6)) ((2 * k0 - 2) % 1792)).v10 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 5).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 5 = (2 * k0 - 2) + 10 := by omega
    have hR : 5 + 1 = 6 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState11.v10 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hs6_0 : (postFaultVec11 true true (b (k0 + 6)) ((2 * k0 - 2) % 1792)).v11 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 6).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 6 = (2 * k0 - 2) + 11 := by omega
    have hR : 6 + 0 = 6 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState11.v11 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hMod896 : k0 % 896 = 162 ∨ k0 % 896 = 610 := by omega
  rcases hMod896 with h162 | h610
  · have htm2 : (2 * k0 - 2) % 1792 = 322 := by omega
    rw [htm2] at hs5_1 hs6_0; revert hs5_1 hs6_0
    generalize b (k0 + 6) = b6; cases b6 <;> decide
  · have htm2 : (2 * k0 - 2) % 1792 = 1218 := by omega
    rw [htm2] at hs5_1 hs6_0; revert hs5_1 hs6_0
    generalize b (k0 + 6) = b6; cases b6 <;> decide

/-- **Section 2 Proof-Mined Theorem 58 (`0 sorry`) — 221/224 Exclusion of Even `k0` (445/448 = 99.33% of All `k0`) at `Δ_C = 3` (`M = 2 * k0 + 3`)**:
    Every `k0 : Nat` with `k0 % 448 ∉ {184, 256, 386}` (221 out of 224 even residue classes mod 448,
    or 445 out of 448 = 99.33% of all `k0 : Nat`) is unconditionally excluded within stage `s ≤ 6` at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod448_221_of_224_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (h184 : k0 % 448 ≠ 184) (h256 : k0 % 448 ≠ 256) (h386 : k0 % 448 ≠ 386) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  by_cases h128 : k0 % 448 = 128
  · exact branch_c_delta3_mod448_128_exclusion b k0 h128 hSurv
  · by_cases h162 : k0 % 448 = 162
    · exact branch_c_delta3_mod448_162_exclusion b k0 h162 hSurv
    · by_cases h240 : k0 % 448 = 240
      · exact branch_c_delta3_mod448_240_368_exclusion b k0 (Or.inl h240) hSurv
      · by_cases h368 : k0 % 448 = 368
        · exact branch_c_delta3_mod448_240_368_exclusion b k0 (Or.inr h368) hSurv
        · exact branch_c_delta3_mod448_217_of_224_exclusion b k0 h128 h162 h184 h240 h256 h368 h386 hSurv

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1i. Stage-7 Zero-Parameter `PostFaultState13` & 1787/1792 (99.72%) Exclusion
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Lemma 59 (`0 sorry`) — Stage-5 Complete 6-Bit Forcing `(0, 0, 0, 0, 1, 0)` for `k0 % 448 = 256` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod448_256_forces_b2_to_b7
    (b : Nat → Bool) (k0 : Nat)
    (hMod448 : k0 % 448 = 256)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = false ∧ b (k0 + 3) = false ∧ b (k0 + 4) = false ∧
    b (k0 + 5) = false ∧ b (k0 + 6) = true ∧ b (k0 + 7) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM6 : (b (k0 + 6) && b (k0 + 7)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 6)
  rcases branch_c_delta3_mod448_128_256_forces_b4_b5 b k0 (Or.inr hMod448) hSurv with ⟨hb2, hb3, hb4, hb5⟩
  have hVec := postFaultVec11_eq_reconLeft b k0 hEven hTri hz1 hb3 hb5 (2 * k0 - 2) 6 (by omega)
  rw [hb2, hb4, postFaultVec11_0000_mod_1792 (b (k0 + 6)) (2 * k0 - 2)] at hVec
  have hs5_1 : (postFaultVec11 false false (b (k0 + 6)) ((2 * k0 - 2) % 1792)).v10 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 5).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 5 = (2 * k0 - 2) + 10 := by omega
    have hR : 5 + 1 = 6 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState11.v10 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hb67 : b (k0 + 6) = true ∧ b (k0 + 7) = false := by
    have hMod896 : k0 % 896 = 256 ∨ k0 % 896 = 704 := by omega
    rcases hMod896 with h256 | h704
    · have htm2 : (2 * k0 - 2) % 1792 = 510 := by omega
      rw [htm2] at hs5_1; revert hs5_1 hGM6
      generalize b (k0 + 6) = b6; generalize b (k0 + 7) = b7
      cases b6 <;> cases b7 <;> decide
    · have htm2 : (2 * k0 - 2) % 1792 = 1406 := by omega
      rw [htm2] at hs5_1; revert hs5_1 hGM6
      generalize b (k0 + 6) = b6; generalize b (k0 + 7) = b7
      cases b6 <;> cases b7 <;> decide
  exact ⟨hb2, hb3, hb4, hb5, hb67.1, hb67.2⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Lemma 60 (`0 sorry`) — Stage-5 Complete 6-Bit Forcing `(1, 0, 1, 0, 1, 0)` for `k0 % 448 = 386` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod448_386_forces_b2_to_b7
    (b : Nat → Bool) (k0 : Nat)
    (hMod448 : k0 % 448 = 386)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = true ∧ b (k0 + 3) = false ∧ b (k0 + 4) = true ∧
    b (k0 + 5) = false ∧ b (k0 + 6) = true ∧ b (k0 + 7) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM6 : (b (k0 + 6) && b (k0 + 7)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 6)
  rcases branch_c_delta3_mod224_162_forces_b4_b5 b k0 (by omega) hSurv with ⟨hb2, hb3, hb4, hb5⟩
  have hVec := postFaultVec11_eq_reconLeft b k0 hEven hTri hz1 hb3 hb5 (2 * k0 - 2) 6 (by omega)
  rw [hb2, hb4, postFaultVec11_1010_mod_1792 (b (k0 + 6)) (2 * k0 - 2)] at hVec
  have hs5_1 : (postFaultVec11 true true (b (k0 + 6)) ((2 * k0 - 2) % 1792)).v10 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 5).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 5 = (2 * k0 - 2) + 10 := by omega
    have hR : 5 + 1 = 6 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState11.v10 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hb67 : b (k0 + 6) = true ∧ b (k0 + 7) = false := by
    have hMod896 : k0 % 896 = 386 ∨ k0 % 896 = 834 := by omega
    rcases hMod896 with h386 | h834
    · have htm2 : (2 * k0 - 2) % 1792 = 770 := by omega
      rw [htm2] at hs5_1; revert hs5_1 hGM6
      generalize b (k0 + 6) = b6; generalize b (k0 + 7) = b7
      cases b6 <;> cases b7 <;> decide
    · have htm2 : (2 * k0 - 2) % 1792 = 1666 := by omega
      rw [htm2] at hs5_1; revert hs5_1 hGM6
      generalize b (k0 + 6) = b6; generalize b (k0 + 7) = b7
      cases b6 <;> cases b7 <;> decide
  exact ⟨hb2, hb3, hb4, hb5, hb67.1, hb67.2⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Section 2 Proof-Mined Lemma 61 (`0 sorry`) — Stage-4 5-Bit Forcing `(0, 1, 0, 1, 0)` for `k0 % 448 = 184` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod448_184_forces_b2_to_b6
    (b : Nat → Bool) (k0 : Nat)
    (hMod448 : k0 % 448 = 184)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = false ∧ b (k0 + 3) = true ∧ b (k0 + 4) = false ∧
    b (k0 + 5) = true ∧ b (k0 + 6) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM5 : (b (k0 + 5) && b (k0 + 6)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 5)
  rcases branch_c_delta3_mod112_72_88_forces_b2_b3_b4 b k0 (Or.inl (by omega)) hSurv with ⟨hb2, hb3, hb4⟩
  have hs4_1 : (postFaultVec10_010 (b (k0 + 5)) (b (k0 + 6)) ((2 * k0 - 1) % 896) 1).v8 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 4).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 4 = (2 * k0 - 1) + 8 := by omega
    have hR : 4 + 1 = 5 := rfl
    rw [hD, hR, reconLeft_eq_postFaultVec10_010_v8 b k0 hEven hTri hz1 hb2 hb3 hb4 (2 * k0 - 1) 5 (by omega)] at h
    exact h
  have hb56 : b (k0 + 5) = true ∧ b (k0 + 6) = false := by
    have htm1 : (2 * k0 - 1) % 896 = 367 := by omega
    rw [htm1] at hs4_1; revert hs4_1 hGM5
    generalize b (k0 + 5) = b5; generalize b (k0 + 6) = b6
    cases b5 <;> cases b6 <;> decide
  exact ⟨hb2, hb3, hb4, hb56.1, hb56.2⟩

/-- Fast pair-memoized left-cone evaluator reducing depth-`d` `reconLeft` evaluation from `O(2.414^d)` to `O(2^d)`. -/
def fastReconPair (a : Nat → Bool) : Nat → Nat → Bool × Bool
  | 0, r =>
      let q := decide (r % 2 = 0)
      let nq := decide ((r + 1) % 2 = 0)
      let right := if r % 2 = 0 then false else a (r / 2)
      (q, recoverLeftBit q right nq)
  | d + 1, r =>
      match fastReconPair a d r, fastReconPair a d (r + 1) with
      | (vd, vd1), (_, vd1_next) =>
          strictBool (recoverLeftBit vd1 vd vd1_next) fun vd2 =>
          (vd1, vd2)

theorem fastReconPair_eq (a : Nat → Bool) :
    ∀ (d r : Nat), fastReconPair a d r = (reconLeft a d r, reconLeft a (d + 1) r)
  | 0, r => rfl
  | d + 1, r => by
      unfold fastReconPair
      rw [fastReconPair_eq a d r, fastReconPair_eq a d (r + 1)]
      dsimp only
      rw [strictBool_eq, ← reconLeft_succ_succ a d r]

theorem reconLeft_eq_fastReconPair_snd (a : Nat → Bool) (d r : Nat) :
    reconLeft a (d + 1) r = (fastReconPair a d r).2 := by
  rw [fastReconPair_eq]

/-- 13-diagonal `r`-free post-fault state tracking `d + r = 2 * k0 + 5 .. 2 * k0 + 17`. -/
structure PostFaultState13 where
  v1 : Bool
  v2 : Bool
  v3 : Bool
  v4 : Bool
  v5 : Bool
  v6 : Bool
  v7 : Bool
  v8 : Bool
  v9 : Bool
  v10 : Bool
  v11 : Bool
  v12 : Bool
  v13 : Bool
  deriving DecidableEq, Repr

/-- Zero-parameter initial state for `k0 % 448 = 256` (`b2 = false`) and `k0 % 448 = 386` (`b2 = true`). -/
def postFaultInit13_256_386 (b2 : Bool) : PostFaultState13 :=
  ⟨true, b2, !b2, false, !b2, false, true, b2, true, !b2, false, false, false⟩

/-- 1-parameter initial state for `k0 % 448 = 184` parameterized by `b7 = b (k0 + 7)`. -/
def postFaultInit13_184 (b7 : Bool) : PostFaultState13 :=
  ⟨true, false, true, true, true, true, true, true, false, true, true, b7, b7⟩

def postFaultStep13 (t : Nat) (s : PostFaultState13) : PostFaultState13 :=
  match s with
  | ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ =>
    let r4 := 3 - (t % 4)
    let f0 := fastAltTri (t % 7) r4
    let f1 := !(fastAltTri ((t + 1) % 7) r4)
    strictBool (recoverLeftBit f1 f0 v1) fun n1 =>
    strictBool (recoverLeftBit n1 f1 v2) fun n2 =>
    strictBool (recoverLeftBit n2 n1 v3) fun n3 =>
    strictBool (recoverLeftBit n3 n2 v4) fun n4 =>
    strictBool (recoverLeftBit n4 n3 v5) fun n5 =>
    strictBool (recoverLeftBit n5 n4 v6) fun n6 =>
    strictBool (recoverLeftBit n6 n5 v7) fun n7 =>
    strictBool (recoverLeftBit n7 n6 v8) fun n8 =>
    strictBool (recoverLeftBit n8 n7 v9) fun n9 =>
    strictBool (recoverLeftBit n9 n8 v10) fun n10 =>
    strictBool (recoverLeftBit n10 n9 v11) fun n11 =>
    strictBool (recoverLeftBit n11 n10 v12) fun n12 =>
    strictBool (recoverLeftBit n12 n11 v13) fun n13 =>
    ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩

theorem postFaultStep13_eq (t : Nat) (s : PostFaultState13) :
    postFaultStep13 t s =
      let r4 := 3 - (t % 4)
      let f0 := alternatingTriangleValue (t % 7) r4
      let f1 := !(alternatingTriangleValue ((t + 1) % 7) r4)
      let n1 := recoverLeftBit f1 f0 s.v1
      let n2 := recoverLeftBit n1 f1 s.v2
      let n3 := recoverLeftBit n2 n1 s.v3
      let n4 := recoverLeftBit n3 n2 s.v4
      let n5 := recoverLeftBit n4 n3 s.v5
      let n6 := recoverLeftBit n5 n4 s.v6
      let n7 := recoverLeftBit n6 n5 s.v7
      let n8 := recoverLeftBit n7 n6 s.v8
      let n9 := recoverLeftBit n8 n7 s.v9
      let n10 := recoverLeftBit n9 n8 s.v10
      let n11 := recoverLeftBit n10 n9 s.v11
      let n12 := recoverLeftBit n11 n10 s.v12
      let n13 := recoverLeftBit n12 n11 s.v13
      ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := by
  rcases s with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩
  unfold postFaultStep13
  dsimp only
  repeat rw [strictBool_eq]
  rw [fastAltTri_eq (t % 7) (3 - (t % 4)) (by omega) (by omega),
      fastAltTri_eq ((t + 1) % 7) (3 - (t % 4)) (by omega) (by omega)]

def postFaultVec13 (init : PostFaultState13) : Nat → PostFaultState13
  | 0 => init
  | t + 1 => postFaultStep13 t (postFaultVec13 init t)

theorem postFaultVec13_succ (init : PostFaultState13) (t : Nat) :
    postFaultVec13 init (t + 1) = postFaultStep13 t (postFaultVec13 init t) := rfl

/-- **Section 2 Proof-Mined Theorem 62 (`0 sorry`) — Universal `r`-Free 13-Diagonal Post-Fault Transducer Equivalence**: -/
theorem postFaultVec13_eq_reconLeft
    (b : Nat → Bool) (k0 : Nat) (init : PostFaultState13)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hInit : init =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4)⟩) :
    ∀ (t r : Nat), t + r = 2 * k0 + 4 →
      postFaultVec13 init t =
        ⟨reconLeft b (t + 1) r,
         reconLeft b (t + 2) r,
         reconLeft b (t + 3) r,
         reconLeft b (t + 4) r,
         reconLeft b (t + 5) r,
         reconLeft b (t + 6) r,
         reconLeft b (t + 7) r,
         reconLeft b (t + 8) r,
         reconLeft b (t + 9) r,
         reconLeft b (t + 10) r,
         reconLeft b (t + 11) r,
         reconLeft b (t + 12) r,
         reconLeft b (t + 13) r⟩
  | 0, r, hSum => by
      have hr : r = 2 * k0 + 4 := by omega
      subst hr
      simp only [Nat.zero_add]
      exact hInit
  | t + 1, r, hSum => by
      have hIH := postFaultVec13_eq_reconLeft b k0 init hEven hTri hz1 hInit t (r + 1) (by omega)
      dsimp only [postFaultVec13]
      rw [hIH, postFaultStep13_eq]
      dsimp only
      have hr4 : 3 - (t % 4) = r % 4 := by omega
      have hf0 : alternatingTriangleValue (t % 7) (3 - (t % 4)) = reconLeft b t r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four t r]
        exact (hTri t r (by omega)).symm
      have hf1 : (!alternatingTriangleValue ((t + 1) % 7) (3 - (t % 4))) = reconLeft b (t + 1) r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four (t + 1) r]
        exact (fault_line_exact_complement_all_d b k0 hEven hTri hz1 (t + 1) (by omega) r (by omega)).symm
      rw [hf0, hf1]
      rw [← reconLeft_succ_succ b t r]
      rw [← reconLeft_succ_succ b (t + 1) r]
      rw [← reconLeft_succ_succ b (t + 2) r]
      rw [← reconLeft_succ_succ b (t + 3) r]
      rw [← reconLeft_succ_succ b (t + 4) r]
      rw [← reconLeft_succ_succ b (t + 5) r]
      rw [← reconLeft_succ_succ b (t + 6) r]
      rw [← reconLeft_succ_succ b (t + 7) r]
      rw [← reconLeft_succ_succ b (t + 8) r]
      rw [← reconLeft_succ_succ b (t + 9) r]
      rw [← reconLeft_succ_succ b (t + 10) r]
      rw [← reconLeft_succ_succ b (t + 11) r]
      rw [← reconLeft_succ_succ b (t + 12) r]

theorem reconLeft_at_row_2k0_add_4_13_256_386 (b : Nat → Bool) (k0 m : Nat)
    (hb3 : b (k0 + 3) = false) (hb4 : b (k0 + 4) = b (k0 + 2))
    (hb5 : b (k0 + 5) = false) (hb6 : b (k0 + 6) = true) (hb7 : b (k0 + 7) = false)
    (hm : m ≤ 12) :
    reconLeft b (m + 1) (2 * k0 + 4) =
      (fastReconPair (fun i =>
        if i = 0 then b (k0 + 2)
        else if i = 1 then false
        else if i = 2 then b (k0 + 2)
        else if i = 3 then false
        else if i = 4 then true
        else false) m 0).2 := by
  rw [← reconLeft_eq_fastReconPair_snd]
  have hRow : 2 * k0 + 4 = 2 * (k0 + 2) + 0 := by omega
  rw [hRow, reconLeft_shift_even b (k0 + 2) (m + 1) 0]
  apply reconLeft_cone_locality
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp
  · by_cases hi1 : i = 1
    · subst hi1; have hIdx : k0 + 2 + 1 = k0 + 3 := by omega
      simp [hIdx, hb3]
    · by_cases hi2 : i = 2
      · subst hi2; have hIdx : k0 + 2 + 2 = k0 + 4 := by omega
        simp [hIdx, hb4]
      · by_cases hi3 : i = 3
        · subst hi3; have hIdx : k0 + 2 + 3 = k0 + 5 := by omega
          simp [hIdx, hb5]
        · by_cases hi4 : i = 4
          · subst hi4; have hIdx : k0 + 2 + 4 = k0 + 6 := by omega
            simp [hIdx, hb6]
          · have hi5 : i = 5 := by omega
            subst hi5; have hIdx : k0 + 2 + 5 = k0 + 7 := by omega
            simp [hIdx, hb7]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem postFaultInit13_256_386_eq (b : Nat → Bool) (k0 : Nat)
    (hb3 : b (k0 + 3) = false) (hb4 : b (k0 + 4) = b (k0 + 2))
    (hb5 : b (k0 + 5) = false) (hb6 : b (k0 + 6) = true) (hb7 : b (k0 + 7) = false) :
    postFaultInit13_256_386 (b (k0 + 2)) =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_13_256_386 b k0 0 hb3 hb4 hb5 hb6 hb7 (by omega),
      reconLeft_at_row_2k0_add_4_13_256_386 b k0 1 hb3 hb4 hb5 hb6 hb7 (by omega),
      reconLeft_at_row_2k0_add_4_13_256_386 b k0 2 hb3 hb4 hb5 hb6 hb7 (by omega),
      reconLeft_at_row_2k0_add_4_13_256_386 b k0 3 hb3 hb4 hb5 hb6 hb7 (by omega),
      reconLeft_at_row_2k0_add_4_13_256_386 b k0 4 hb3 hb4 hb5 hb6 hb7 (by omega),
      reconLeft_at_row_2k0_add_4_13_256_386 b k0 5 hb3 hb4 hb5 hb6 hb7 (by omega),
      reconLeft_at_row_2k0_add_4_13_256_386 b k0 6 hb3 hb4 hb5 hb6 hb7 (by omega),
      reconLeft_at_row_2k0_add_4_13_256_386 b k0 7 hb3 hb4 hb5 hb6 hb7 (by omega),
      reconLeft_at_row_2k0_add_4_13_256_386 b k0 8 hb3 hb4 hb5 hb6 hb7 (by omega),
      reconLeft_at_row_2k0_add_4_13_256_386 b k0 9 hb3 hb4 hb5 hb6 hb7 (by omega),
      reconLeft_at_row_2k0_add_4_13_256_386 b k0 10 hb3 hb4 hb5 hb6 hb7 (by omega),
      reconLeft_at_row_2k0_add_4_13_256_386 b k0 11 hb3 hb4 hb5 hb6 hb7 (by omega),
      reconLeft_at_row_2k0_add_4_13_256_386 b k0 12 hb3 hb4 hb5 hb6 hb7 (by omega)]
  unfold postFaultInit13_256_386
  cases (b (k0 + 2)) <;> decide

theorem reconLeft_at_row_2k0_add_4_13_184 (b : Nat → Bool) (k0 m : Nat)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false)
    (hb5 : b (k0 + 5) = true) (hb6 : b (k0 + 6) = false)
    (hm : m ≤ 12) :
    reconLeft b (m + 1) (2 * k0 + 4) =
      (fastReconPair (fun i =>
        if i = 0 then false
        else if i = 1 then true
        else if i = 2 then false
        else if i = 3 then true
        else if i = 4 then false
        else b (k0 + 7)) m 0).2 := by
  rw [← reconLeft_eq_fastReconPair_snd]
  have hRow : 2 * k0 + 4 = 2 * (k0 + 2) + 0 := by omega
  rw [hRow, reconLeft_shift_even b (k0 + 2) (m + 1) 0]
  apply reconLeft_cone_locality
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hb2]
  · by_cases hi1 : i = 1
    · subst hi1; have hIdx : k0 + 2 + 1 = k0 + 3 := by omega
      simp [hIdx, hb3]
    · by_cases hi2 : i = 2
      · subst hi2; have hIdx : k0 + 2 + 2 = k0 + 4 := by omega
        simp [hIdx, hb4]
      · by_cases hi3 : i = 3
        · subst hi3; have hIdx : k0 + 2 + 3 = k0 + 5 := by omega
          simp [hIdx, hb5]
        · by_cases hi4 : i = 4
          · subst hi4; have hIdx : k0 + 2 + 4 = k0 + 6 := by omega
            simp [hIdx, hb6]
          · have hi5 : i = 5 := by omega
            subst hi5; have hIdx : k0 + 2 + 5 = k0 + 7 := by omega
            simp [hIdx]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem postFaultInit13_184_eq (b : Nat → Bool) (k0 : Nat)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false)
    (hb5 : b (k0 + 5) = true) (hb6 : b (k0 + 6) = false) :
    postFaultInit13_184 (b (k0 + 7)) =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_13_184 b k0 0 hb2 hb3 hb4 hb5 hb6 (by omega),
      reconLeft_at_row_2k0_add_4_13_184 b k0 1 hb2 hb3 hb4 hb5 hb6 (by omega),
      reconLeft_at_row_2k0_add_4_13_184 b k0 2 hb2 hb3 hb4 hb5 hb6 (by omega),
      reconLeft_at_row_2k0_add_4_13_184 b k0 3 hb2 hb3 hb4 hb5 hb6 (by omega),
      reconLeft_at_row_2k0_add_4_13_184 b k0 4 hb2 hb3 hb4 hb5 hb6 (by omega),
      reconLeft_at_row_2k0_add_4_13_184 b k0 5 hb2 hb3 hb4 hb5 hb6 (by omega),
      reconLeft_at_row_2k0_add_4_13_184 b k0 6 hb2 hb3 hb4 hb5 hb6 (by omega),
      reconLeft_at_row_2k0_add_4_13_184 b k0 7 hb2 hb3 hb4 hb5 hb6 (by omega),
      reconLeft_at_row_2k0_add_4_13_184 b k0 8 hb2 hb3 hb4 hb5 hb6 (by omega),
      reconLeft_at_row_2k0_add_4_13_184 b k0 9 hb2 hb3 hb4 hb5 hb6 (by omega),
      reconLeft_at_row_2k0_add_4_13_184 b k0 10 hb2 hb3 hb4 hb5 hb6 (by omega),
      reconLeft_at_row_2k0_add_4_13_184 b k0 11 hb2 hb3 hb4 hb5 hb6 (by omega),
      reconLeft_at_row_2k0_add_4_13_184 b k0 12 hb2 hb3 hb4 hb5 hb6 (by omega)]
  unfold postFaultInit13_184
  cases (b (k0 + 7)) <;> decide

theorem postFaultStep13_add_28 (t : Nat) (s : PostFaultState13) :
    postFaultStep13 (t + 28) s = postFaultStep13 t s := by
  rw [postFaultStep13_eq, postFaultStep13_eq]
  have h0 : (t + 28) % 7 = t % 7 := by omega
  have h1 : (t + 28 + 1) % 7 = (t + 1) % 7 := by omega
  have h4 : (t + 28) % 4 = t % 4 := by omega
  rw [h0, h1, h4]

theorem postFaultStep13_add_224 (t : Nat) (s : PostFaultState13) :
    postFaultStep13 (t + 224) s = postFaultStep13 t s := by
  have h224 : t + 224 = (((((((t + 28) + 28) + 28) + 28) + 28) + 28) + 28) + 28 := by omega
  rw [h224]
  repeat rw [postFaultStep13_add_28]

theorem postFaultStep13_add_896 (t : Nat) (s : PostFaultState13) :
    postFaultStep13 (t + 896) s = postFaultStep13 t s := by
  have h896 : t + 896 = (((t + 224) + 224) + 224) + 224 := by omega
  rw [h896]
  repeat rw [postFaultStep13_add_224]

theorem postFaultStep13_add_3584 (t : Nat) (s : PostFaultState13) :
    postFaultStep13 (t + 3584) s = postFaultStep13 t s := by
  have h3584 : t + 3584 = (((t + 896) + 896) + 896) + 896 := by omega
  rw [h3584]
  repeat rw [postFaultStep13_add_896]

theorem postFaultVec13_add_period (init : PostFaultState13) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState13), postFaultStep13 (t + P) s = postFaultStep13 t s)
    (hBase : postFaultVec13 init P = postFaultVec13 init 0) :
    ∀ (t : Nat), postFaultVec13 init (t + P) = postFaultVec13 init t
  | 0 => by
      rw [Nat.zero_add]
      exact hBase
  | t + 1 => by
      have hL : (t + 1) + P = (t + P) + 1 := by omega
      rw [hL, postFaultVec13_succ init (t + P), postFaultVec13_succ init t]
      rw [postFaultVec13_add_period init P hStep hBase t, hStep t]

theorem postFaultVec13_add_period_mul (init : PostFaultState13) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState13), postFaultStep13 (t + P) s = postFaultStep13 t s)
    (hBase : postFaultVec13 init P = postFaultVec13 init 0) (t0 : Nat) :
    ∀ (q : Nat), postFaultVec13 init (t0 + P * q) = postFaultVec13 init t0
  | 0 => rfl
  | q + 1 => by
      have hAdd : t0 + P * (q + 1) = (t0 + P * q) + P := by
        rw [Nat.mul_succ, Nat.add_assoc]
      rw [hAdd, postFaultVec13_add_period init P hStep hBase (t0 + P * q),
          postFaultVec13_add_period_mul init P hStep hBase t0 q]

theorem postFaultVec13_mod_period (init : PostFaultState13) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState13), postFaultStep13 (t + P) s = postFaultStep13 t s)
    (hBase : postFaultVec13 init P = postFaultVec13 init 0) (t : Nat) :
    postFaultVec13 init t = postFaultVec13 init (t % P) := by
  have hDecomp : t = t % P + P * (t / P) := (Nat.mod_add_div t P).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec13_add_period_mul init P hStep hBase (t % P) (t / P)

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
theorem postFaultVec13_256_386_base (b2 : Bool) :
    postFaultVec13 (postFaultInit13_256_386 b2) 3584 = postFaultVec13 (postFaultInit13_256_386 b2) 0 := by
  cases b2 <;> decide

theorem postFaultVec13_256_386_mod_3584 (b2 : Bool) (t : Nat) :
    postFaultVec13 (postFaultInit13_256_386 b2) t =
      postFaultVec13 (postFaultInit13_256_386 b2) (t % 3584) :=
  postFaultVec13_mod_period (postFaultInit13_256_386 b2) 3584 postFaultStep13_add_3584
    (postFaultVec13_256_386_base b2) t

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
theorem postFaultVec13_184_base (b7 : Bool) :
    postFaultVec13 (postFaultInit13_184 b7) 3584 = postFaultVec13 (postFaultInit13_184 b7) 0 := by
  cases b7 <;> decide

theorem postFaultVec13_184_mod_3584 (b7 : Bool) (t : Nat) :
    postFaultVec13 (postFaultInit13_184 b7) t =
      postFaultVec13 (postFaultInit13_184 b7) (t % 3584) :=
  postFaultVec13_mod_period (postFaultInit13_184 b7) 3584 postFaultStep13_add_3584
    (postFaultVec13_184_base b7) t

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
/-- **Section 2 Proof-Mined Theorem 63 (`0 sorry`) — Stage-6/7 Exclusion of `k0 % 896 ∈ {704, 386}` and `k0 % 1792 = 1152` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod896_704_386_mod1792_1152_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod : k0 % 896 = 704 ∨ k0 % 896 = 386 ∨ k0 % 1792 = 1152) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hPfx : b (k0 + 3) = false ∧ b (k0 + 4) = b (k0 + 2) ∧
      b (k0 + 5) = false ∧ b (k0 + 6) = true ∧ b (k0 + 7) = false := by
    rcases hMod with h704 | h386 | h1152
    · rcases branch_c_delta3_mod448_256_forces_b2_to_b7 b k0 (by omega) hSurv with ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩
      exact ⟨hb3, hb4.trans hb2.symm, hb5, hb6, hb7⟩
    · rcases branch_c_delta3_mod448_386_forces_b2_to_b7 b k0 (by omega) hSurv with ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩
      exact ⟨hb3, hb4.trans hb2.symm, hb5, hb6, hb7⟩
    · rcases branch_c_delta3_mod448_256_forces_b2_to_b7 b k0 (by omega) hSurv with ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩
      exact ⟨hb3, hb4.trans hb2.symm, hb5, hb6, hb7⟩
  have hInit := postFaultInit13_256_386_eq b k0 hPfx.1 hPfx.2.1 hPfx.2.2.1 hPfx.2.2.2.1 hPfx.2.2.2.2
  have hVec := postFaultVec13_eq_reconLeft b k0 (postFaultInit13_256_386 (b (k0 + 2))) hEven hTri hz1 hInit (2 * k0 - 3) 7 (by omega)
  rw [postFaultVec13_256_386_mod_3584 (b (k0 + 2)) (2 * k0 - 3)] at hVec
  have hs6_1 : (postFaultVec13 (postFaultInit13_256_386 (b (k0 + 2))) ((2 * k0 - 3) % 3584)).v12 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 6).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 6 = (2 * k0 - 3) + 12 := by omega
    have hR : 6 + 1 = 7 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState13.v12 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hs7_0 : (postFaultVec13 (postFaultInit13_256_386 (b (k0 + 2))) ((2 * k0 - 3) % 3584)).v13 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 7).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 7 = (2 * k0 - 3) + 13 := by omega
    have hR : 7 + 0 = 7 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState13.v13 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  rcases hMod with h704 | h386 | h1152
  · have hb2 : b (k0 + 2) = false := (branch_c_delta3_mod448_256_forces_b2_to_b7 b k0 (by omega) hSurv).1
    rw [hb2] at hs6_1
    have htm3 : (2 * k0 - 3) % 3584 = 1405 ∨ (2 * k0 - 3) % 3584 = 3197 := by omega
    rcases htm3 with ht1 | ht2
    · rw [ht1] at hs6_1; revert hs6_1; decide
    · rw [ht2] at hs6_1; revert hs6_1; decide
  · have hb2 : b (k0 + 2) = true := (branch_c_delta3_mod448_386_forces_b2_to_b7 b k0 (by omega) hSurv).1
    rw [hb2] at hs6_1
    have htm3 : (2 * k0 - 3) % 3584 = 769 ∨ (2 * k0 - 3) % 3584 = 2561 := by omega
    rcases htm3 with ht1 | ht2
    · rw [ht1] at hs6_1; revert hs6_1; decide
    · rw [ht2] at hs6_1; revert hs6_1; decide
  · have hb2 : b (k0 + 2) = false := (branch_c_delta3_mod448_256_forces_b2_to_b7 b k0 (by omega) hSurv).1
    rw [hb2] at hs7_0
    have htm3 : (2 * k0 - 3) % 3584 = 2301 := by omega
    rw [htm3] at hs7_0; revert hs7_0; decide

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
/-- **Section 2 Proof-Mined Theorem 64 (`0 sorry`) — Stage-7 Exclusion of `k0 % 896 = 184` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod896_184_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod896 : k0 % 896 = 184) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod448_184_forces_b2_to_b6 b k0 (by omega) hSurv with ⟨hb2, hb3, hb4, hb5, hb6⟩
  have hInit := postFaultInit13_184_eq b k0 hb2 hb3 hb4 hb5 hb6
  have hVec := postFaultVec13_eq_reconLeft b k0 (postFaultInit13_184 (b (k0 + 7))) hEven hTri hz1 hInit (2 * k0 - 3) 7 (by omega)
  rw [postFaultVec13_184_mod_3584 (b (k0 + 7)) (2 * k0 - 3)] at hVec
  have hs6_1 : (postFaultVec13 (postFaultInit13_184 (b (k0 + 7))) ((2 * k0 - 3) % 3584)).v12 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 6).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 6 = (2 * k0 - 3) + 12 := by omega
    have hR : 6 + 1 = 7 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState13.v12 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hs7_0 : (postFaultVec13 (postFaultInit13_184 (b (k0 + 7))) ((2 * k0 - 3) % 3584)).v13 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 7).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 7 = (2 * k0 - 3) + 13 := by omega
    have hR : 7 + 0 = 7 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState13.v13 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have htm3 : (2 * k0 - 3) % 3584 = 365 ∨ (2 * k0 - 3) % 3584 = 2157 := by omega
  rcases htm3 with ht1 | ht2
  · rw [ht1] at hs6_1 hs7_0; revert hs6_1 hs7_0
    generalize b (k0 + 7) = b7; cases b7 <;> decide
  · rw [ht2] at hs6_1 hs7_0; revert hs6_1 hs7_0
    generalize b (k0 + 7) = b7; cases b7 <;> decide

/-- **Section 2 Proof-Mined Theorem 65 (`0 sorry`) — 891/896 Exclusion of Even `k0` (1787/1792 = 99.72% of All `k0`) at `Δ_C = 3` (`M = 2 * k0 + 3`)**:
    Every `k0 : Nat` with `k0 % 896 ∉ {632, 834}` and `k0 % 1792 ≠ 256` (891 out of 896 even residue
    classes mod 1792, or 1787 out of 1792 = 99.72% of all `k0 : Nat`) is unconditionally excluded
    within stage `s ≤ 7` at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod1792_891_of_896_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (h632 : k0 % 896 ≠ 632) (h834 : k0 % 896 ≠ 834) (h256 : k0 % 1792 ≠ 256) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  by_cases h184 : k0 % 448 = 184
  · have h184_896 : k0 % 896 = 184 := by omega
    exact branch_c_delta3_mod896_184_exclusion b k0 h184_896 hSurv
  · by_cases h256_448 : k0 % 448 = 256
    · have hSub : k0 % 896 = 704 ∨ k0 % 1792 = 1152 := by omega
      rcases hSub with h704 | h1152
      · exact branch_c_delta3_mod896_704_386_mod1792_1152_exclusion b k0 (Or.inl h704) hSurv
      · exact branch_c_delta3_mod896_704_386_mod1792_1152_exclusion b k0 (Or.inr (Or.inr h1152)) hSurv
    · by_cases h386_448 : k0 % 448 = 386
      · have h386_896 : k0 % 896 = 386 := by omega
        exact branch_c_delta3_mod896_704_386_mod1792_1152_exclusion b k0 (Or.inr (Or.inl h386_896)) hSurv
      · exact branch_c_delta3_mod448_221_of_224_exclusion b k0 h184 h256_448 h386_448 hSurv

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1i. Stage-8 15-Cell Transducer (`postFaultVec15`) & 1785/1792 Even Exclusion
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
/-- **Section 2 Proof-Mined Theorem 66 (`0 sorry`) — Stage-6 Bit Forcing `(b2..b7) = (0, 1, 0, 1, 0, 0)` for `k0 % 896 = 632` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod896_632_forces_b2_to_b7
    (b : Nat → Bool) (k0 : Nat)
    (hMod896 : k0 % 896 = 632)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = false ∧ b (k0 + 3) = true ∧ b (k0 + 4) = false ∧
    b (k0 + 5) = true ∧ b (k0 + 6) = false ∧ b (k0 + 7) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod448_184_forces_b2_to_b6 b k0 (by omega) hSurv with ⟨hb2, hb3, hb4, hb5, hb6⟩
  have hInit := postFaultInit13_184_eq b k0 hb2 hb3 hb4 hb5 hb6
  have hVec := postFaultVec13_eq_reconLeft b k0 (postFaultInit13_184 (b (k0 + 7))) hEven hTri hz1 hInit (2 * k0 - 3) 7 (by omega)
  rw [postFaultVec13_184_mod_3584 (b (k0 + 7)) (2 * k0 - 3)] at hVec
  have hs6_1 : (postFaultVec13 (postFaultInit13_184 (b (k0 + 7))) ((2 * k0 - 3) % 3584)).v12 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 6).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 6 = (2 * k0 - 3) + 12 := by omega
    have hR : 6 + 1 = 7 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState13.v12 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hb7 : b (k0 + 7) = false := by
    have htm3 : (2 * k0 - 3) % 3584 = 1261 ∨ (2 * k0 - 3) % 3584 = 3053 := by omega
    rcases htm3 with ht1 | ht2
    · rw [ht1] at hs6_1; revert hs6_1
      generalize b (k0 + 7) = b7; cases b7 <;> decide
    · rw [ht2] at hs6_1; revert hs6_1
      generalize b (k0 + 7) = b7; cases b7 <;> decide
  exact ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩

/-- 15-diagonal `r`-free post-fault state tracking `d + r = 2 * k0 + 5 .. 2 * k0 + 19`. -/
structure PostFaultState15 where
  v1 : Bool
  v2 : Bool
  v3 : Bool
  v4 : Bool
  v5 : Bool
  v6 : Bool
  v7 : Bool
  v8 : Bool
  v9 : Bool
  v10 : Bool
  v11 : Bool
  v12 : Bool
  v13 : Bool
  v14 : Bool
  v15 : Bool
  deriving DecidableEq, Repr

/-- 1-parameter initial state for `k0 % 896 = 632` parameterized by `b8 = b (k0 + 8)`. -/
def postFaultInit15_632 (b8 : Bool) : PostFaultState15 :=
  ⟨true, false, true, true, true, true, true, true, false, true, true, false, false, !b8, b8⟩

/-- 1-parameter initial state for `k0 % 448 = 386` parameterized by `b8 = b (k0 + 8)`. -/
def postFaultInit15_386 (b8 : Bool) : PostFaultState15 :=
  ⟨true, true, false, false, false, false, true, true, true, false, false, false, false, b8, b8⟩

/-- 1-parameter initial state for `k0 % 1792 = 256` parameterized by `b8 = b (k0 + 8)`. -/
def postFaultInit15_256 (b8 : Bool) : PostFaultState15 :=
  ⟨true, false, true, false, true, false, true, false, true, true, false, false, false, b8, !b8⟩

def postFaultStep15 (t : Nat) (s : PostFaultState15) : PostFaultState15 :=
  match s with
  | ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ =>
    let r4 := 3 - (t % 4)
    let f0 := fastAltTri (t % 7) r4
    let f1 := !(fastAltTri ((t + 1) % 7) r4)
    strictBool (recoverLeftBit f1 f0 v1) fun n1 =>
    strictBool (recoverLeftBit n1 f1 v2) fun n2 =>
    strictBool (recoverLeftBit n2 n1 v3) fun n3 =>
    strictBool (recoverLeftBit n3 n2 v4) fun n4 =>
    strictBool (recoverLeftBit n4 n3 v5) fun n5 =>
    strictBool (recoverLeftBit n5 n4 v6) fun n6 =>
    strictBool (recoverLeftBit n6 n5 v7) fun n7 =>
    strictBool (recoverLeftBit n7 n6 v8) fun n8 =>
    strictBool (recoverLeftBit n8 n7 v9) fun n9 =>
    strictBool (recoverLeftBit n9 n8 v10) fun n10 =>
    strictBool (recoverLeftBit n10 n9 v11) fun n11 =>
    strictBool (recoverLeftBit n11 n10 v12) fun n12 =>
    strictBool (recoverLeftBit n12 n11 v13) fun n13 =>
    strictBool (recoverLeftBit n13 n12 v14) fun n14 =>
    strictBool (recoverLeftBit n14 n13 v15) fun n15 =>
    ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩

theorem postFaultStep15_eq (t : Nat) (s : PostFaultState15) :
    postFaultStep15 t s =
      let r4 := 3 - (t % 4)
      let f0 := alternatingTriangleValue (t % 7) r4
      let f1 := !(alternatingTriangleValue ((t + 1) % 7) r4)
      let n1 := recoverLeftBit f1 f0 s.v1
      let n2 := recoverLeftBit n1 f1 s.v2
      let n3 := recoverLeftBit n2 n1 s.v3
      let n4 := recoverLeftBit n3 n2 s.v4
      let n5 := recoverLeftBit n4 n3 s.v5
      let n6 := recoverLeftBit n5 n4 s.v6
      let n7 := recoverLeftBit n6 n5 s.v7
      let n8 := recoverLeftBit n7 n6 s.v8
      let n9 := recoverLeftBit n8 n7 s.v9
      let n10 := recoverLeftBit n9 n8 s.v10
      let n11 := recoverLeftBit n10 n9 s.v11
      let n12 := recoverLeftBit n11 n10 s.v12
      let n13 := recoverLeftBit n12 n11 s.v13
      let n14 := recoverLeftBit n13 n12 s.v14
      let n15 := recoverLeftBit n14 n13 s.v15
      ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := by
  rcases s with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
  unfold postFaultStep15
  dsimp only
  repeat rw [strictBool_eq]
  rw [fastAltTri_eq (t % 7) (3 - (t % 4)) (by omega) (by omega),
      fastAltTri_eq ((t + 1) % 7) (3 - (t % 4)) (by omega) (by omega)]

def postFaultVec15 (init : PostFaultState15) : Nat → PostFaultState15
  | 0 => init
  | t + 1 => postFaultStep15 t (postFaultVec15 init t)

theorem postFaultVec15_eq_reconLeft
    (b : Nat → Bool) (k0 : Nat) (init : PostFaultState15)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hInit : init =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4)⟩) :
    ∀ (t r : Nat), t + r = 2 * k0 + 4 →
      postFaultVec15 init t =
        ⟨reconLeft b (t + 1) r,
         reconLeft b (t + 2) r,
         reconLeft b (t + 3) r,
         reconLeft b (t + 4) r,
         reconLeft b (t + 5) r,
         reconLeft b (t + 6) r,
         reconLeft b (t + 7) r,
         reconLeft b (t + 8) r,
         reconLeft b (t + 9) r,
         reconLeft b (t + 10) r,
         reconLeft b (t + 11) r,
         reconLeft b (t + 12) r,
         reconLeft b (t + 13) r,
         reconLeft b (t + 14) r,
         reconLeft b (t + 15) r⟩
  | 0, r, hSum => by
      have hr : r = 2 * k0 + 4 := by omega
      subst hr
      simp only [Nat.zero_add]
      exact hInit
  | t + 1, r, hSum => by
      have hIH := postFaultVec15_eq_reconLeft b k0 init hEven hTri hz1 hInit t (r + 1) (by omega)
      dsimp only [postFaultVec15]
      rw [hIH, postFaultStep15_eq]
      dsimp only
      have hr4 : 3 - (t % 4) = r % 4 := by omega
      have hf0 : alternatingTriangleValue (t % 7) (3 - (t % 4)) = reconLeft b t r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four t r]
        exact (hTri t r (by omega)).symm
      have hf1 : (!alternatingTriangleValue ((t + 1) % 7) (3 - (t % 4))) = reconLeft b (t + 1) r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four (t + 1) r]
        exact (fault_line_exact_complement_all_d b k0 hEven hTri hz1 (t + 1) (by omega) r (by omega)).symm
      rw [hf0, hf1]
      rw [← reconLeft_succ_succ b t r]
      rw [← reconLeft_succ_succ b (t + 1) r]
      rw [← reconLeft_succ_succ b (t + 2) r]
      rw [← reconLeft_succ_succ b (t + 3) r]
      rw [← reconLeft_succ_succ b (t + 4) r]
      rw [← reconLeft_succ_succ b (t + 5) r]
      rw [← reconLeft_succ_succ b (t + 6) r]
      rw [← reconLeft_succ_succ b (t + 7) r]
      rw [← reconLeft_succ_succ b (t + 8) r]
      rw [← reconLeft_succ_succ b (t + 9) r]
      rw [← reconLeft_succ_succ b (t + 10) r]
      rw [← reconLeft_succ_succ b (t + 11) r]
      rw [← reconLeft_succ_succ b (t + 12) r]
      rw [← reconLeft_succ_succ b (t + 13) r]
      rw [← reconLeft_succ_succ b (t + 14) r]

theorem reconLeft_at_row_2k0_add_4_15 (b : Nat → Bool) (k0 m : Nat)
    (b2 b3 b4 b5 b6 b7 b8 : Bool)
    (hb2 : b (k0 + 2) = b2) (hb3 : b (k0 + 3) = b3) (hb4 : b (k0 + 4) = b4)
    (hb5 : b (k0 + 5) = b5) (hb6 : b (k0 + 6) = b6) (hb7 : b (k0 + 7) = b7)
    (hb8 : b (k0 + 8) = b8) (hm : m ≤ 14) :
    reconLeft b (m + 1) (2 * k0 + 4) =
      (fastReconPair (fun i =>
        if i = 0 then b2
        else if i = 1 then b3
        else if i = 2 then b4
        else if i = 3 then b5
        else if i = 4 then b6
        else if i = 5 then b7
        else b8) m 0).2 := by
  rw [← reconLeft_eq_fastReconPair_snd]
  have hRow : 2 * k0 + 4 = 2 * (k0 + 2) + 0 := by omega
  rw [hRow, reconLeft_shift_even b (k0 + 2) (m + 1) 0]
  apply reconLeft_cone_locality
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hb2]
  · by_cases hi1 : i = 1
    · subst hi1; have hIdx : k0 + 2 + 1 = k0 + 3 := by omega
      simp [hIdx, hb3]
    · by_cases hi2 : i = 2
      · subst hi2; have hIdx : k0 + 2 + 2 = k0 + 4 := by omega
        simp [hIdx, hb4]
      · by_cases hi3 : i = 3
        · subst hi3; have hIdx : k0 + 2 + 3 = k0 + 5 := by omega
          simp [hIdx, hb5]
        · by_cases hi4 : i = 4
          · subst hi4; have hIdx : k0 + 2 + 4 = k0 + 6 := by omega
            simp [hIdx, hb6]
          · by_cases hi5 : i = 5
            · subst hi5; have hIdx : k0 + 2 + 5 = k0 + 7 := by omega
              simp [hIdx, hb7]
            · have hi6 : i = 6 := by omega
              subst hi6; have hIdx : k0 + 2 + 6 = k0 + 8 := by omega
              simp [hIdx, hb8]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem postFaultInit15_632_eq (b : Nat → Bool) (k0 : Nat)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false)
    (hb5 : b (k0 + 5) = true) (hb6 : b (k0 + 6) = false) (hb7 : b (k0 + 7) = false) :
    postFaultInit15_632 (b (k0 + 8)) =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_15 b k0 0 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 1 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 2 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 3 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 4 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 5 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 6 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 7 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 8 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 9 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 10 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 11 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 12 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 13 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 14 false true false true false false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega)]
  unfold postFaultInit15_632
  cases (b (k0 + 8)) <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem postFaultInit15_386_eq (b : Nat → Bool) (k0 : Nat)
    (hb2 : b (k0 + 2) = true) (hb3 : b (k0 + 3) = false) (hb4 : b (k0 + 4) = true)
    (hb5 : b (k0 + 5) = false) (hb6 : b (k0 + 6) = true) (hb7 : b (k0 + 7) = false) :
    postFaultInit15_386 (b (k0 + 8)) =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_15 b k0 0 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 1 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 2 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 3 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 4 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 5 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 6 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 7 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 8 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 9 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 10 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 11 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 12 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 13 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 14 true false true false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega)]
  unfold postFaultInit15_386
  cases (b (k0 + 8)) <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem postFaultInit15_256_eq (b : Nat → Bool) (k0 : Nat)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = false) (hb4 : b (k0 + 4) = false)
    (hb5 : b (k0 + 5) = false) (hb6 : b (k0 + 6) = true) (hb7 : b (k0 + 7) = false) :
    postFaultInit15_256 (b (k0 + 8)) =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_15 b k0 0 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 1 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 2 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 3 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 4 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 5 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 6 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 7 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 8 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 9 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 10 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 11 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 12 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 13 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega),
      reconLeft_at_row_2k0_add_4_15 b k0 14 false false false false true false (b (k0 + 8)) hb2 hb3 hb4 hb5 hb6 hb7 rfl (by omega)]
  unfold postFaultInit15_256
  cases (b (k0 + 8)) <;> decide

theorem postFaultVec15_succ (init : PostFaultState15) (t : Nat) :
    postFaultVec15 init (t + 1) = postFaultStep15 t (postFaultVec15 init t) := rfl

theorem postFaultStep15_add_28 (t : Nat) (s : PostFaultState15) :
    postFaultStep15 (t + 28) s = postFaultStep15 t s := by
  rw [postFaultStep15_eq, postFaultStep15_eq]
  have h0 : (t + 28) % 7 = t % 7 := by omega
  have h1 : (t + 28 + 1) % 7 = (t + 1) % 7 := by omega
  have h4 : (t + 28) % 4 = t % 4 := by omega
  rw [h0, h1, h4]

theorem postFaultStep15_add_224 (t : Nat) (s : PostFaultState15) :
    postFaultStep15 (t + 224) s = postFaultStep15 t s := by
  have h224 : t + 224 = (((((((t + 28) + 28) + 28) + 28) + 28) + 28) + 28) + 28 := by omega
  rw [h224]
  repeat rw [postFaultStep15_add_28]

theorem postFaultStep15_add_896 (t : Nat) (s : PostFaultState15) :
    postFaultStep15 (t + 896) s = postFaultStep15 t s := by
  have h896 : t + 896 = (((t + 224) + 224) + 224) + 224 := by omega
  rw [h896]
  repeat rw [postFaultStep15_add_224]

theorem postFaultStep15_add_1792 (t : Nat) (s : PostFaultState15) :
    postFaultStep15 (t + 1792) s = postFaultStep15 t s := by
  have h1792 : t + 1792 = (t + 896) + 896 := by omega
  rw [h1792]
  repeat rw [postFaultStep15_add_896]

theorem postFaultStep15_add_3584 (t : Nat) (s : PostFaultState15) :
    postFaultStep15 (t + 3584) s = postFaultStep15 t s := by
  have h3584 : t + 3584 = (t + 1792) + 1792 := by omega
  rw [h3584]
  repeat rw [postFaultStep15_add_1792]

theorem postFaultStep15_add_7168 (t : Nat) (s : PostFaultState15) :
    postFaultStep15 (t + 7168) s = postFaultStep15 t s := by
  have h7168 : t + 7168 = (t + 3584) + 3584 := by omega
  rw [h7168]
  repeat rw [postFaultStep15_add_3584]

theorem postFaultVec15_add_period (init : PostFaultState15) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState15), postFaultStep15 (t + P) s = postFaultStep15 t s)
    (hBase : postFaultVec15 init P = postFaultVec15 init 0) :
    ∀ (t : Nat), postFaultVec15 init (t + P) = postFaultVec15 init t
  | 0 => by
      rw [Nat.zero_add]
      exact hBase
  | t + 1 => by
      have hL : (t + 1) + P = (t + P) + 1 := by omega
      rw [hL, postFaultVec15_succ init (t + P), postFaultVec15_succ init t]
      rw [postFaultVec15_add_period init P hStep hBase t, hStep t]

theorem postFaultVec15_add_period_mul (init : PostFaultState15) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState15), postFaultStep15 (t + P) s = postFaultStep15 t s)
    (hBase : postFaultVec15 init P = postFaultVec15 init 0) (t0 : Nat) :
    ∀ (q : Nat), postFaultVec15 init (t0 + P * q) = postFaultVec15 init t0
  | 0 => rfl
  | q + 1 => by
      have hAdd : t0 + P * (q + 1) = (t0 + P * q) + P := by
        rw [Nat.mul_succ, Nat.add_assoc]
      rw [hAdd, postFaultVec15_add_period init P hStep hBase (t0 + P * q),
          postFaultVec15_add_period_mul init P hStep hBase t0 q]

theorem postFaultVec15_mod_period (init : PostFaultState15) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState15), postFaultStep15 (t + P) s = postFaultStep15 t s)
    (hBase : postFaultVec15 init P = postFaultVec15 init 0) (t : Nat) :
    postFaultVec15 init t = postFaultVec15 init (t % P) := by
  have hDecomp : t = t % P + P * (t / P) := (Nat.mod_add_div t P).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec15_add_period_mul init P hStep hBase (t % P) (t / P)

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
theorem postFaultVec15_632_base (b8 : Bool) :
    postFaultVec15 (postFaultInit15_632 b8) 1792 = postFaultVec15 (postFaultInit15_632 b8) 0 := by
  cases b8 <;> decide

theorem postFaultVec15_632_mod_1792 (b8 : Bool) (t : Nat) :
    postFaultVec15 (postFaultInit15_632 b8) t =
      postFaultVec15 (postFaultInit15_632 b8) (t % 1792) :=
  postFaultVec15_mod_period (postFaultInit15_632 b8) 1792 postFaultStep15_add_1792
    (postFaultVec15_632_base b8) t

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
theorem postFaultVec15_386_base (b8 : Bool) :
    postFaultVec15 (postFaultInit15_386 b8) 3584 = postFaultVec15 (postFaultInit15_386 b8) 0 := by
  cases b8 <;> decide

theorem postFaultVec15_386_mod_3584 (b8 : Bool) (t : Nat) :
    postFaultVec15 (postFaultInit15_386 b8) t =
      postFaultVec15 (postFaultInit15_386 b8) (t % 3584) :=
  postFaultVec15_mod_period (postFaultInit15_386 b8) 3584 postFaultStep15_add_3584
    (postFaultVec15_386_base b8) t

set_option maxRecDepth 500000 in
set_option maxHeartbeats 4800000 in
theorem postFaultVec15_256_base (b8 : Bool) :
    postFaultVec15 (postFaultInit15_256 b8) 7168 = postFaultVec15 (postFaultInit15_256 b8) 0 := by
  cases b8 <;> decide

theorem postFaultVec15_256_mod_7168 (b8 : Bool) (t : Nat) :
    postFaultVec15 (postFaultInit15_256 b8) t =
      postFaultVec15 (postFaultInit15_256 b8) (t % 7168) :=
  postFaultVec15_mod_period (postFaultInit15_256 b8) 7168 postFaultStep15_add_7168
    (postFaultVec15_256_base b8) t

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
/-- **Section 2 Proof-Mined Theorem 67 (`0 sorry`) — Stage-8 Bit Forcing `(b2..b9) = (0, 1, 0, 1, 0, 0, 1, 0)` for `k0 % 896 = 632` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod896_632_forces_b2_to_b9
    (b : Nat → Bool) (k0 : Nat)
    (hMod896 : k0 % 896 = 632)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = false ∧ b (k0 + 3) = true ∧ b (k0 + 4) = false ∧
    b (k0 + 5) = true ∧ b (k0 + 6) = false ∧ b (k0 + 7) = false ∧
    b (k0 + 8) = true ∧ b (k0 + 9) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM8 : (b (k0 + 8) && b (k0 + 9)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 8)
  rcases branch_c_delta3_mod896_632_forces_b2_to_b7 b k0 hMod896 hSurv with ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩
  have hInit := postFaultInit15_632_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7
  have hVec := postFaultVec15_eq_reconLeft b k0 (postFaultInit15_632 (b (k0 + 8))) hEven hTri hz1 hInit (2 * k0 - 4) 8 (by omega)
  rw [postFaultVec15_632_mod_1792 (b (k0 + 8)) (2 * k0 - 4)] at hVec
  have hs7_1 : (postFaultVec15 (postFaultInit15_632 (b (k0 + 8))) ((2 * k0 - 4) % 1792)).v14 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 7).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 7 = (2 * k0 - 4) + 14 := by omega
    have hR : 7 + 1 = 8 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState15.v14 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hb8 : b (k0 + 8) = true := by
    have htm4 : (2 * k0 - 4) % 1792 = 1260 := by omega
    rw [htm4] at hs7_1; revert hs7_1
    generalize b (k0 + 8) = b8; cases b8 <;> decide
  have hb9 : b (k0 + 9) = false := by
    rw [hb8] at hGM8
    simpa using hGM8
  exact ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
/-- **Section 2 Proof-Mined Theorem 68 (`0 sorry`) — Stage-8 Exclusion of `k0 % 1792 = 1730` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod1792_1730_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod1792 : k0 % 1792 = 1730) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod448_386_forces_b2_to_b7 b k0 (by omega) hSurv with ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩
  have hInit := postFaultInit15_386_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7
  have hVec := postFaultVec15_eq_reconLeft b k0 (postFaultInit15_386 (b (k0 + 8))) hEven hTri hz1 hInit (2 * k0 - 4) 8 (by omega)
  rw [postFaultVec15_386_mod_3584 (b (k0 + 8)) (2 * k0 - 4)] at hVec
  have hs7_1 : (postFaultVec15 (postFaultInit15_386 (b (k0 + 8))) ((2 * k0 - 4) % 3584)).v14 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 7).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 7 = (2 * k0 - 4) + 14 := by omega
    have hR : 7 + 1 = 8 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState15.v14 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hs8_0 : (postFaultVec15 (postFaultInit15_386 (b (k0 + 8))) ((2 * k0 - 4) % 3584)).v15 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 8).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 8 = (2 * k0 - 4) + 15 := by omega
    have hR : 8 + 0 = 8 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState15.v15 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have htm4 : (2 * k0 - 4) % 3584 = 3456 := by omega
  rw [htm4] at hs7_1 hs8_0; revert hs7_1 hs8_0
  generalize b (k0 + 8) = b8; cases b8 <;> decide

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
/-- **Section 2 Proof-Mined Theorem 69 (`0 sorry`) — Stage-8 Bit Forcing `(b2..b8) = (1, 0, 1, 0, 1, 0, 0)` for `k0 % 1792 = 834` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod1792_834_forces_b2_to_b8
    (b : Nat → Bool) (k0 : Nat)
    (hMod1792 : k0 % 1792 = 834)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = true ∧ b (k0 + 3) = false ∧ b (k0 + 4) = true ∧
    b (k0 + 5) = false ∧ b (k0 + 6) = true ∧ b (k0 + 7) = false ∧
    b (k0 + 8) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod448_386_forces_b2_to_b7 b k0 (by omega) hSurv with ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩
  have hInit := postFaultInit15_386_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7
  have hVec := postFaultVec15_eq_reconLeft b k0 (postFaultInit15_386 (b (k0 + 8))) hEven hTri hz1 hInit (2 * k0 - 4) 8 (by omega)
  rw [postFaultVec15_386_mod_3584 (b (k0 + 8)) (2 * k0 - 4)] at hVec
  have hs7_1 : (postFaultVec15 (postFaultInit15_386 (b (k0 + 8))) ((2 * k0 - 4) % 3584)).v14 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 7).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 7 = (2 * k0 - 4) + 14 := by omega
    have hR : 7 + 1 = 8 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState15.v14 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hb8 : b (k0 + 8) = false := by
    have htm4 : (2 * k0 - 4) % 3584 = 1664 := by omega
    rw [htm4] at hs7_1; revert hs7_1
    generalize b (k0 + 8) = b8; cases b8 <;> decide
  exact ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
/-- **Section 2 Proof-Mined Theorem 70 (`0 sorry`) — Stage-8 Exclusion of `k0 % 3584 = 256` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod3584_256_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod3584 : k0 % 3584 = 256) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod448_256_forces_b2_to_b7 b k0 (by omega) hSurv with ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩
  have hInit := postFaultInit15_256_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7
  have hVec := postFaultVec15_eq_reconLeft b k0 (postFaultInit15_256 (b (k0 + 8))) hEven hTri hz1 hInit (2 * k0 - 4) 8 (by omega)
  rw [postFaultVec15_256_mod_7168 (b (k0 + 8)) (2 * k0 - 4)] at hVec
  have hs7_1 : (postFaultVec15 (postFaultInit15_256 (b (k0 + 8))) ((2 * k0 - 4) % 7168)).v14 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 7).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 7 = (2 * k0 - 4) + 14 := by omega
    have hR : 7 + 1 = 8 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState15.v14 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hs8_0 : (postFaultVec15 (postFaultInit15_256 (b (k0 + 8))) ((2 * k0 - 4) % 7168)).v15 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 8).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 8 = (2 * k0 - 4) + 15 := by omega
    have hR : 8 + 0 = 8 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState15.v15 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have htm4 : (2 * k0 - 4) % 7168 = 508 := by omega
  rw [htm4] at hs7_1 hs8_0; revert hs7_1 hs8_0
  generalize b (k0 + 8) = b8; cases b8 <;> decide

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
/-- **Section 2 Proof-Mined Theorem 71 (`0 sorry`) — Stage-8 Bit Forcing `(b2..b9) = (0, 0, 0, 0, 1, 0, 1, 0)` for `k0 % 3584 = 2048` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod3584_2048_forces_b2_to_b9
    (b : Nat → Bool) (k0 : Nat)
    (hMod3584 : k0 % 3584 = 2048)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = false ∧ b (k0 + 3) = false ∧ b (k0 + 4) = false ∧
    b (k0 + 5) = false ∧ b (k0 + 6) = true ∧ b (k0 + 7) = false ∧
    b (k0 + 8) = true ∧ b (k0 + 9) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM8 : (b (k0 + 8) && b (k0 + 9)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 8)
  rcases branch_c_delta3_mod448_256_forces_b2_to_b7 b k0 (by omega) hSurv with ⟨hb2, hb3, hb4, hb5, hb6, hb7⟩
  have hInit := postFaultInit15_256_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7
  have hVec := postFaultVec15_eq_reconLeft b k0 (postFaultInit15_256 (b (k0 + 8))) hEven hTri hz1 hInit (2 * k0 - 4) 8 (by omega)
  rw [postFaultVec15_256_mod_7168 (b (k0 + 8)) (2 * k0 - 4)] at hVec
  have hs7_1 : (postFaultVec15 (postFaultInit15_256 (b (k0 + 8))) ((2 * k0 - 4) % 7168)).v14 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 7).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 7 = (2 * k0 - 4) + 14 := by omega
    have hR : 7 + 1 = 8 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState15.v14 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hb8 : b (k0 + 8) = true := by
    have htm4 : (2 * k0 - 4) % 7168 = 4092 := by omega
    rw [htm4] at hs7_1; revert hs7_1
    generalize b (k0 + 8) = b8; cases b8 <;> decide
  have hb9 : b (k0 + 9) = false := by
    rw [hb8] at hGM8
    simpa using hGM8
  exact ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩

/-- **Section 2 Proof-Mined Theorem 72 (`0 sorry`) — 1785/1792 Exclusion of Even `k0` (3577/3584 = 99.80% of All `k0`) at `Δ_C = 3` (`M = 2 * k0 + 3`)**:
    Every `k0 : Nat` with `k0 % 896 ≠ 632`, `k0 % 1792 ≠ 834`, and `k0 % 3584 ≠ 2048`
    (1,785 out of 1,792 even residue classes mod 3584, or 3,577 out of 3,584 = 99.80% of all `k0 : Nat`)
    is unconditionally excluded within stage `s ≤ 8` at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod3584_1785_of_1792_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (h632 : k0 % 896 ≠ 632) (h834 : k0 % 1792 ≠ 834) (h2048 : k0 % 3584 ≠ 2048) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  by_cases h834_896 : k0 % 896 = 834
  · have h1730 : k0 % 1792 = 1730 := by omega
    exact branch_c_delta3_mod1792_1730_exclusion b k0 h1730 hSurv
  · by_cases h256_1792 : k0 % 1792 = 256
    · have h256_3584 : k0 % 3584 = 256 := by omega
      exact branch_c_delta3_mod3584_256_exclusion b k0 h256_3584 hSurv
    · exact branch_c_delta3_mod1792_891_of_896_exclusion b k0 h632 h834_896 h256_1792 hSurv

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1.27 Stage-9 17-Diagonal Post-Fault Transducer (`PostFaultState17`) &
--       Complete Mod-112 Class 32 Exclusion + 3582/3584 (99.944%) Exclusion
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

theorem fastReconPair_succ (a : Nat → Bool) (d r : Nat) :
    fastReconPair a (d + 1) r =
      ((fastReconPair a d r).2,
       recoverLeftBit (fastReconPair a d r).2 (fastReconPair a d r).1 (fastReconPair a d (r + 1)).2) := by
  conv => lhs; unfold fastReconPair
  dsimp only
  rw [strictBool_eq]

/-- Single depth-step combinator on consecutive `(reconLeft a d r, reconLeft a (d+1) r)` pairs. -/
def stepReconPair (p0 p1 : Bool × Bool) : Bool × Bool :=
  match p0, p1 with
  | (vd, vd1), (_, vd1_next) =>
      strictBool (recoverLeftBit vd1 vd vd1_next) fun vd2 =>
      (vd1, vd2)

theorem stepReconPair_eq (a : Nat → Bool) (d r : Nat) :
    stepReconPair (fastReconPair a d r) (fastReconPair a d (r + 1)) =
      fastReconPair a (d + 1) r := rfl

/-- Strict uncurrying helper forcing all 8 `Bool` fields of a 4-tuple of pairs before continuing. -/
def strictQuad
    (q : (Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool))
    (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → α) : α :=
  match q with
  | ((a0, b0), (a1, b1), (a2, b2), (a3, b3)) =>
    strictBool a0 fun a0' =>
    strictBool b0 fun b0' =>
    strictBool a1 fun a1' =>
    strictBool b1 fun b1' =>
    strictBool a2 fun a2' =>
    strictBool b2 fun b2' =>
    strictBool a3 fun a3' =>
    strictBool b3 fun b3' =>
    f a0' b0' a1' b1' a2' b2' a3' b3'

theorem strictQuad_eq
    (q : (Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool))
    (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → α) :
    strictQuad q f =
      f q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1.1 q.2.2.1.2 q.2.2.2.1 q.2.2.2.2 := by
  rcases q with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
  unfold strictQuad
  dsimp only
  repeat rw [strictBool_eq]

/-- Depth-3 quadruple-row evaluator reducing `fastReconPair` evaluation from `O(2^d)` to `O(2^(d/3))`
    (`32` calls at `d = 15`, `128` calls at `d = 21`) with strict `Bool` memoization at every layer. -/
def fastReconQuad (a : Nat → Bool) :
    Nat → Nat → (Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool)
  | 0, r =>
      (fastReconPair a 0 r,
       fastReconPair a 0 (r + 1),
       fastReconPair a 0 (r + 2),
       fastReconPair a 0 (r + 3))
  | k + 1, r =>
      strictQuad (fastReconQuad a k r) fun a0 b0 a1 b1 a2 b2 a3 b3 =>
      strictQuad (fastReconQuad a k (r + 3)) fun _ _ a4 b4 a5 b5 _ b6 =>
      strictBool (recoverLeftBit b0 a0 b1) fun c0 =>
      strictBool (recoverLeftBit b1 a1 b2) fun c1 =>
      strictBool (recoverLeftBit b2 a2 b3) fun c2 =>
      strictBool (recoverLeftBit b3 a3 b4) fun c3 =>
      strictBool (recoverLeftBit b4 a4 b5) fun c4 =>
      strictBool (recoverLeftBit b5 a5 b6) fun c5 =>
      strictBool (recoverLeftBit c0 b0 c1) fun d0 =>
      strictBool (recoverLeftBit c1 b1 c2) fun d1 =>
      strictBool (recoverLeftBit c2 b2 c3) fun d2 =>
      strictBool (recoverLeftBit c3 b3 c4) fun d3 =>
      strictBool (recoverLeftBit c4 b4 c5) fun d4 =>
      strictBool (recoverLeftBit d0 c0 d1) fun e0 =>
      strictBool (recoverLeftBit d1 c1 d2) fun e1 =>
      strictBool (recoverLeftBit d2 c2 d3) fun e2 =>
      strictBool (recoverLeftBit d3 c3 d4) fun e3 =>
      ((d0, e0), (d1, e1), (d2, e2), (d3, e3))

theorem fastReconQuad_eq (a : Nat → Bool) :
    ∀ (k r : Nat), fastReconQuad a k r =
      (fastReconPair a (3 * k) r,
       fastReconPair a (3 * k) (r + 1),
       fastReconPair a (3 * k) (r + 2),
       fastReconPair a (3 * k) (r + 3))
  | 0, _ => rfl
  | k + 1, r => by
      unfold fastReconQuad
      rw [fastReconQuad_eq a k r, fastReconQuad_eq a k (r + 3)]
      rw [strictQuad_eq, strictQuad_eq]
      dsimp only
      repeat rw [strictBool_eq]
      have h4 : r + 3 + 1 = r + 4 := by omega
      have h5 : r + 3 + 2 = r + 5 := by omega
      have h6 : r + 3 + 3 = r + 6 := by omega
      have hd : 3 * (k + 1) = ((3 * k + 1) + 1) + 1 := by omega
      rw [h4, h5, h6, hd]
      repeat rw [fastReconPair_succ]

/-- Fast `O(2^(m/3))` evaluator for `reconLeft a (m + 1) 0`. -/
def fastReconAt (a : Nat → Bool) (m : Nat) : Bool :=
  strictQuad (fastReconQuad a (m / 3) 0) fun a0 b0 a1 b1 _ b2 _ _ =>
  if m % 3 = 0 then
    b0
  else if m % 3 = 1 then
    recoverLeftBit b0 a0 b1
  else
    let c0 := recoverLeftBit b0 a0 b1
    let c1 := recoverLeftBit b1 a1 b2
    recoverLeftBit c0 b0 c1

theorem fastReconAt_eq (a : Nat → Bool) (m : Nat) :
    reconLeft a (m + 1) 0 = fastReconAt a m := by
  rw [reconLeft_eq_fastReconPair_snd]
  unfold fastReconAt
  rw [fastReconQuad_eq a (m / 3) 0, strictQuad_eq]
  dsimp only
  by_cases hm0 : m % 3 = 0
  · rw [if_pos hm0]
    have hEq : 3 * (m / 3) = m := by omega
    rw [hEq]
  · rw [if_neg hm0]
    by_cases hm1 : m % 3 = 1
    · rw [if_pos hm1]
      have hEq : m = 3 * (m / 3) + 1 := by omega
      conv => lhs; rw [hEq]
      rw [fastReconPair_succ]
    · rw [if_neg hm1]
      have hEq : m = (3 * (m / 3) + 1) + 1 := by omega
      conv => lhs; rw [hEq]
      rw [fastReconPair_succ, fastReconPair_succ, fastReconPair_succ]

/-- 17-diagonal `r`-free post-fault state tracking `d + r = 2 * k0 + 5 .. 2 * k0 + 21` (Stage 9). -/
structure PostFaultState17 where
  v1 : Bool
  v2 : Bool
  v3 : Bool
  v4 : Bool
  v5 : Bool
  v6 : Bool
  v7 : Bool
  v8 : Bool
  v9 : Bool
  v10 : Bool
  v11 : Bool
  v12 : Bool
  v13 : Bool
  v14 : Bool
  v15 : Bool
  v16 : Bool
  v17 : Bool
  deriving DecidableEq, Repr

/-- Zero-parameter Stage-9 initial state for `k0 % 3584 = 2048` (`b2..b9 = (0, 0, 0, 0, 1, 0, 1, 0)`). -/
def postFaultInit17_2048 : PostFaultState17 :=
  ⟨true, false, true, false, true, false, true, false, true, true, false, false, false, true, false, true, false⟩

/-- Zero-parameter Stage-9 initial state for `k0 % 896 = 632` (`b2..b9 = (0, 1, 0, 1, 0, 0, 1, 0)`). -/
def postFaultInit17_632 : PostFaultState17 :=
  ⟨true, false, true, true, true, true, true, true, false, true, true, false, false, false, true, false, true⟩

/-- 1-parameter Stage-9 initial state for `k0 % 1792 = 834` (`b2..b8 = (1, 0, 1, 0, 1, 0, 0)`, parameterized by `b9 = b (k0 + 9)`). -/
def postFaultInit17_834 (b9 : Bool) : PostFaultState17 :=
  ⟨true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, !b9, b9⟩

def postFaultStep17 (t : Nat) (s : PostFaultState17) : PostFaultState17 :=
  match s with
  | ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17⟩ =>
    let r4 := 3 - (t % 4)
    let f0 := fastAltTri (t % 7) r4
    let f1 := !(fastAltTri ((t + 1) % 7) r4)
    strictBool (recoverLeftBit f1 f0 v1) fun n1 =>
    strictBool (recoverLeftBit n1 f1 v2) fun n2 =>
    strictBool (recoverLeftBit n2 n1 v3) fun n3 =>
    strictBool (recoverLeftBit n3 n2 v4) fun n4 =>
    strictBool (recoverLeftBit n4 n3 v5) fun n5 =>
    strictBool (recoverLeftBit n5 n4 v6) fun n6 =>
    strictBool (recoverLeftBit n6 n5 v7) fun n7 =>
    strictBool (recoverLeftBit n7 n6 v8) fun n8 =>
    strictBool (recoverLeftBit n8 n7 v9) fun n9 =>
    strictBool (recoverLeftBit n9 n8 v10) fun n10 =>
    strictBool (recoverLeftBit n10 n9 v11) fun n11 =>
    strictBool (recoverLeftBit n11 n10 v12) fun n12 =>
    strictBool (recoverLeftBit n12 n11 v13) fun n13 =>
    strictBool (recoverLeftBit n13 n12 v14) fun n14 =>
    strictBool (recoverLeftBit n14 n13 v15) fun n15 =>
    strictBool (recoverLeftBit n15 n14 v16) fun n16 =>
    strictBool (recoverLeftBit n16 n15 v17) fun n17 =>
    ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩

theorem postFaultStep17_eq (t : Nat) (s : PostFaultState17) :
    postFaultStep17 t s =
      let r4 := 3 - (t % 4)
      let f0 := alternatingTriangleValue (t % 7) r4
      let f1 := !(alternatingTriangleValue ((t + 1) % 7) r4)
      let n1 := recoverLeftBit f1 f0 s.v1
      let n2 := recoverLeftBit n1 f1 s.v2
      let n3 := recoverLeftBit n2 n1 s.v3
      let n4 := recoverLeftBit n3 n2 s.v4
      let n5 := recoverLeftBit n4 n3 s.v5
      let n6 := recoverLeftBit n5 n4 s.v6
      let n7 := recoverLeftBit n6 n5 s.v7
      let n8 := recoverLeftBit n7 n6 s.v8
      let n9 := recoverLeftBit n8 n7 s.v9
      let n10 := recoverLeftBit n9 n8 s.v10
      let n11 := recoverLeftBit n10 n9 s.v11
      let n12 := recoverLeftBit n11 n10 s.v12
      let n13 := recoverLeftBit n12 n11 s.v13
      let n14 := recoverLeftBit n13 n12 s.v14
      let n15 := recoverLeftBit n14 n13 s.v15
      let n16 := recoverLeftBit n15 n14 s.v16
      let n17 := recoverLeftBit n16 n15 s.v17
      ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := by
  rcases s with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17⟩
  unfold postFaultStep17
  dsimp only
  repeat rw [strictBool_eq]
  rw [fastAltTri_eq (t % 7) (3 - (t % 4)) (by omega) (by omega),
      fastAltTri_eq ((t + 1) % 7) (3 - (t % 4)) (by omega) (by omega)]

def postFaultVec17 (init : PostFaultState17) : Nat → PostFaultState17
  | 0 => init
  | t + 1 => postFaultStep17 t (postFaultVec17 init t)

theorem postFaultVec17_succ (init : PostFaultState17) (t : Nat) :
    postFaultVec17 init (t + 1) = postFaultStep17 t (postFaultVec17 init t) := rfl

theorem postFaultVec17_eq_reconLeft
    (b : Nat → Bool) (k0 : Nat) (init : PostFaultState17)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hInit : init =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4),
       reconLeft b 16 (2 * k0 + 4),
       reconLeft b 17 (2 * k0 + 4)⟩) :
    ∀ (t r : Nat), t + r = 2 * k0 + 4 →
      postFaultVec17 init t =
        ⟨reconLeft b (t + 1) r,
         reconLeft b (t + 2) r,
         reconLeft b (t + 3) r,
         reconLeft b (t + 4) r,
         reconLeft b (t + 5) r,
         reconLeft b (t + 6) r,
         reconLeft b (t + 7) r,
         reconLeft b (t + 8) r,
         reconLeft b (t + 9) r,
         reconLeft b (t + 10) r,
         reconLeft b (t + 11) r,
         reconLeft b (t + 12) r,
         reconLeft b (t + 13) r,
         reconLeft b (t + 14) r,
         reconLeft b (t + 15) r,
         reconLeft b (t + 16) r,
         reconLeft b (t + 17) r⟩
  | 0, r, hSum => by
      have hr : r = 2 * k0 + 4 := by omega
      subst hr
      simp only [Nat.zero_add]
      exact hInit
  | t + 1, r, hSum => by
      have hIH := postFaultVec17_eq_reconLeft b k0 init hEven hTri hz1 hInit t (r + 1) (by omega)
      dsimp only [postFaultVec17]
      rw [hIH, postFaultStep17_eq]
      dsimp only
      have hr4 : 3 - (t % 4) = r % 4 := by omega
      have hf0 : alternatingTriangleValue (t % 7) (3 - (t % 4)) = reconLeft b t r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four t r]
        exact (hTri t r (by omega)).symm
      have hf1 : (!alternatingTriangleValue ((t + 1) % 7) (3 - (t % 4))) = reconLeft b (t + 1) r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four (t + 1) r]
        exact (fault_line_exact_complement_all_d b k0 hEven hTri hz1 (t + 1) (by omega) r (by omega)).symm
      rw [hf0, hf1]
      rw [← reconLeft_succ_succ b t r]
      rw [← reconLeft_succ_succ b (t + 1) r]
      rw [← reconLeft_succ_succ b (t + 2) r]
      rw [← reconLeft_succ_succ b (t + 3) r]
      rw [← reconLeft_succ_succ b (t + 4) r]
      rw [← reconLeft_succ_succ b (t + 5) r]
      rw [← reconLeft_succ_succ b (t + 6) r]
      rw [← reconLeft_succ_succ b (t + 7) r]
      rw [← reconLeft_succ_succ b (t + 8) r]
      rw [← reconLeft_succ_succ b (t + 9) r]
      rw [← reconLeft_succ_succ b (t + 10) r]
      rw [← reconLeft_succ_succ b (t + 11) r]
      rw [← reconLeft_succ_succ b (t + 12) r]
      rw [← reconLeft_succ_succ b (t + 13) r]
      rw [← reconLeft_succ_succ b (t + 14) r]
      rw [← reconLeft_succ_succ b (t + 15) r]
      rw [← reconLeft_succ_succ b (t + 16) r]

theorem reconLeft_at_row_2k0_add_4_17 (b : Nat → Bool) (k0 m : Nat)
    (b2 b3 b4 b5 b6 b7 b8 b9 : Bool)
    (hb2 : b (k0 + 2) = b2) (hb3 : b (k0 + 3) = b3) (hb4 : b (k0 + 4) = b4)
    (hb5 : b (k0 + 5) = b5) (hb6 : b (k0 + 6) = b6) (hb7 : b (k0 + 7) = b7)
    (hb8 : b (k0 + 8) = b8) (hb9 : b (k0 + 9) = b9) (hm : m ≤ 16) :
    reconLeft b (m + 1) (2 * k0 + 4) =
      fastReconAt (fun i =>
        if i = 0 then b2
        else if i = 1 then b3
        else if i = 2 then b4
        else if i = 3 then b5
        else if i = 4 then b6
        else if i = 5 then b7
        else if i = 6 then b8
        else b9) m := by
  rw [← fastReconAt_eq]
  have hRow : 2 * k0 + 4 = 2 * (k0 + 2) + 0 := by omega
  rw [hRow, reconLeft_shift_even b (k0 + 2) (m + 1) 0]
  apply reconLeft_cone_locality
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hb2]
  · by_cases hi1 : i = 1
    · subst hi1; have hIdx : k0 + 2 + 1 = k0 + 3 := by omega
      simp [hIdx, hb3]
    · by_cases hi2 : i = 2
      · subst hi2; have hIdx : k0 + 2 + 2 = k0 + 4 := by omega
        simp [hIdx, hb4]
      · by_cases hi3 : i = 3
        · subst hi3; have hIdx : k0 + 2 + 3 = k0 + 5 := by omega
          simp [hIdx, hb5]
        · by_cases hi4 : i = 4
          · subst hi4; have hIdx : k0 + 2 + 4 = k0 + 6 := by omega
            simp [hIdx, hb6]
          · by_cases hi5 : i = 5
            · subst hi5; have hIdx : k0 + 2 + 5 = k0 + 7 := by omega
              simp [hIdx, hb7]
            · by_cases hi6 : i = 6
              · subst hi6; have hIdx : k0 + 2 + 6 = k0 + 8 := by omega
                simp [hIdx, hb8]
              · have hi7 : i = 7 := by omega
                subst hi7; have hIdx : k0 + 2 + 7 = k0 + 9 := by omega
                simp [hIdx, hb9]

theorem postFaultInit17_2048_eq (b : Nat → Bool) (k0 : Nat)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = false) (hb4 : b (k0 + 4) = false)
    (hb5 : b (k0 + 5) = false) (hb6 : b (k0 + 6) = true) (hb7 : b (k0 + 7) = false)
    (hb8 : b (k0 + 8) = true) (hb9 : b (k0 + 9) = false) :
    postFaultInit17_2048 =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4),
       reconLeft b 16 (2 * k0 + 4),
       reconLeft b 17 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_17 b k0 0 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 1 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 2 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 3 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 4 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 5 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 6 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 7 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 8 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 9 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 10 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 11 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 12 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 13 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 14 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 15 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 16 false false false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega)]
  decide

theorem postFaultInit17_632_eq (b : Nat → Bool) (k0 : Nat)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false)
    (hb5 : b (k0 + 5) = true) (hb6 : b (k0 + 6) = false) (hb7 : b (k0 + 7) = false)
    (hb8 : b (k0 + 8) = true) (hb9 : b (k0 + 9) = false) :
    postFaultInit17_632 =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4),
       reconLeft b 16 (2 * k0 + 4),
       reconLeft b 17 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_17 b k0 0 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 1 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 2 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 3 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 4 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 5 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 6 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 7 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 8 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 9 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 10 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 11 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 12 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 13 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 14 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 15 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 16 false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 (by omega)]
  decide

theorem postFaultInit17_834_eq (b : Nat → Bool) (k0 : Nat)
    (hb2 : b (k0 + 2) = true) (hb3 : b (k0 + 3) = false) (hb4 : b (k0 + 4) = true)
    (hb5 : b (k0 + 5) = false) (hb6 : b (k0 + 6) = true) (hb7 : b (k0 + 7) = false)
    (hb8 : b (k0 + 8) = false) :
    postFaultInit17_834 (b (k0 + 9)) =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4),
       reconLeft b 16 (2 * k0 + 4),
       reconLeft b 17 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_17 b k0 0 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 1 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 2 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 3 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 4 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 5 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 6 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 7 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 8 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 9 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 10 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 11 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 12 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 13 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 14 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 15 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega),
      reconLeft_at_row_2k0_add_4_17 b k0 16 true false true false true false false (b (k0 + 9)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 rfl (by omega)]
  unfold postFaultInit17_834
  cases (b (k0 + 9)) <;> decide

theorem postFaultStep17_add_28 (t : Nat) (s : PostFaultState17) :
    postFaultStep17 (t + 28) s = postFaultStep17 t s := by
  rw [postFaultStep17_eq, postFaultStep17_eq]
  have h0 : (t + 28) % 7 = t % 7 := by omega
  have h1 : (t + 28 + 1) % 7 = (t + 1) % 7 := by omega
  have h4 : (t + 28) % 4 = t % 4 := by omega
  rw [h0, h1, h4]

theorem postFaultStep17_add_224 (t : Nat) (s : PostFaultState17) :
    postFaultStep17 (t + 224) s = postFaultStep17 t s := by
  have h224 : t + 224 = (((((((t + 28) + 28) + 28) + 28) + 28) + 28) + 28) + 28 := by omega
  rw [h224]
  repeat rw [postFaultStep17_add_28]

theorem postFaultStep17_add_896 (t : Nat) (s : PostFaultState17) :
    postFaultStep17 (t + 896) s = postFaultStep17 t s := by
  have h896 : t + 896 = (((t + 224) + 224) + 224) + 224 := by omega
  rw [h896]
  repeat rw [postFaultStep17_add_224]

theorem postFaultStep17_add_1792 (t : Nat) (s : PostFaultState17) :
    postFaultStep17 (t + 1792) s = postFaultStep17 t s := by
  have h1792 : t + 1792 = (t + 896) + 896 := by omega
  rw [h1792]
  repeat rw [postFaultStep17_add_896]

theorem postFaultStep17_add_3584 (t : Nat) (s : PostFaultState17) :
    postFaultStep17 (t + 3584) s = postFaultStep17 t s := by
  have h3584 : t + 3584 = (t + 1792) + 1792 := by omega
  rw [h3584]
  repeat rw [postFaultStep17_add_1792]

theorem postFaultStep17_add_7168 (t : Nat) (s : PostFaultState17) :
    postFaultStep17 (t + 7168) s = postFaultStep17 t s := by
  have h7168 : t + 7168 = (t + 3584) + 3584 := by omega
  rw [h7168]
  repeat rw [postFaultStep17_add_3584]

theorem postFaultVec17_add_period (init : PostFaultState17) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState17), postFaultStep17 (t + P) s = postFaultStep17 t s)
    (hBase : postFaultVec17 init P = postFaultVec17 init 0) :
    ∀ (t : Nat), postFaultVec17 init (t + P) = postFaultVec17 init t
  | 0 => by
      rw [Nat.zero_add]
      exact hBase
  | t + 1 => by
      have hL : (t + 1) + P = (t + P) + 1 := by omega
      rw [hL, postFaultVec17_succ init (t + P), postFaultVec17_succ init t]
      rw [postFaultVec17_add_period init P hStep hBase t, hStep t]

theorem postFaultVec17_add_period_mul (init : PostFaultState17) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState17), postFaultStep17 (t + P) s = postFaultStep17 t s)
    (hBase : postFaultVec17 init P = postFaultVec17 init 0) (t0 : Nat) :
    ∀ (q : Nat), postFaultVec17 init (t0 + P * q) = postFaultVec17 init t0
  | 0 => rfl
  | q + 1 => by
      have hAdd : t0 + P * (q + 1) = (t0 + P * q) + P := by
        rw [Nat.mul_succ, Nat.add_assoc]
      rw [hAdd, postFaultVec17_add_period init P hStep hBase (t0 + P * q),
          postFaultVec17_add_period_mul init P hStep hBase t0 q]

theorem postFaultVec17_mod_period (init : PostFaultState17) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState17), postFaultStep17 (t + P) s = postFaultStep17 t s)
    (hBase : postFaultVec17 init P = postFaultVec17 init 0) (t : Nat) :
    postFaultVec17 init t = postFaultVec17 init (t % P) := by
  have hDecomp : t = t % P + P * (t / P) := (Nat.mod_add_div t P).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec17_add_period_mul init P hStep hBase (t % P) (t / P)

set_option maxRecDepth 500000 in
set_option maxHeartbeats 4800000 in
theorem postFaultVec17_2048_base :
    postFaultVec17 postFaultInit17_2048 7168 = postFaultVec17 postFaultInit17_2048 0 := by
  decide

theorem postFaultVec17_2048_mod_7168 (t : Nat) :
    postFaultVec17 postFaultInit17_2048 t =
      postFaultVec17 postFaultInit17_2048 (t % 7168) :=
  postFaultVec17_mod_period postFaultInit17_2048 7168 postFaultStep17_add_7168
    postFaultVec17_2048_base t

set_option maxRecDepth 500000 in
set_option maxHeartbeats 4800000 in
theorem postFaultVec17_632_base :
    postFaultVec17 postFaultInit17_632 7168 = postFaultVec17 postFaultInit17_632 0 := by
  decide

theorem postFaultVec17_632_mod_7168 (t : Nat) :
    postFaultVec17 postFaultInit17_632 t =
      postFaultVec17 postFaultInit17_632 (t % 7168) :=
  postFaultVec17_mod_period postFaultInit17_632 7168 postFaultStep17_add_7168
    postFaultVec17_632_base t

set_option maxRecDepth 500000 in
set_option maxHeartbeats 4800000 in
theorem postFaultVec17_834_base (b9 : Bool) :
    postFaultVec17 (postFaultInit17_834 b9) 7168 = postFaultVec17 (postFaultInit17_834 b9) 0 := by
  cases b9 <;> decide

theorem postFaultVec17_834_mod_7168 (b9 : Bool) (t : Nat) :
    postFaultVec17 (postFaultInit17_834 b9) t =
      postFaultVec17 (postFaultInit17_834 b9) (t % 7168) :=
  postFaultVec17_mod_period (postFaultInit17_834 b9) 7168 postFaultStep17_add_7168
    (postFaultVec17_834_base b9) t

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
/-- **Section 2 Proof-Mined Theorem 73 (`0 sorry`) — Stage-9 Exclusion of `k0 % 3584 = 2048` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod3584_2048_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod3584 : k0 % 3584 = 2048) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod3584_2048_forces_b2_to_b9 b k0 hMod3584 hSurv with
    ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
  have hInit := postFaultInit17_2048_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9
  have hVec := postFaultVec17_eq_reconLeft b k0 postFaultInit17_2048 hEven hTri hz1 hInit (2 * k0 - 5) 9 (by omega)
  rw [postFaultVec17_2048_mod_7168 (2 * k0 - 5)] at hVec
  have hs9_0 : (postFaultVec17 postFaultInit17_2048 ((2 * k0 - 5) % 7168)).v17 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 9).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 9 = (2 * k0 - 5) + 17 := by omega
    have hR : 9 + 0 = 9 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState17.v17 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have htm5 : (2 * k0 - 5) % 7168 = 4091 := by omega
  rw [htm5] at hs9_0; revert hs9_0
  decide

/-- **Section 2 Proof-Mined Theorem 74 (`0 sorry`) — Complete Unconditional Exclusion of `k0 % 112 = 32` at `Δ_C = 3` (`M = 2 * k0 + 3`)**: -/
theorem branch_c_delta3_mod112_32_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod112 : k0 % 112 = 32) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  by_cases h2048 : k0 % 3584 = 2048
  · exact branch_c_delta3_mod3584_2048_exclusion b k0 h2048 hSurv
  · exact branch_c_delta3_mod3584_1785_of_1792_exclusion b k0 (by omega) (by omega) h2048 hSurv

/-- **Section 2 Proof-Mined Theorem 75 (`0 sorry`) — 54/56 Mod-112 Exclusion at `Δ_C = 3` (`M = 2 * k0 + 3`)**:
    Every `k0 : Nat` with `k0 % 112 ≠ 50` and `k0 % 112 ≠ 72` (54 out of 56 even residue classes mod 112,
    or 110 out of 112 = 98.21% of all `k0 : Nat`) is unconditionally excluded within stage `s ≤ 9`! -/
theorem branch_c_delta3_mod112_54_of_56_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (h50 : k0 % 112 ≠ 50) (h72 : k0 % 112 ≠ 72) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  by_cases h32 : k0 % 112 = 32
  · exact branch_c_delta3_mod112_32_exclusion b k0 h32 hSurv
  · exact branch_c_delta3_mod112_53_of_56_exclusion b k0 h32 h50 h72 hSurv

/-- **Section 2 Proof-Mined Theorem 76 (`0 sorry`) — 222/224 Mod-448 Exclusion at `Δ_C = 3` (`M = 2 * k0 + 3`)**:
    Every `k0 : Nat` with `k0 % 448 ≠ 184` and `k0 % 448 ≠ 386` (222 out of 224 even residue classes mod 448,
    or 446 out of 448 = 99.55% of all `k0 : Nat`) is unconditionally excluded within stage `s ≤ 9`! -/
theorem branch_c_delta3_mod448_222_of_224_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (h184 : k0 % 448 ≠ 184) (h386 : k0 % 448 ≠ 386) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  by_cases h256 : k0 % 448 = 256
  · exact branch_c_delta3_mod112_32_exclusion b k0 (by omega) hSurv
  · exact branch_c_delta3_mod448_221_of_224_exclusion b k0 h184 h256 h386 hSurv

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
/-- **Section 2 Proof-Mined Theorem 77 (`0 sorry`) — Stage-8/9 Exclusion of `k0 % 3584 = 632` and `k0 % 1792 = 1528` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod3584_632_mod1792_1528_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod : k0 % 3584 = 632 ∨ k0 % 1792 = 1528) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod896_632_forces_b2_to_b9 b k0 (by omega) hSurv with
    ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
  have hInit := postFaultInit17_632_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9
  have hVec := postFaultVec17_eq_reconLeft b k0 postFaultInit17_632 hEven hTri hz1 hInit (2 * k0 - 5) 9 (by omega)
  rw [postFaultVec17_632_mod_7168 (2 * k0 - 5)] at hVec
  have hs8_1 : (postFaultVec17 postFaultInit17_632 ((2 * k0 - 5) % 7168)).v16 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 8).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 8 = (2 * k0 - 5) + 16 := by omega
    have hR : 8 + 1 = 9 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState17.v16 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hs9_0 : (postFaultVec17 postFaultInit17_632 ((2 * k0 - 5) % 7168)).v17 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 9).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 9 = (2 * k0 - 5) + 17 := by omega
    have hR : 9 + 0 = 9 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState17.v17 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hCases : (2 * k0 - 5) % 7168 = 1259 ∨ (2 * k0 - 5) % 7168 = 3051 ∨ (2 * k0 - 5) % 7168 = 6635 := by omega
  rcases hCases with h1259 | h3051 | h6635
  · rw [h1259] at hs9_0; revert hs9_0; decide
  · rw [h3051] at hs8_1; revert hs8_1; decide
  · rw [h6635] at hs8_1; revert hs8_1; decide

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
/-- **Section 2 Proof-Mined Theorem 78 (`0 sorry`) — Stage-9 Exclusion of `k0 % 3584 = 834` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod3584_834_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod3584 : k0 % 3584 = 834) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod1792_834_forces_b2_to_b8 b k0 (by omega) hSurv with
    ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩
  have hInit := postFaultInit17_834_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7 hb8
  have hVec := postFaultVec17_eq_reconLeft b k0 (postFaultInit17_834 (b (k0 + 9))) hEven hTri hz1 hInit (2 * k0 - 5) 9 (by omega)
  rw [postFaultVec17_834_mod_7168 (b (k0 + 9)) (2 * k0 - 5)] at hVec
  have hs8_1 : (postFaultVec17 (postFaultInit17_834 (b (k0 + 9))) ((2 * k0 - 5) % 7168)).v16 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 8).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 8 = (2 * k0 - 5) + 16 := by omega
    have hR : 8 + 1 = 9 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState17.v16 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hs9_0 : (postFaultVec17 (postFaultInit17_834 (b (k0 + 9))) ((2 * k0 - 5) % 7168)).v17 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 9).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 9 = (2 * k0 - 5) + 17 := by omega
    have hR : 9 + 0 = 9 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState17.v17 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have htm5 : (2 * k0 - 5) % 7168 = 1663 := by omega
  rw [htm5] at hs8_1 hs9_0; revert hs8_1 hs9_0
  generalize b (k0 + 9) = b9; cases b9 <;> decide

/-- **Section 2 Proof-Mined Theorem 79 (`0 sorry`) — 1790/1792 Exclusion of Even `k0` (3582/3584 = 99.944% of All `k0`) at `Δ_C = 3` (`M = 2 * k0 + 3`)**:
    Every `k0 : Nat` with `k0 % 3584 ≠ 2424` and `k0 % 3584 ≠ 2626`
    (1,790 out of 1,792 even residue classes mod 3584, or 3,582 out of 3,584 = 99.944% of all `k0 : Nat`)
    is unconditionally excluded within stage `s ≤ 9` at `M = 2 * k0 + 3`! -/
theorem branch_c_delta3_mod3584_1790_of_1792_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (h2424 : k0 % 3584 ≠ 2424) (h2626 : k0 % 3584 ≠ 2626) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  by_cases h632 : k0 % 896 = 632
  · have hCases : k0 % 3584 = 632 ∨ k0 % 1792 = 1528 := by omega
    exact branch_c_delta3_mod3584_632_mod1792_1528_exclusion b k0 hCases hSurv
  · by_cases h834 : k0 % 1792 = 834
    · have h834_3584 : k0 % 3584 = 834 := by omega
      exact branch_c_delta3_mod3584_834_exclusion b k0 h834_3584 hSurv
    · by_cases h2048 : k0 % 3584 = 2048
      · exact branch_c_delta3_mod3584_2048_exclusion b k0 h2048 hSurv
      · exact branch_c_delta3_mod3584_1785_of_1792_exclusion b k0 h632 h834 h2048 hSurv

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1.28 Stages 10–12 (`PostFaultState19`, `PostFaultState21`, `PostFaultState23`) &
--       Complete Unconditional Exclusion of `Δ_C = 3` (`branch_c_delta3_complete_exclusion`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

set_option maxRecDepth 250000 in
set_option maxHeartbeats 2400000 in
/-- **Section 2 Proof-Mined Theorem 80 (`0 sorry`) — Stage-9 Bit Forcing `(b2..b10) = (1, 0, 1, 0, 1, 0, 0, 1, 0)` for `k0 % 3584 = 2626` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod3584_2626_forces_b2_to_b10
    (b : Nat → Bool) (k0 : Nat)
    (hMod3584 : k0 % 3584 = 2626)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = true ∧ b (k0 + 3) = false ∧ b (k0 + 4) = true ∧
    b (k0 + 5) = false ∧ b (k0 + 6) = true ∧ b (k0 + 7) = false ∧
    b (k0 + 8) = false ∧ b (k0 + 9) = true ∧ b (k0 + 10) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM9 : (b (k0 + 9) && b (k0 + 10)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 9)
  rcases branch_c_delta3_mod1792_834_forces_b2_to_b8 b k0 (by omega) hSurv with
    ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩
  have hInit := postFaultInit17_834_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7 hb8
  have hVec := postFaultVec17_eq_reconLeft b k0 (postFaultInit17_834 (b (k0 + 9))) hEven hTri hz1 hInit (2 * k0 - 5) 9 (by omega)
  rw [postFaultVec17_834_mod_7168 (b (k0 + 9)) (2 * k0 - 5)] at hVec
  have hs9_0 : (postFaultVec17 (postFaultInit17_834 (b (k0 + 9))) ((2 * k0 - 5) % 7168)).v17 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 9).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 9 = (2 * k0 - 5) + 17 := by omega
    have hR : 9 + 0 = 9 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState17.v17 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hb9 : b (k0 + 9) = true := by
    have htm5 : (2 * k0 - 5) % 7168 = 5247 := by omega
    rw [htm5] at hs9_0; revert hs9_0
    generalize b (k0 + 9) = b9; cases b9 <;> decide
  have hb10 : b (k0 + 10) = false := by
    rw [hb9] at hGM9
    simpa using hGM9
  exact ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩

/-- 19-diagonal `r`-free post-fault state tracking `d + r = 2 * k0 + 5 .. 2 * k0 + 23` (Stage 10). -/
structure PostFaultState19 where
  v1 : Bool
  v2 : Bool
  v3 : Bool
  v4 : Bool
  v5 : Bool
  v6 : Bool
  v7 : Bool
  v8 : Bool
  v9 : Bool
  v10 : Bool
  v11 : Bool
  v12 : Bool
  v13 : Bool
  v14 : Bool
  v15 : Bool
  v16 : Bool
  v17 : Bool
  v18 : Bool
  v19 : Bool
  deriving DecidableEq, Repr

/-- 1-parameter Stage-10 initial state for `k0 % 3584 = 2424` (`b2..b9 = (0, 1, 0, 1, 0, 0, 1, 0)`, parameterized by `b10 = b (k0 + 10)`). -/
def postFaultInit19_2424 (b10 : Bool) : PostFaultState19 :=
  ⟨true, false, true, true, true, true, true, true, false, true, true, false, false, false, true, false, true, b10, true⟩

/-- Zero-parameter Stage-10 initial state for `k0 % 3584 = 2626` (`b2..b10 = (1, 0, 1, 0, 1, 0, 0, 1, 0)`). -/
def postFaultInit19_2626 : PostFaultState19 :=
  ⟨true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, true⟩

def postFaultStep19 (t : Nat) (s : PostFaultState19) : PostFaultState19 :=
  match s with
  | ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19⟩ =>
    let r4 := 3 - (t % 4)
    let f0 := fastAltTri (t % 7) r4
    let f1 := !(fastAltTri ((t + 1) % 7) r4)
    strictBool (recoverLeftBit f1 f0 v1) fun n1 =>
    strictBool (recoverLeftBit n1 f1 v2) fun n2 =>
    strictBool (recoverLeftBit n2 n1 v3) fun n3 =>
    strictBool (recoverLeftBit n3 n2 v4) fun n4 =>
    strictBool (recoverLeftBit n4 n3 v5) fun n5 =>
    strictBool (recoverLeftBit n5 n4 v6) fun n6 =>
    strictBool (recoverLeftBit n6 n5 v7) fun n7 =>
    strictBool (recoverLeftBit n7 n6 v8) fun n8 =>
    strictBool (recoverLeftBit n8 n7 v9) fun n9 =>
    strictBool (recoverLeftBit n9 n8 v10) fun n10 =>
    strictBool (recoverLeftBit n10 n9 v11) fun n11 =>
    strictBool (recoverLeftBit n11 n10 v12) fun n12 =>
    strictBool (recoverLeftBit n12 n11 v13) fun n13 =>
    strictBool (recoverLeftBit n13 n12 v14) fun n14 =>
    strictBool (recoverLeftBit n14 n13 v15) fun n15 =>
    strictBool (recoverLeftBit n15 n14 v16) fun n16 =>
    strictBool (recoverLeftBit n16 n15 v17) fun n17 =>
    strictBool (recoverLeftBit n17 n16 v18) fun n18 =>
    strictBool (recoverLeftBit n18 n17 v19) fun n19 =>
    ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19⟩

theorem postFaultStep19_eq (t : Nat) (s : PostFaultState19) :
    postFaultStep19 t s =
      let r4 := 3 - (t % 4)
      let f0 := alternatingTriangleValue (t % 7) r4
      let f1 := !(alternatingTriangleValue ((t + 1) % 7) r4)
      let n1 := recoverLeftBit f1 f0 s.v1
      let n2 := recoverLeftBit n1 f1 s.v2
      let n3 := recoverLeftBit n2 n1 s.v3
      let n4 := recoverLeftBit n3 n2 s.v4
      let n5 := recoverLeftBit n4 n3 s.v5
      let n6 := recoverLeftBit n5 n4 s.v6
      let n7 := recoverLeftBit n6 n5 s.v7
      let n8 := recoverLeftBit n7 n6 s.v8
      let n9 := recoverLeftBit n8 n7 s.v9
      let n10 := recoverLeftBit n9 n8 s.v10
      let n11 := recoverLeftBit n10 n9 s.v11
      let n12 := recoverLeftBit n11 n10 s.v12
      let n13 := recoverLeftBit n12 n11 s.v13
      let n14 := recoverLeftBit n13 n12 s.v14
      let n15 := recoverLeftBit n14 n13 s.v15
      let n16 := recoverLeftBit n15 n14 s.v16
      let n17 := recoverLeftBit n16 n15 s.v17
      let n18 := recoverLeftBit n17 n16 s.v18
      let n19 := recoverLeftBit n18 n17 s.v19
      ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19⟩ := by
  rcases s with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19⟩
  unfold postFaultStep19
  dsimp only
  repeat rw [strictBool_eq]
  rw [fastAltTri_eq (t % 7) (3 - (t % 4)) (by omega) (by omega),
      fastAltTri_eq ((t + 1) % 7) (3 - (t % 4)) (by omega) (by omega)]

def postFaultVec19 (init : PostFaultState19) : Nat → PostFaultState19
  | 0 => init
  | t + 1 => postFaultStep19 t (postFaultVec19 init t)

theorem postFaultVec19_succ (init : PostFaultState19) (t : Nat) :
    postFaultVec19 init (t + 1) = postFaultStep19 t (postFaultVec19 init t) := rfl

theorem postFaultVec19_eq_reconLeft
    (b : Nat → Bool) (k0 : Nat) (init : PostFaultState19)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hInit : init =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4),
       reconLeft b 16 (2 * k0 + 4),
       reconLeft b 17 (2 * k0 + 4),
       reconLeft b 18 (2 * k0 + 4),
       reconLeft b 19 (2 * k0 + 4)⟩) :
    ∀ (t r : Nat), t + r = 2 * k0 + 4 →
      postFaultVec19 init t =
        ⟨reconLeft b (t + 1) r,
         reconLeft b (t + 2) r,
         reconLeft b (t + 3) r,
         reconLeft b (t + 4) r,
         reconLeft b (t + 5) r,
         reconLeft b (t + 6) r,
         reconLeft b (t + 7) r,
         reconLeft b (t + 8) r,
         reconLeft b (t + 9) r,
         reconLeft b (t + 10) r,
         reconLeft b (t + 11) r,
         reconLeft b (t + 12) r,
         reconLeft b (t + 13) r,
         reconLeft b (t + 14) r,
         reconLeft b (t + 15) r,
         reconLeft b (t + 16) r,
         reconLeft b (t + 17) r,
         reconLeft b (t + 18) r,
         reconLeft b (t + 19) r⟩
  | 0, r, hSum => by
      have hr : r = 2 * k0 + 4 := by omega
      subst hr
      simp only [Nat.zero_add]
      exact hInit
  | t + 1, r, hSum => by
      have hIH := postFaultVec19_eq_reconLeft b k0 init hEven hTri hz1 hInit t (r + 1) (by omega)
      dsimp only [postFaultVec19]
      rw [hIH, postFaultStep19_eq]
      dsimp only
      have hr4 : 3 - (t % 4) = r % 4 := by omega
      have hf0 : alternatingTriangleValue (t % 7) (3 - (t % 4)) = reconLeft b t r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four t r]
        exact (hTri t r (by omega)).symm
      have hf1 : (!alternatingTriangleValue ((t + 1) % 7) (3 - (t % 4))) = reconLeft b (t + 1) r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four (t + 1) r]
        exact (fault_line_exact_complement_all_d b k0 hEven hTri hz1 (t + 1) (by omega) r (by omega)).symm
      rw [hf0, hf1]
      rw [← reconLeft_succ_succ b t r]
      rw [← reconLeft_succ_succ b (t + 1) r]
      rw [← reconLeft_succ_succ b (t + 2) r]
      rw [← reconLeft_succ_succ b (t + 3) r]
      rw [← reconLeft_succ_succ b (t + 4) r]
      rw [← reconLeft_succ_succ b (t + 5) r]
      rw [← reconLeft_succ_succ b (t + 6) r]
      rw [← reconLeft_succ_succ b (t + 7) r]
      rw [← reconLeft_succ_succ b (t + 8) r]
      rw [← reconLeft_succ_succ b (t + 9) r]
      rw [← reconLeft_succ_succ b (t + 10) r]
      rw [← reconLeft_succ_succ b (t + 11) r]
      rw [← reconLeft_succ_succ b (t + 12) r]
      rw [← reconLeft_succ_succ b (t + 13) r]
      rw [← reconLeft_succ_succ b (t + 14) r]
      rw [← reconLeft_succ_succ b (t + 15) r]
      rw [← reconLeft_succ_succ b (t + 16) r]
      rw [← reconLeft_succ_succ b (t + 17) r]
      rw [← reconLeft_succ_succ b (t + 18) r]

theorem reconLeft_at_row_2k0_add_4_19 (b : Nat → Bool) (k0 m : Nat)
    (b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool)
    (hb2 : b (k0 + 2) = b2) (hb3 : b (k0 + 3) = b3) (hb4 : b (k0 + 4) = b4)
    (hb5 : b (k0 + 5) = b5) (hb6 : b (k0 + 6) = b6) (hb7 : b (k0 + 7) = b7)
    (hb8 : b (k0 + 8) = b8) (hb9 : b (k0 + 9) = b9) (hb10 : b (k0 + 10) = b10)
    (hm : m ≤ 18) :
    reconLeft b (m + 1) (2 * k0 + 4) =
      fastReconAt (fun i =>
        if i = 0 then b2
        else if i = 1 then b3
        else if i = 2 then b4
        else if i = 3 then b5
        else if i = 4 then b6
        else if i = 5 then b7
        else if i = 6 then b8
        else if i = 7 then b9
        else b10) m := by
  rw [← fastReconAt_eq]
  have hRow : 2 * k0 + 4 = 2 * (k0 + 2) + 0 := by omega
  rw [hRow, reconLeft_shift_even b (k0 + 2) (m + 1) 0]
  apply reconLeft_cone_locality
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hb2]
  · by_cases hi1 : i = 1
    · subst hi1; have hIdx : k0 + 2 + 1 = k0 + 3 := by omega
      simp [hIdx, hb3]
    · by_cases hi2 : i = 2
      · subst hi2; have hIdx : k0 + 2 + 2 = k0 + 4 := by omega
        simp [hIdx, hb4]
      · by_cases hi3 : i = 3
        · subst hi3; have hIdx : k0 + 2 + 3 = k0 + 5 := by omega
          simp [hIdx, hb5]
        · by_cases hi4 : i = 4
          · subst hi4; have hIdx : k0 + 2 + 4 = k0 + 6 := by omega
            simp [hIdx, hb6]
          · by_cases hi5 : i = 5
            · subst hi5; have hIdx : k0 + 2 + 5 = k0 + 7 := by omega
              simp [hIdx, hb7]
            · by_cases hi6 : i = 6
              · subst hi6; have hIdx : k0 + 2 + 6 = k0 + 8 := by omega
                simp [hIdx, hb8]
              · by_cases hi7 : i = 7
                · subst hi7; have hIdx : k0 + 2 + 7 = k0 + 9 := by omega
                  simp [hIdx, hb9]
                · have hi8 : i = 8 := by omega
                  subst hi8; have hIdx : k0 + 2 + 8 = k0 + 10 := by omega
                  simp [hIdx, hb10]

theorem postFaultInit19_2424_eq (b : Nat → Bool) (k0 : Nat)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false)
    (hb5 : b (k0 + 5) = true) (hb6 : b (k0 + 6) = false) (hb7 : b (k0 + 7) = false)
    (hb8 : b (k0 + 8) = true) (hb9 : b (k0 + 9) = false) :
    postFaultInit19_2424 (b (k0 + 10)) =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4),
       reconLeft b 16 (2 * k0 + 4),
       reconLeft b 17 (2 * k0 + 4),
       reconLeft b 18 (2 * k0 + 4),
       reconLeft b 19 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_19 b k0 0 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 1 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 2 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 3 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 4 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 5 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 6 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 7 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 8 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 9 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 10 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 11 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 12 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 13 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 14 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 15 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 16 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 17 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 18 false true false true false false true false (b (k0 + 10)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 rfl (by omega)]
  unfold postFaultInit19_2424
  cases (b (k0 + 10)) <;> decide

theorem postFaultInit19_2626_eq (b : Nat → Bool) (k0 : Nat)
    (hb2 : b (k0 + 2) = true) (hb3 : b (k0 + 3) = false) (hb4 : b (k0 + 4) = true)
    (hb5 : b (k0 + 5) = false) (hb6 : b (k0 + 6) = true) (hb7 : b (k0 + 7) = false)
    (hb8 : b (k0 + 8) = false) (hb9 : b (k0 + 9) = true) (hb10 : b (k0 + 10) = false) :
    postFaultInit19_2626 =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4),
       reconLeft b 16 (2 * k0 + 4),
       reconLeft b 17 (2 * k0 + 4),
       reconLeft b 18 (2 * k0 + 4),
       reconLeft b 19 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_19 b k0 0 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 1 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 2 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 3 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 4 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 5 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 6 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 7 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 8 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 9 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 10 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 11 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 12 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 13 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 14 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 15 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 16 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 17 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega),
      reconLeft_at_row_2k0_add_4_19 b k0 18 true false true false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 (by omega)]
  decide

theorem postFaultStep19_add_28 (t : Nat) (s : PostFaultState19) :
    postFaultStep19 (t + 28) s = postFaultStep19 t s := by
  rw [postFaultStep19_eq, postFaultStep19_eq]
  have h0 : (t + 28) % 7 = t % 7 := by omega
  have h1 : (t + 28 + 1) % 7 = (t + 1) % 7 := by omega
  have h4 : (t + 28) % 4 = t % 4 := by omega
  rw [h0, h1, h4]

theorem postFaultStep19_add_224 (t : Nat) (s : PostFaultState19) :
    postFaultStep19 (t + 224) s = postFaultStep19 t s := by
  have h224 : t + 224 = (((((((t + 28) + 28) + 28) + 28) + 28) + 28) + 28) + 28 := by omega
  rw [h224]
  repeat rw [postFaultStep19_add_28]

theorem postFaultStep19_add_896 (t : Nat) (s : PostFaultState19) :
    postFaultStep19 (t + 896) s = postFaultStep19 t s := by
  have h896 : t + 896 = (((t + 224) + 224) + 224) + 224 := by omega
  rw [h896]
  repeat rw [postFaultStep19_add_224]

theorem postFaultStep19_add_1792 (t : Nat) (s : PostFaultState19) :
    postFaultStep19 (t + 1792) s = postFaultStep19 t s := by
  have h1792 : t + 1792 = (t + 896) + 896 := by omega
  rw [h1792]
  repeat rw [postFaultStep19_add_896]

theorem postFaultStep19_add_3584 (t : Nat) (s : PostFaultState19) :
    postFaultStep19 (t + 3584) s = postFaultStep19 t s := by
  have h3584 : t + 3584 = (t + 1792) + 1792 := by omega
  rw [h3584]
  repeat rw [postFaultStep19_add_1792]

theorem postFaultStep19_add_7168 (t : Nat) (s : PostFaultState19) :
    postFaultStep19 (t + 7168) s = postFaultStep19 t s := by
  have h7168 : t + 7168 = (t + 3584) + 3584 := by omega
  rw [h7168]
  repeat rw [postFaultStep19_add_3584]

theorem postFaultStep19_add_14336 (t : Nat) (s : PostFaultState19) :
    postFaultStep19 (t + 14336) s = postFaultStep19 t s := by
  have h14336 : t + 14336 = (t + 7168) + 7168 := by omega
  rw [h14336]
  repeat rw [postFaultStep19_add_7168]

/-- 896-step strict jump operator capping `decide` recursion depth at 896. -/
@[inline] def strictState19 (s : PostFaultState19) (k : PostFaultState19 → PostFaultState19) : PostFaultState19 :=
  match s with
  | ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19⟩ =>
    k ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19⟩

theorem strictState19_eq (s : PostFaultState19) (k : PostFaultState19 → PostFaultState19) :
    strictState19 s k = k s := by
  rcases s with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19⟩
  rfl

def strictClone19 (s : PostFaultState19) : PostFaultState19 :=
  strictState19 s id

theorem strictClone19_eq (s : PostFaultState19) :
    strictClone19 s = s :=
  strictState19_eq s id

def postFaultJump896_19 (s : PostFaultState19) : PostFaultState19 :=
  strictClone19 (postFaultVec19 s 896)

def postFaultJump896Iter19 : Nat → PostFaultState19 → PostFaultState19
  | 0, s => s
  | q + 1, s => strictState19 (postFaultJump896_19 s) (postFaultJump896Iter19 q)

theorem postFaultJump896_19_eq (s : PostFaultState19) :
    postFaultJump896_19 s = postFaultVec19 s 896 :=
  strictClone19_eq (postFaultVec19 s 896)

theorem postFaultJump896Iter19_succ (q : Nat) (s : PostFaultState19) :
    postFaultJump896Iter19 (q + 1) s = postFaultJump896Iter19 q (postFaultJump896_19 s) :=
  strictState19_eq (postFaultJump896_19 s) (postFaultJump896Iter19 q)

theorem postFaultVec19_zero (init : PostFaultState19) :
    postFaultVec19 init 0 = init := rfl

theorem postFaultVec19_add_896_left (init : PostFaultState19) :
    ∀ (b : Nat), postFaultVec19 init (896 + b) = postFaultVec19 (postFaultJump896_19 init) b
  | 0 => by
      rw [Nat.add_zero, postFaultVec19_zero, postFaultJump896_19_eq]
  | b + 1 => by
      have hAdd : 896 + (b + 1) = (896 + b) + 1 := by omega
      have hComm : 896 + b = b + 896 := by omega
      rw [hAdd, postFaultVec19_succ, postFaultVec19_succ, postFaultVec19_add_896_left init b]
      rw [hComm, postFaultStep19_add_896 b]

theorem postFaultVec19_jump896Iter (r : Nat) :
    ∀ (q : Nat) (init : PostFaultState19),
      postFaultVec19 init (r + 896 * q) = postFaultVec19 (postFaultJump896Iter19 q init) r
  | 0, _ => rfl
  | q + 1, init => by
      have hSplit : r + 896 * (q + 1) = 896 + (r + 896 * q) := by omega
      rw [hSplit, postFaultVec19_add_896_left init (r + 896 * q),
          postFaultVec19_jump896Iter r q (postFaultJump896_19 init),
          postFaultJump896Iter19_succ q init]

theorem postFaultVec19_eq_jump896 (init : PostFaultState19) (t : Nat) :
    postFaultVec19 init t =
      postFaultVec19 (postFaultJump896Iter19 (t / 896) init) (t % 896) := by
  have hDecomp : t = t % 896 + 896 * (t / 896) := (Nat.mod_add_div t 896).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec19_jump896Iter (t % 896) (t / 896) init

theorem postFaultVec19_add_period (init : PostFaultState19) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState19), postFaultStep19 (t + P) s = postFaultStep19 t s)
    (hBase : postFaultVec19 init P = postFaultVec19 init 0) :
    ∀ (t : Nat), postFaultVec19 init (t + P) = postFaultVec19 init t
  | 0 => by
      rw [Nat.zero_add]
      exact hBase
  | t + 1 => by
      have hL : (t + 1) + P = (t + P) + 1 := by omega
      rw [hL, postFaultVec19_succ init (t + P), postFaultVec19_succ init t]
      rw [postFaultVec19_add_period init P hStep hBase t, hStep t]

theorem postFaultVec19_add_period_mul (init : PostFaultState19) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState19), postFaultStep19 (t + P) s = postFaultStep19 t s)
    (hBase : postFaultVec19 init P = postFaultVec19 init 0) (t0 : Nat) :
    ∀ (q : Nat), postFaultVec19 init (t0 + P * q) = postFaultVec19 init t0
  | 0 => rfl
  | q + 1 => by
      have hAdd : t0 + P * (q + 1) = (t0 + P * q) + P := by
        rw [Nat.mul_succ, Nat.add_assoc]
      rw [hAdd, postFaultVec19_add_period init P hStep hBase (t0 + P * q),
          postFaultVec19_add_period_mul init P hStep hBase t0 q]

theorem postFaultVec19_mod_period (init : PostFaultState19) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState19), postFaultStep19 (t + P) s = postFaultStep19 t s)
    (hBase : postFaultVec19 init P = postFaultVec19 init 0) (t : Nat) :
    postFaultVec19 init t = postFaultVec19 init (t % P) := by
  have hDecomp : t = t % P + P * (t / P) := (Nat.mod_add_div t P).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec19_add_period_mul init P hStep hBase (t % P) (t / P)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
theorem postFaultVec19_2424_base (b10 : Bool) :
    postFaultVec19 (postFaultInit19_2424 b10) 14336 = postFaultVec19 (postFaultInit19_2424 b10) 0 := by
  rw [postFaultVec19_eq_jump896 (postFaultInit19_2424 b10) 14336]
  cases b10 <;> decide

theorem postFaultVec19_2424_mod_14336 (b10 : Bool) (t : Nat) :
    postFaultVec19 (postFaultInit19_2424 b10) t =
      postFaultVec19 (postFaultInit19_2424 b10) (t % 14336) :=
  postFaultVec19_mod_period (postFaultInit19_2424 b10) 14336 postFaultStep19_add_14336
    (postFaultVec19_2424_base b10) t

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
theorem postFaultVec19_2626_base :
    postFaultVec19 postFaultInit19_2626 14336 = postFaultVec19 postFaultInit19_2626 0 := by
  rw [postFaultVec19_eq_jump896 postFaultInit19_2626 14336]
  decide

theorem postFaultVec19_2626_mod_14336 (t : Nat) :
    postFaultVec19 postFaultInit19_2626 t =
      postFaultVec19 postFaultInit19_2626 (t % 14336) :=
  postFaultVec19_mod_period postFaultInit19_2626 14336 postFaultStep19_add_14336
    postFaultVec19_2626_base t

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
/-- **Section 2 Proof-Mined Theorem 81 (`0 sorry`) — Stage-9/10 Exclusion of `k0 % 7168 = 6008` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod7168_6008_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod7168 : k0 % 7168 = 6008) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod896_632_forces_b2_to_b9 b k0 (by omega) hSurv with
    ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
  have hInit := postFaultInit19_2424_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9
  have hVec := postFaultVec19_eq_reconLeft b k0 (postFaultInit19_2424 (b (k0 + 10))) hEven hTri hz1 hInit (2 * k0 - 6) 10 (by omega)
  rw [postFaultVec19_2424_mod_14336 (b (k0 + 10)) (2 * k0 - 6)] at hVec
  have hs9_1 : (postFaultVec19 (postFaultInit19_2424 (b (k0 + 10))) ((2 * k0 - 6) % 14336)).v18 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 9).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 9 = (2 * k0 - 6) + 18 := by omega
    have hR : 9 + 1 = 10 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState19.v18 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hs10_0 : (postFaultVec19 (postFaultInit19_2424 (b (k0 + 10))) ((2 * k0 - 6) % 14336)).v19 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 10).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 10 = (2 * k0 - 6) + 19 := by omega
    have hR : 10 + 0 = 10 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState19.v19 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have htm6 : (2 * k0 - 6) % 14336 = 12010 := by omega
  rw [htm6, postFaultVec19_eq_jump896 (postFaultInit19_2424 (b (k0 + 10))) 12010] at hs9_1 hs10_0
  revert hs9_1 hs10_0
  generalize b (k0 + 10) = b10; cases b10 <;> decide

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
/-- **Section 2 Proof-Mined Theorem 82 (`0 sorry`) — Stage-9 Bit Forcing `(b2..b10) = (0, 1, 0, 1, 0, 0, 1, 0, 0)` for `k0 % 7168 = 2424` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod7168_2424_forces_b2_to_b10
    (b : Nat → Bool) (k0 : Nat)
    (hMod7168 : k0 % 7168 = 2424)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = false ∧ b (k0 + 3) = true ∧ b (k0 + 4) = false ∧
    b (k0 + 5) = true ∧ b (k0 + 6) = false ∧ b (k0 + 7) = false ∧
    b (k0 + 8) = true ∧ b (k0 + 9) = false ∧ b (k0 + 10) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod896_632_forces_b2_to_b9 b k0 (by omega) hSurv with
    ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
  have hInit := postFaultInit19_2424_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9
  have hVec := postFaultVec19_eq_reconLeft b k0 (postFaultInit19_2424 (b (k0 + 10))) hEven hTri hz1 hInit (2 * k0 - 6) 10 (by omega)
  rw [postFaultVec19_2424_mod_14336 (b (k0 + 10)) (2 * k0 - 6)] at hVec
  have hs9_1 : (postFaultVec19 (postFaultInit19_2424 (b (k0 + 10))) ((2 * k0 - 6) % 14336)).v18 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 9).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 9 = (2 * k0 - 6) + 18 := by omega
    have hR : 9 + 1 = 10 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState19.v18 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hb10 : b (k0 + 10) = false := by
    have htm6 : (2 * k0 - 6) % 14336 = 4842 := by omega
    rw [htm6, postFaultVec19_eq_jump896 (postFaultInit19_2424 (b (k0 + 10))) 4842] at hs9_1
    revert hs9_1
    generalize b (k0 + 10) = b10; cases b10 <;> decide
  exact ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
/-- **Section 2 Proof-Mined Theorem 83 (`0 sorry`) — Stage-9 Exclusion of `k0 % 7168 = 6210` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod7168_6210_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod7168 : k0 % 7168 = 6210) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod3584_2626_forces_b2_to_b10 b k0 (by omega) hSurv with
    ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩
  have hInit := postFaultInit19_2626_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10
  have hVec := postFaultVec19_eq_reconLeft b k0 postFaultInit19_2626 hEven hTri hz1 hInit (2 * k0 - 6) 10 (by omega)
  rw [postFaultVec19_2626_mod_14336 (2 * k0 - 6)] at hVec
  have hs9_1 : (postFaultVec19 postFaultInit19_2626 ((2 * k0 - 6) % 14336)).v18 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 9).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 9 = (2 * k0 - 6) + 18 := by omega
    have hR : 9 + 1 = 10 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState19.v18 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have htm6 : (2 * k0 - 6) % 14336 = 12414 := by omega
  rw [htm6, postFaultVec19_eq_jump896 postFaultInit19_2626 12414] at hs9_1
  revert hs9_1
  decide

/-- 21-diagonal `r`-free post-fault state tracking `d + r = 2 * k0 + 5 .. 2 * k0 + 25` (Stage 11). -/
structure PostFaultState21 where
  v1 : Bool
  v2 : Bool
  v3 : Bool
  v4 : Bool
  v5 : Bool
  v6 : Bool
  v7 : Bool
  v8 : Bool
  v9 : Bool
  v10 : Bool
  v11 : Bool
  v12 : Bool
  v13 : Bool
  v14 : Bool
  v15 : Bool
  v16 : Bool
  v17 : Bool
  v18 : Bool
  v19 : Bool
  v20 : Bool
  v21 : Bool
  deriving DecidableEq, Repr

/-- 1-parameter Stage-11 initial state for `k0 % 7168 = 2424` (`b2..b10 = (0, 1, 0, 1, 0, 0, 1, 0, 0)`, parameterized by `b11 = b (k0 + 11)`). -/
def postFaultInit21_2424 (b11 : Bool) : PostFaultState21 :=
  ⟨true, false, true, true, true, true, true, true, false, true, true, false, false, false, true, false, true, false, true, !b11, !b11⟩

/-- 1-parameter Stage-11 initial state for `k0 % 7168 = 2626` (`b2..b10 = (1, 0, 1, 0, 1, 0, 0, 1, 0)`, parameterized by `b11 = b (k0 + 11)`). -/
def postFaultInit21_2626 (b11 : Bool) : PostFaultState21 :=
  ⟨true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, true, b11, !b11⟩

def postFaultStep21 (t : Nat) (s : PostFaultState21) : PostFaultState21 :=
  match s with
  | ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21⟩ =>
    let r4 := 3 - (t % 4)
    let f0 := fastAltTri (t % 7) r4
    let f1 := !(fastAltTri ((t + 1) % 7) r4)
    strictBool (recoverLeftBit f1 f0 v1) fun n1 =>
    strictBool (recoverLeftBit n1 f1 v2) fun n2 =>
    strictBool (recoverLeftBit n2 n1 v3) fun n3 =>
    strictBool (recoverLeftBit n3 n2 v4) fun n4 =>
    strictBool (recoverLeftBit n4 n3 v5) fun n5 =>
    strictBool (recoverLeftBit n5 n4 v6) fun n6 =>
    strictBool (recoverLeftBit n6 n5 v7) fun n7 =>
    strictBool (recoverLeftBit n7 n6 v8) fun n8 =>
    strictBool (recoverLeftBit n8 n7 v9) fun n9 =>
    strictBool (recoverLeftBit n9 n8 v10) fun n10 =>
    strictBool (recoverLeftBit n10 n9 v11) fun n11 =>
    strictBool (recoverLeftBit n11 n10 v12) fun n12 =>
    strictBool (recoverLeftBit n12 n11 v13) fun n13 =>
    strictBool (recoverLeftBit n13 n12 v14) fun n14 =>
    strictBool (recoverLeftBit n14 n13 v15) fun n15 =>
    strictBool (recoverLeftBit n15 n14 v16) fun n16 =>
    strictBool (recoverLeftBit n16 n15 v17) fun n17 =>
    strictBool (recoverLeftBit n17 n16 v18) fun n18 =>
    strictBool (recoverLeftBit n18 n17 v19) fun n19 =>
    strictBool (recoverLeftBit n19 n18 v20) fun n20 =>
    strictBool (recoverLeftBit n20 n19 v21) fun n21 =>
    ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21⟩

set_option maxHeartbeats 1600000 in
theorem postFaultStep21_eq (t : Nat) (s : PostFaultState21) :
    postFaultStep21 t s =
      let r4 := 3 - (t % 4)
      let f0 := alternatingTriangleValue (t % 7) r4
      let f1 := !(alternatingTriangleValue ((t + 1) % 7) r4)
      let n1 := recoverLeftBit f1 f0 s.v1
      let n2 := recoverLeftBit n1 f1 s.v2
      let n3 := recoverLeftBit n2 n1 s.v3
      let n4 := recoverLeftBit n3 n2 s.v4
      let n5 := recoverLeftBit n4 n3 s.v5
      let n6 := recoverLeftBit n5 n4 s.v6
      let n7 := recoverLeftBit n6 n5 s.v7
      let n8 := recoverLeftBit n7 n6 s.v8
      let n9 := recoverLeftBit n8 n7 s.v9
      let n10 := recoverLeftBit n9 n8 s.v10
      let n11 := recoverLeftBit n10 n9 s.v11
      let n12 := recoverLeftBit n11 n10 s.v12
      let n13 := recoverLeftBit n12 n11 s.v13
      let n14 := recoverLeftBit n13 n12 s.v14
      let n15 := recoverLeftBit n14 n13 s.v15
      let n16 := recoverLeftBit n15 n14 s.v16
      let n17 := recoverLeftBit n16 n15 s.v17
      let n18 := recoverLeftBit n17 n16 s.v18
      let n19 := recoverLeftBit n18 n17 s.v19
      let n20 := recoverLeftBit n19 n18 s.v20
      let n21 := recoverLeftBit n20 n19 s.v21
      ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21⟩ := by
  rcases s with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21⟩
  unfold postFaultStep21
  simp only [strictBool_eq]
  rw [fastAltTri_eq (t % 7) (3 - (t % 4)) (by omega) (by omega),
      fastAltTri_eq ((t + 1) % 7) (3 - (t % 4)) (by omega) (by omega)]

def postFaultVec21 (init : PostFaultState21) : Nat → PostFaultState21
  | 0 => init
  | t + 1 => postFaultStep21 t (postFaultVec21 init t)

theorem postFaultVec21_succ (init : PostFaultState21) (t : Nat) :
    postFaultVec21 init (t + 1) = postFaultStep21 t (postFaultVec21 init t) := rfl

set_option maxHeartbeats 1600000 in
theorem postFaultVec21_eq_reconLeft
    (b : Nat → Bool) (k0 : Nat) (init : PostFaultState21)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hInit : init =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4),
       reconLeft b 16 (2 * k0 + 4),
       reconLeft b 17 (2 * k0 + 4),
       reconLeft b 18 (2 * k0 + 4),
       reconLeft b 19 (2 * k0 + 4),
       reconLeft b 20 (2 * k0 + 4),
       reconLeft b 21 (2 * k0 + 4)⟩) :
    ∀ (t r : Nat), t + r = 2 * k0 + 4 →
      postFaultVec21 init t =
        ⟨reconLeft b (t + 1) r,
         reconLeft b (t + 2) r,
         reconLeft b (t + 3) r,
         reconLeft b (t + 4) r,
         reconLeft b (t + 5) r,
         reconLeft b (t + 6) r,
         reconLeft b (t + 7) r,
         reconLeft b (t + 8) r,
         reconLeft b (t + 9) r,
         reconLeft b (t + 10) r,
         reconLeft b (t + 11) r,
         reconLeft b (t + 12) r,
         reconLeft b (t + 13) r,
         reconLeft b (t + 14) r,
         reconLeft b (t + 15) r,
         reconLeft b (t + 16) r,
         reconLeft b (t + 17) r,
         reconLeft b (t + 18) r,
         reconLeft b (t + 19) r,
         reconLeft b (t + 20) r,
         reconLeft b (t + 21) r⟩
  | 0, r, hSum => by
      have hr : r = 2 * k0 + 4 := by omega
      subst hr
      simp only [Nat.zero_add]
      exact hInit
  | t + 1, r, hSum => by
      have hIH := postFaultVec21_eq_reconLeft b k0 init hEven hTri hz1 hInit t (r + 1) (by omega)
      dsimp only [postFaultVec21]
      rw [hIH, postFaultStep21_eq]
      dsimp only
      have hr4 : 3 - (t % 4) = r % 4 := by omega
      have hf0 : alternatingTriangleValue (t % 7) (3 - (t % 4)) = reconLeft b t r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four t r]
        exact (hTri t r (by omega)).symm
      have hf1 : (!alternatingTriangleValue ((t + 1) % 7) (3 - (t % 4))) = reconLeft b (t + 1) r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four (t + 1) r]
        exact (fault_line_exact_complement_all_d b k0 hEven hTri hz1 (t + 1) (by omega) r (by omega)).symm
      rw [hf0, hf1]
      rw [← reconLeft_succ_succ b t r]
      rw [← reconLeft_succ_succ b (t + 1) r]
      rw [← reconLeft_succ_succ b (t + 2) r]
      rw [← reconLeft_succ_succ b (t + 3) r]
      rw [← reconLeft_succ_succ b (t + 4) r]
      rw [← reconLeft_succ_succ b (t + 5) r]
      rw [← reconLeft_succ_succ b (t + 6) r]
      rw [← reconLeft_succ_succ b (t + 7) r]
      rw [← reconLeft_succ_succ b (t + 8) r]
      rw [← reconLeft_succ_succ b (t + 9) r]
      rw [← reconLeft_succ_succ b (t + 10) r]
      rw [← reconLeft_succ_succ b (t + 11) r]
      rw [← reconLeft_succ_succ b (t + 12) r]
      rw [← reconLeft_succ_succ b (t + 13) r]
      rw [← reconLeft_succ_succ b (t + 14) r]
      rw [← reconLeft_succ_succ b (t + 15) r]
      rw [← reconLeft_succ_succ b (t + 16) r]
      rw [← reconLeft_succ_succ b (t + 17) r]
      rw [← reconLeft_succ_succ b (t + 18) r]
      rw [← reconLeft_succ_succ b (t + 19) r]
      rw [← reconLeft_succ_succ b (t + 20) r]

theorem reconLeft_at_row_2k0_add_4_21 (b : Nat → Bool) (k0 m : Nat)
    (b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool)
    (hb2 : b (k0 + 2) = b2) (hb3 : b (k0 + 3) = b3) (hb4 : b (k0 + 4) = b4)
    (hb5 : b (k0 + 5) = b5) (hb6 : b (k0 + 6) = b6) (hb7 : b (k0 + 7) = b7)
    (hb8 : b (k0 + 8) = b8) (hb9 : b (k0 + 9) = b9) (hb10 : b (k0 + 10) = b10)
    (hb11 : b (k0 + 11) = b11)
    (hm : m ≤ 20) :
    reconLeft b (m + 1) (2 * k0 + 4) =
      fastReconAt (fun i =>
        if i = 0 then b2
        else if i = 1 then b3
        else if i = 2 then b4
        else if i = 3 then b5
        else if i = 4 then b6
        else if i = 5 then b7
        else if i = 6 then b8
        else if i = 7 then b9
        else if i = 8 then b10
        else b11) m := by
  rw [← fastReconAt_eq]
  have hRow : 2 * k0 + 4 = 2 * (k0 + 2) + 0 := by omega
  rw [hRow, reconLeft_shift_even b (k0 + 2) (m + 1) 0]
  apply reconLeft_cone_locality
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hb2]
  · by_cases hi1 : i = 1
    · subst hi1; have hIdx : k0 + 2 + 1 = k0 + 3 := by omega
      simp [hIdx, hb3]
    · by_cases hi2 : i = 2
      · subst hi2; have hIdx : k0 + 2 + 2 = k0 + 4 := by omega
        simp [hIdx, hb4]
      · by_cases hi3 : i = 3
        · subst hi3; have hIdx : k0 + 2 + 3 = k0 + 5 := by omega
          simp [hIdx, hb5]
        · by_cases hi4 : i = 4
          · subst hi4; have hIdx : k0 + 2 + 4 = k0 + 6 := by omega
            simp [hIdx, hb6]
          · by_cases hi5 : i = 5
            · subst hi5; have hIdx : k0 + 2 + 5 = k0 + 7 := by omega
              simp [hIdx, hb7]
            · by_cases hi6 : i = 6
              · subst hi6; have hIdx : k0 + 2 + 6 = k0 + 8 := by omega
                simp [hIdx, hb8]
              · by_cases hi7 : i = 7
                · subst hi7; have hIdx : k0 + 2 + 7 = k0 + 9 := by omega
                  simp [hIdx, hb9]
                · by_cases hi8 : i = 8
                  · subst hi8; have hIdx : k0 + 2 + 8 = k0 + 10 := by omega
                    simp [hIdx, hb10]
                  · have hi9 : i = 9 := by omega
                    subst hi9; have hIdx : k0 + 2 + 9 = k0 + 11 := by omega
                    simp [hIdx, hb11]

theorem postFaultInit21_2424_eq (b : Nat → Bool) (k0 : Nat)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false)
    (hb5 : b (k0 + 5) = true) (hb6 : b (k0 + 6) = false) (hb7 : b (k0 + 7) = false)
    (hb8 : b (k0 + 8) = true) (hb9 : b (k0 + 9) = false) (hb10 : b (k0 + 10) = false) :
    postFaultInit21_2424 (b (k0 + 11)) =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4),
       reconLeft b 16 (2 * k0 + 4),
       reconLeft b 17 (2 * k0 + 4),
       reconLeft b 18 (2 * k0 + 4),
       reconLeft b 19 (2 * k0 + 4),
       reconLeft b 20 (2 * k0 + 4),
       reconLeft b 21 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_21 b k0 0 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 1 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 2 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 3 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 4 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 5 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 6 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 7 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 8 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 9 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 10 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 11 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 12 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 13 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 14 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 15 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 16 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 17 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 18 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 19 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 20 false true false true false false true false false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega)]
  unfold postFaultInit21_2424
  cases (b (k0 + 11)) <;> decide

theorem postFaultInit21_2626_eq (b : Nat → Bool) (k0 : Nat)
    (hb2 : b (k0 + 2) = true) (hb3 : b (k0 + 3) = false) (hb4 : b (k0 + 4) = true)
    (hb5 : b (k0 + 5) = false) (hb6 : b (k0 + 6) = true) (hb7 : b (k0 + 7) = false)
    (hb8 : b (k0 + 8) = false) (hb9 : b (k0 + 9) = true) (hb10 : b (k0 + 10) = false) :
    postFaultInit21_2626 (b (k0 + 11)) =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4),
       reconLeft b 16 (2 * k0 + 4),
       reconLeft b 17 (2 * k0 + 4),
       reconLeft b 18 (2 * k0 + 4),
       reconLeft b 19 (2 * k0 + 4),
       reconLeft b 20 (2 * k0 + 4),
       reconLeft b 21 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_21 b k0 0 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 1 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 2 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 3 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 4 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 5 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 6 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 7 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 8 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 9 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 10 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 11 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 12 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 13 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 14 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 15 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 16 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 17 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 18 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 19 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega),
      reconLeft_at_row_2k0_add_4_21 b k0 20 true false true false true false false true false (b (k0 + 11)) hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 rfl (by omega)]
  unfold postFaultInit21_2626
  cases (b (k0 + 11)) <;> decide

theorem postFaultStep21_add_28 (t : Nat) (s : PostFaultState21) :
    postFaultStep21 (t + 28) s = postFaultStep21 t s := by
  rw [postFaultStep21_eq, postFaultStep21_eq]
  have h0 : (t + 28) % 7 = t % 7 := by omega
  have h1 : (t + 28 + 1) % 7 = (t + 1) % 7 := by omega
  have h4 : (t + 28) % 4 = t % 4 := by omega
  rw [h0, h1, h4]

theorem postFaultStep21_add_224 (t : Nat) (s : PostFaultState21) :
    postFaultStep21 (t + 224) s = postFaultStep21 t s := by
  have h224 : t + 224 = (((((((t + 28) + 28) + 28) + 28) + 28) + 28) + 28) + 28 := by omega
  rw [h224]
  repeat rw [postFaultStep21_add_28]

theorem postFaultStep21_add_896 (t : Nat) (s : PostFaultState21) :
    postFaultStep21 (t + 896) s = postFaultStep21 t s := by
  have h896 : t + 896 = (((t + 224) + 224) + 224) + 224 := by omega
  rw [h896]
  repeat rw [postFaultStep21_add_224]

theorem postFaultStep21_add_1792 (t : Nat) (s : PostFaultState21) :
    postFaultStep21 (t + 1792) s = postFaultStep21 t s := by
  have h1792 : t + 1792 = (t + 896) + 896 := by omega
  rw [h1792]
  repeat rw [postFaultStep21_add_896]

theorem postFaultStep21_add_3584 (t : Nat) (s : PostFaultState21) :
    postFaultStep21 (t + 3584) s = postFaultStep21 t s := by
  have h3584 : t + 3584 = (t + 1792) + 1792 := by omega
  rw [h3584]
  repeat rw [postFaultStep21_add_1792]

theorem postFaultStep21_add_7168 (t : Nat) (s : PostFaultState21) :
    postFaultStep21 (t + 7168) s = postFaultStep21 t s := by
  have h7168 : t + 7168 = (t + 3584) + 3584 := by omega
  rw [h7168]
  repeat rw [postFaultStep21_add_3584]

theorem postFaultStep21_add_14336 (t : Nat) (s : PostFaultState21) :
    postFaultStep21 (t + 14336) s = postFaultStep21 t s := by
  have h14336 : t + 14336 = (t + 7168) + 7168 := by omega
  rw [h14336]
  repeat rw [postFaultStep21_add_7168]

theorem postFaultStep21_add_28672 (t : Nat) (s : PostFaultState21) :
    postFaultStep21 (t + 28672) s = postFaultStep21 t s := by
  have h28672 : t + 28672 = (t + 14336) + 14336 := by omega
  rw [h28672]
  repeat rw [postFaultStep21_add_14336]

/-- 896-step strict jump operator capping `decide` recursion depth at 896. -/
@[inline] def strictState21 (s : PostFaultState21) (k : PostFaultState21 → PostFaultState21) : PostFaultState21 :=
  match s with
  | ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21⟩ =>
    k ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21⟩

theorem strictState21_eq (s : PostFaultState21) (k : PostFaultState21 → PostFaultState21) :
    strictState21 s k = k s := by
  rcases s with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21⟩
  rfl

def strictClone21 (s : PostFaultState21) : PostFaultState21 :=
  strictState21 s id

theorem strictClone21_eq (s : PostFaultState21) :
    strictClone21 s = s :=
  strictState21_eq s id

def postFaultJump896_21 (s : PostFaultState21) : PostFaultState21 :=
  strictClone21 (postFaultVec21 s 896)

def postFaultJump896Iter21 : Nat → PostFaultState21 → PostFaultState21
  | 0, s => s
  | q + 1, s => strictState21 (postFaultJump896_21 s) (postFaultJump896Iter21 q)

theorem postFaultJump896_21_eq (s : PostFaultState21) :
    postFaultJump896_21 s = postFaultVec21 s 896 :=
  strictClone21_eq (postFaultVec21 s 896)

theorem postFaultJump896Iter21_succ (q : Nat) (s : PostFaultState21) :
    postFaultJump896Iter21 (q + 1) s = postFaultJump896Iter21 q (postFaultJump896_21 s) :=
  strictState21_eq (postFaultJump896_21 s) (postFaultJump896Iter21 q)

theorem postFaultVec21_zero (init : PostFaultState21) :
    postFaultVec21 init 0 = init := rfl

theorem postFaultVec21_add_896_left (init : PostFaultState21) :
    ∀ (b : Nat), postFaultVec21 init (896 + b) = postFaultVec21 (postFaultJump896_21 init) b
  | 0 => by
      rw [Nat.add_zero, postFaultVec21_zero, postFaultJump896_21_eq]
  | b + 1 => by
      have hAdd : 896 + (b + 1) = (896 + b) + 1 := by omega
      have hComm : 896 + b = b + 896 := by omega
      rw [hAdd, postFaultVec21_succ, postFaultVec21_succ, postFaultVec21_add_896_left init b]
      rw [hComm, postFaultStep21_add_896 b]

theorem postFaultVec21_jump896Iter (r : Nat) :
    ∀ (q : Nat) (init : PostFaultState21),
      postFaultVec21 init (r + 896 * q) = postFaultVec21 (postFaultJump896Iter21 q init) r
  | 0, _ => rfl
  | q + 1, init => by
      have hSplit : r + 896 * (q + 1) = 896 + (r + 896 * q) := by omega
      rw [hSplit, postFaultVec21_add_896_left init (r + 896 * q),
          postFaultVec21_jump896Iter r q (postFaultJump896_21 init),
          postFaultJump896Iter21_succ q init]

theorem postFaultVec21_eq_jump896 (init : PostFaultState21) (t : Nat) :
    postFaultVec21 init t =
      postFaultVec21 (postFaultJump896Iter21 (t / 896) init) (t % 896) := by
  have hDecomp : t = t % 896 + 896 * (t / 896) := (Nat.mod_add_div t 896).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec21_jump896Iter (t % 896) (t / 896) init

theorem postFaultVec21_add_period (init : PostFaultState21) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState21), postFaultStep21 (t + P) s = postFaultStep21 t s)
    (hBase : postFaultVec21 init P = postFaultVec21 init 0) :
    ∀ (t : Nat), postFaultVec21 init (t + P) = postFaultVec21 init t
  | 0 => by
      rw [Nat.zero_add]
      exact hBase
  | t + 1 => by
      have hL : (t + 1) + P = (t + P) + 1 := by omega
      rw [hL, postFaultVec21_succ init (t + P), postFaultVec21_succ init t]
      rw [postFaultVec21_add_period init P hStep hBase t, hStep t]

theorem postFaultVec21_add_period_mul (init : PostFaultState21) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState21), postFaultStep21 (t + P) s = postFaultStep21 t s)
    (hBase : postFaultVec21 init P = postFaultVec21 init 0) (t0 : Nat) :
    ∀ (q : Nat), postFaultVec21 init (t0 + P * q) = postFaultVec21 init t0
  | 0 => rfl
  | q + 1 => by
      have hAdd : t0 + P * (q + 1) = (t0 + P * q) + P := by
        rw [Nat.mul_succ, Nat.add_assoc]
      rw [hAdd, postFaultVec21_add_period init P hStep hBase (t0 + P * q),
          postFaultVec21_add_period_mul init P hStep hBase t0 q]

theorem postFaultVec21_mod_period (init : PostFaultState21) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState21), postFaultStep21 (t + P) s = postFaultStep21 t s)
    (hBase : postFaultVec21 init P = postFaultVec21 init 0) (t : Nat) :
    postFaultVec21 init t = postFaultVec21 init (t % P) := by
  have hDecomp : t = t % P + P * (t / P) := (Nat.mod_add_div t P).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec21_add_period_mul init P hStep hBase (t % P) (t / P)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
theorem postFaultVec21_2424_base (b11 : Bool) :
    postFaultVec21 (postFaultInit21_2424 b11) 28672 = postFaultVec21 (postFaultInit21_2424 b11) 0 := by
  rw [postFaultVec21_eq_jump896 (postFaultInit21_2424 b11) 28672]
  cases b11 <;> decide

theorem postFaultVec21_2424_mod_28672 (b11 : Bool) (t : Nat) :
    postFaultVec21 (postFaultInit21_2424 b11) t =
      postFaultVec21 (postFaultInit21_2424 b11) (t % 28672) :=
  postFaultVec21_mod_period (postFaultInit21_2424 b11) 28672 postFaultStep21_add_28672
    (postFaultVec21_2424_base b11) t

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
theorem postFaultVec21_2626_base (b11 : Bool) :
    postFaultVec21 (postFaultInit21_2626 b11) 28672 = postFaultVec21 (postFaultInit21_2626 b11) 0 := by
  rw [postFaultVec21_eq_jump896 (postFaultInit21_2626 b11) 28672]
  cases b11 <;> decide

theorem postFaultVec21_2626_mod_28672 (b11 : Bool) (t : Nat) :
    postFaultVec21 (postFaultInit21_2626 b11) t =
      postFaultVec21 (postFaultInit21_2626 b11) (t % 28672) :=
  postFaultVec21_mod_period (postFaultInit21_2626 b11) 28672 postFaultStep21_add_28672
    (postFaultVec21_2626_base b11) t

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
/-- **Section 2 Proof-Mined Theorem 84 (`0 sorry`) — Stage-10/11 Exclusion of `k0 % 14336 = 2424` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod14336_2424_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod14336 : k0 % 14336 = 2424) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod7168_2424_forces_b2_to_b10 b k0 (by omega) hSurv with
    ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩
  have hInit := postFaultInit21_2424_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10
  have hVec := postFaultVec21_eq_reconLeft b k0 (postFaultInit21_2424 (b (k0 + 11))) hEven hTri hz1 hInit (2 * k0 - 7) 11 (by omega)
  rw [postFaultVec21_2424_mod_28672 (b (k0 + 11)) (2 * k0 - 7)] at hVec
  have hs10_1 : (postFaultVec21 (postFaultInit21_2424 (b (k0 + 11))) ((2 * k0 - 7) % 28672)).v20 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 10).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 10 = (2 * k0 - 7) + 20 := by omega
    have hR : 10 + 1 = 11 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState21.v20 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hs11_0 : (postFaultVec21 (postFaultInit21_2424 (b (k0 + 11))) ((2 * k0 - 7) % 28672)).v21 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 11).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 11 = (2 * k0 - 7) + 21 := by omega
    have hR : 11 + 0 = 11 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState21.v21 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have htm7 : (2 * k0 - 7) % 28672 = 4841 := by omega
  rw [htm7, postFaultVec21_eq_jump896 (postFaultInit21_2424 (b (k0 + 11))) 4841] at hs10_1 hs11_0
  revert hs10_1 hs11_0
  generalize b (k0 + 11) = b11; cases b11 <;> decide

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
/-- **Section 2 Proof-Mined Theorem 85 (`0 sorry`) — Stage-10 Bit Forcing `(b2..b12) = (0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0)` for `k0 % 14336 = 9592` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod14336_9592_forces_b2_to_b12
    (b : Nat → Bool) (k0 : Nat)
    (hMod14336 : k0 % 14336 = 9592)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = false ∧ b (k0 + 3) = true ∧ b (k0 + 4) = false ∧
    b (k0 + 5) = true ∧ b (k0 + 6) = false ∧ b (k0 + 7) = false ∧
    b (k0 + 8) = true ∧ b (k0 + 9) = false ∧ b (k0 + 10) = false ∧
    b (k0 + 11) = true ∧ b (k0 + 12) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM11 : (b (k0 + 11) && b (k0 + 12)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 11)
  rcases branch_c_delta3_mod7168_2424_forces_b2_to_b10 b k0 (by omega) hSurv with
    ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩
  have hInit := postFaultInit21_2424_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10
  have hVec := postFaultVec21_eq_reconLeft b k0 (postFaultInit21_2424 (b (k0 + 11))) hEven hTri hz1 hInit (2 * k0 - 7) 11 (by omega)
  rw [postFaultVec21_2424_mod_28672 (b (k0 + 11)) (2 * k0 - 7)] at hVec
  have hs10_1 : (postFaultVec21 (postFaultInit21_2424 (b (k0 + 11))) ((2 * k0 - 7) % 28672)).v20 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 10).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 10 = (2 * k0 - 7) + 20 := by omega
    have hR : 10 + 1 = 11 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState21.v20 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hb11 : b (k0 + 11) = true := by
    have htm7 : (2 * k0 - 7) % 28672 = 19177 := by omega
    rw [htm7, postFaultVec21_eq_jump896 (postFaultInit21_2424 (b (k0 + 11))) 19177] at hs10_1
    revert hs10_1
    generalize b (k0 + 11) = b11; cases b11 <;> decide
  have hb12 : b (k0 + 12) = false := by
    rw [hb11] at hGM11
    simpa using hGM11
  exact ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
/-- **Section 2 Proof-Mined Theorem 86 (`0 sorry`) — Stage-10/11 Exclusion of `k0 % 14336 = 9794` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod14336_9794_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod14336 : k0 % 14336 = 9794) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod3584_2626_forces_b2_to_b10 b k0 (by omega) hSurv with
    ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩
  have hInit := postFaultInit21_2626_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10
  have hVec := postFaultVec21_eq_reconLeft b k0 (postFaultInit21_2626 (b (k0 + 11))) hEven hTri hz1 hInit (2 * k0 - 7) 11 (by omega)
  rw [postFaultVec21_2626_mod_28672 (b (k0 + 11)) (2 * k0 - 7)] at hVec
  have hs10_1 : (postFaultVec21 (postFaultInit21_2626 (b (k0 + 11))) ((2 * k0 - 7) % 28672)).v20 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 10).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 10 = (2 * k0 - 7) + 20 := by omega
    have hR : 10 + 1 = 11 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState21.v20 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hs11_0 : (postFaultVec21 (postFaultInit21_2626 (b (k0 + 11))) ((2 * k0 - 7) % 28672)).v21 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 11).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 11 = (2 * k0 - 7) + 21 := by omega
    have hR : 11 + 0 = 11 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState21.v21 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have htm7 : (2 * k0 - 7) % 28672 = 19581 := by omega
  rw [htm7, postFaultVec21_eq_jump896 (postFaultInit21_2626 (b (k0 + 11))) 19581] at hs10_1 hs11_0
  revert hs10_1 hs11_0
  generalize b (k0 + 11) = b11; cases b11 <;> decide

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
/-- **Section 2 Proof-Mined Theorem 87 (`0 sorry`) — Stage-10 Bit Forcing `(b2..b12) = (1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0)` for `k0 % 14336 = 2626` at `M = 2 * k0 + 3`**: -/
theorem branch_c_delta3_mod14336_2626_forces_b2_to_b12
    (b : Nat → Bool) (k0 : Nat)
    (hMod14336 : k0 % 14336 = 2626)
    (hSurv : BranchCSurvives b (2 * k0 + 3) k0) :
    b (k0 + 2) = true ∧ b (k0 + 3) = false ∧ b (k0 + 4) = true ∧
    b (k0 + 5) = false ∧ b (k0 + 6) = true ∧ b (k0 + 7) = false ∧
    b (k0 + 8) = false ∧ b (k0 + 9) = true ∧ b (k0 + 10) = false ∧
    b (k0 + 11) = true ∧ b (k0 + 12) = false := by
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hGM11 : (b (k0 + 11) && b (k0 + 12)) = false := hSurv.2.2.2.2.2.2.2.1 (k0 + 11)
  rcases branch_c_delta3_mod3584_2626_forces_b2_to_b10 b k0 (by omega) hSurv with
    ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩
  have hInit := postFaultInit21_2626_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10
  have hVec := postFaultVec21_eq_reconLeft b k0 (postFaultInit21_2626 (b (k0 + 11))) hEven hTri hz1 hInit (2 * k0 - 7) 11 (by omega)
  rw [postFaultVec21_2626_mod_28672 (b (k0 + 11)) (2 * k0 - 7)] at hVec
  have hs10_1 : (postFaultVec21 (postFaultInit21_2626 (b (k0 + 11))) ((2 * k0 - 7) % 28672)).v20 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 10).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 10 = (2 * k0 - 7) + 20 := by omega
    have hR : 10 + 1 = 11 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState21.v20 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hb11 : b (k0 + 11) = true := by
    have htm7 : (2 * k0 - 7) % 28672 = 5245 := by omega
    rw [htm7, postFaultVec21_eq_jump896 (postFaultInit21_2626 (b (k0 + 11))) 5245] at hs10_1
    revert hs10_1
    generalize b (k0 + 11) = b11; cases b11 <;> decide
  have hb12 : b (k0 + 12) = false := by
    rw [hb11] at hGM11
    simpa using hGM11
  exact ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12⟩

/-- 23-diagonal `r`-free post-fault state tracking `d + r = 2 * k0 + 5 .. 2 * k0 + 27` (Stage 12). -/
structure PostFaultState23 where
  v1 : Bool
  v2 : Bool
  v3 : Bool
  v4 : Bool
  v5 : Bool
  v6 : Bool
  v7 : Bool
  v8 : Bool
  v9 : Bool
  v10 : Bool
  v11 : Bool
  v12 : Bool
  v13 : Bool
  v14 : Bool
  v15 : Bool
  v16 : Bool
  v17 : Bool
  v18 : Bool
  v19 : Bool
  v20 : Bool
  v21 : Bool
  v22 : Bool
  v23 : Bool
  deriving DecidableEq, Repr

/-- Zero-parameter Stage-12 initial state for `k0 % 14336 = 9592` (`b2..b12 = (0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0)`). -/
def postFaultInit23_9592 : PostFaultState23 :=
  ⟨true, false, true, true, true, true, true, true, false, true, true, false, false, false, true, false, true, false, true, false, false, false, true⟩

/-- Zero-parameter Stage-12 initial state for `k0 % 14336 = 2626` (`b2..b12 = (1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0)`). -/
def postFaultInit23_2626 : PostFaultState23 :=
  ⟨true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, false, true, true, false, false, true⟩

def postFaultStep23 (t : Nat) (s : PostFaultState23) : PostFaultState23 :=
  match s with
  | ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ =>
    let r4 := 3 - (t % 4)
    let f0 := fastAltTri (t % 7) r4
    let f1 := !(fastAltTri ((t + 1) % 7) r4)
    strictBool (recoverLeftBit f1 f0 v1) fun n1 =>
    strictBool (recoverLeftBit n1 f1 v2) fun n2 =>
    strictBool (recoverLeftBit n2 n1 v3) fun n3 =>
    strictBool (recoverLeftBit n3 n2 v4) fun n4 =>
    strictBool (recoverLeftBit n4 n3 v5) fun n5 =>
    strictBool (recoverLeftBit n5 n4 v6) fun n6 =>
    strictBool (recoverLeftBit n6 n5 v7) fun n7 =>
    strictBool (recoverLeftBit n7 n6 v8) fun n8 =>
    strictBool (recoverLeftBit n8 n7 v9) fun n9 =>
    strictBool (recoverLeftBit n9 n8 v10) fun n10 =>
    strictBool (recoverLeftBit n10 n9 v11) fun n11 =>
    strictBool (recoverLeftBit n11 n10 v12) fun n12 =>
    strictBool (recoverLeftBit n12 n11 v13) fun n13 =>
    strictBool (recoverLeftBit n13 n12 v14) fun n14 =>
    strictBool (recoverLeftBit n14 n13 v15) fun n15 =>
    strictBool (recoverLeftBit n15 n14 v16) fun n16 =>
    strictBool (recoverLeftBit n16 n15 v17) fun n17 =>
    strictBool (recoverLeftBit n17 n16 v18) fun n18 =>
    strictBool (recoverLeftBit n18 n17 v19) fun n19 =>
    strictBool (recoverLeftBit n19 n18 v20) fun n20 =>
    strictBool (recoverLeftBit n20 n19 v21) fun n21 =>
    strictBool (recoverLeftBit n21 n20 v22) fun n22 =>
    strictBool (recoverLeftBit n22 n21 v23) fun n23 =>
    ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23⟩

set_option maxHeartbeats 1600000 in
theorem postFaultStep23_eq (t : Nat) (s : PostFaultState23) :
    postFaultStep23 t s =
      let r4 := 3 - (t % 4)
      let f0 := alternatingTriangleValue (t % 7) r4
      let f1 := !(alternatingTriangleValue ((t + 1) % 7) r4)
      let n1 := recoverLeftBit f1 f0 s.v1
      let n2 := recoverLeftBit n1 f1 s.v2
      let n3 := recoverLeftBit n2 n1 s.v3
      let n4 := recoverLeftBit n3 n2 s.v4
      let n5 := recoverLeftBit n4 n3 s.v5
      let n6 := recoverLeftBit n5 n4 s.v6
      let n7 := recoverLeftBit n6 n5 s.v7
      let n8 := recoverLeftBit n7 n6 s.v8
      let n9 := recoverLeftBit n8 n7 s.v9
      let n10 := recoverLeftBit n9 n8 s.v10
      let n11 := recoverLeftBit n10 n9 s.v11
      let n12 := recoverLeftBit n11 n10 s.v12
      let n13 := recoverLeftBit n12 n11 s.v13
      let n14 := recoverLeftBit n13 n12 s.v14
      let n15 := recoverLeftBit n14 n13 s.v15
      let n16 := recoverLeftBit n15 n14 s.v16
      let n17 := recoverLeftBit n16 n15 s.v17
      let n18 := recoverLeftBit n17 n16 s.v18
      let n19 := recoverLeftBit n18 n17 s.v19
      let n20 := recoverLeftBit n19 n18 s.v20
      let n21 := recoverLeftBit n20 n19 s.v21
      let n22 := recoverLeftBit n21 n20 s.v22
      let n23 := recoverLeftBit n22 n21 s.v23
      ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23⟩ := by
  rcases s with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩
  unfold postFaultStep23
  simp only [strictBool_eq]
  rw [fastAltTri_eq (t % 7) (3 - (t % 4)) (by omega) (by omega),
      fastAltTri_eq ((t + 1) % 7) (3 - (t % 4)) (by omega) (by omega)]

def postFaultVec23 (init : PostFaultState23) : Nat → PostFaultState23
  | 0 => init
  | t + 1 => postFaultStep23 t (postFaultVec23 init t)

theorem postFaultVec23_succ (init : PostFaultState23) (t : Nat) :
    postFaultVec23 init (t + 1) = postFaultStep23 t (postFaultVec23 init t) := rfl

set_option maxHeartbeats 1600000 in
theorem postFaultVec23_eq_reconLeft
    (b : Nat → Bool) (k0 : Nat) (init : PostFaultState23)
    (hEven : k0 % 2 = 0)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hz1 : b (k0 + 1) = false)
    (hInit : init =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4),
       reconLeft b 16 (2 * k0 + 4),
       reconLeft b 17 (2 * k0 + 4),
       reconLeft b 18 (2 * k0 + 4),
       reconLeft b 19 (2 * k0 + 4),
       reconLeft b 20 (2 * k0 + 4),
       reconLeft b 21 (2 * k0 + 4),
       reconLeft b 22 (2 * k0 + 4),
       reconLeft b 23 (2 * k0 + 4)⟩) :
    ∀ (t r : Nat), t + r = 2 * k0 + 4 →
      postFaultVec23 init t =
        ⟨reconLeft b (t + 1) r,
         reconLeft b (t + 2) r,
         reconLeft b (t + 3) r,
         reconLeft b (t + 4) r,
         reconLeft b (t + 5) r,
         reconLeft b (t + 6) r,
         reconLeft b (t + 7) r,
         reconLeft b (t + 8) r,
         reconLeft b (t + 9) r,
         reconLeft b (t + 10) r,
         reconLeft b (t + 11) r,
         reconLeft b (t + 12) r,
         reconLeft b (t + 13) r,
         reconLeft b (t + 14) r,
         reconLeft b (t + 15) r,
         reconLeft b (t + 16) r,
         reconLeft b (t + 17) r,
         reconLeft b (t + 18) r,
         reconLeft b (t + 19) r,
         reconLeft b (t + 20) r,
         reconLeft b (t + 21) r,
         reconLeft b (t + 22) r,
         reconLeft b (t + 23) r⟩
  | 0, r, hSum => by
      have hr : r = 2 * k0 + 4 := by omega
      subst hr
      simp only [Nat.zero_add]
      exact hInit
  | t + 1, r, hSum => by
      have hIH := postFaultVec23_eq_reconLeft b k0 init hEven hTri hz1 hInit t (r + 1) (by omega)
      dsimp only [postFaultVec23]
      rw [hIH, postFaultStep23_eq]
      dsimp only
      have hr4 : 3 - (t % 4) = r % 4 := by omega
      have hf0 : alternatingTriangleValue (t % 7) (3 - (t % 4)) = reconLeft b t r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four t r]
        exact (hTri t r (by omega)).symm
      have hf1 : (!alternatingTriangleValue ((t + 1) % 7) (3 - (t % 4))) = reconLeft b (t + 1) r := by
        rw [hr4, ← alternatingTriangleValue_mod_seven_four (t + 1) r]
        exact (fault_line_exact_complement_all_d b k0 hEven hTri hz1 (t + 1) (by omega) r (by omega)).symm
      rw [hf0, hf1]
      rw [← reconLeft_succ_succ b t r]
      rw [← reconLeft_succ_succ b (t + 1) r]
      rw [← reconLeft_succ_succ b (t + 2) r]
      rw [← reconLeft_succ_succ b (t + 3) r]
      rw [← reconLeft_succ_succ b (t + 4) r]
      rw [← reconLeft_succ_succ b (t + 5) r]
      rw [← reconLeft_succ_succ b (t + 6) r]
      rw [← reconLeft_succ_succ b (t + 7) r]
      rw [← reconLeft_succ_succ b (t + 8) r]
      rw [← reconLeft_succ_succ b (t + 9) r]
      rw [← reconLeft_succ_succ b (t + 10) r]
      rw [← reconLeft_succ_succ b (t + 11) r]
      rw [← reconLeft_succ_succ b (t + 12) r]
      rw [← reconLeft_succ_succ b (t + 13) r]
      rw [← reconLeft_succ_succ b (t + 14) r]
      rw [← reconLeft_succ_succ b (t + 15) r]
      rw [← reconLeft_succ_succ b (t + 16) r]
      rw [← reconLeft_succ_succ b (t + 17) r]
      rw [← reconLeft_succ_succ b (t + 18) r]
      rw [← reconLeft_succ_succ b (t + 19) r]
      rw [← reconLeft_succ_succ b (t + 20) r]
      rw [← reconLeft_succ_succ b (t + 21) r]
      rw [← reconLeft_succ_succ b (t + 22) r]

theorem reconLeft_at_row_2k0_add_4_23 (b : Nat → Bool) (k0 m : Nat)
    (b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool)
    (hb2 : b (k0 + 2) = b2) (hb3 : b (k0 + 3) = b3) (hb4 : b (k0 + 4) = b4)
    (hb5 : b (k0 + 5) = b5) (hb6 : b (k0 + 6) = b6) (hb7 : b (k0 + 7) = b7)
    (hb8 : b (k0 + 8) = b8) (hb9 : b (k0 + 9) = b9) (hb10 : b (k0 + 10) = b10)
    (hb11 : b (k0 + 11) = b11) (hb12 : b (k0 + 12) = b12)
    (hm : m ≤ 22) :
    reconLeft b (m + 1) (2 * k0 + 4) =
      fastReconAt (fun i =>
        if i = 0 then b2
        else if i = 1 then b3
        else if i = 2 then b4
        else if i = 3 then b5
        else if i = 4 then b6
        else if i = 5 then b7
        else if i = 6 then b8
        else if i = 7 then b9
        else if i = 8 then b10
        else if i = 9 then b11
        else b12) m := by
  rw [← fastReconAt_eq]
  have hRow : 2 * k0 + 4 = 2 * (k0 + 2) + 0 := by omega
  rw [hRow, reconLeft_shift_even b (k0 + 2) (m + 1) 0]
  apply reconLeft_cone_locality
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp [hb2]
  · by_cases hi1 : i = 1
    · subst hi1; have hIdx : k0 + 2 + 1 = k0 + 3 := by omega
      simp [hIdx, hb3]
    · by_cases hi2 : i = 2
      · subst hi2; have hIdx : k0 + 2 + 2 = k0 + 4 := by omega
        simp [hIdx, hb4]
      · by_cases hi3 : i = 3
        · subst hi3; have hIdx : k0 + 2 + 3 = k0 + 5 := by omega
          simp [hIdx, hb5]
        · by_cases hi4 : i = 4
          · subst hi4; have hIdx : k0 + 2 + 4 = k0 + 6 := by omega
            simp [hIdx, hb6]
          · by_cases hi5 : i = 5
            · subst hi5; have hIdx : k0 + 2 + 5 = k0 + 7 := by omega
              simp [hIdx, hb7]
            · by_cases hi6 : i = 6
              · subst hi6; have hIdx : k0 + 2 + 6 = k0 + 8 := by omega
                simp [hIdx, hb8]
              · by_cases hi7 : i = 7
                · subst hi7; have hIdx : k0 + 2 + 7 = k0 + 9 := by omega
                  simp [hIdx, hb9]
                · by_cases hi8 : i = 8
                  · subst hi8; have hIdx : k0 + 2 + 8 = k0 + 10 := by omega
                    simp [hIdx, hb10]
                  · by_cases hi9 : i = 9
                    · subst hi9; have hIdx : k0 + 2 + 9 = k0 + 11 := by omega
                      simp [hIdx, hb11]
                    · have hi10 : i = 10 := by omega
                      subst hi10; have hIdx : k0 + 2 + 10 = k0 + 12 := by omega
                      simp [hIdx, hb12]

theorem postFaultInit23_9592_eq (b : Nat → Bool) (k0 : Nat)
    (hb2 : b (k0 + 2) = false) (hb3 : b (k0 + 3) = true) (hb4 : b (k0 + 4) = false)
    (hb5 : b (k0 + 5) = true) (hb6 : b (k0 + 6) = false) (hb7 : b (k0 + 7) = false)
    (hb8 : b (k0 + 8) = true) (hb9 : b (k0 + 9) = false) (hb10 : b (k0 + 10) = false)
    (hb11 : b (k0 + 11) = true) (hb12 : b (k0 + 12) = false) :
    postFaultInit23_9592 =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4),
       reconLeft b 16 (2 * k0 + 4),
       reconLeft b 17 (2 * k0 + 4),
       reconLeft b 18 (2 * k0 + 4),
       reconLeft b 19 (2 * k0 + 4),
       reconLeft b 20 (2 * k0 + 4),
       reconLeft b 21 (2 * k0 + 4),
       reconLeft b 22 (2 * k0 + 4),
       reconLeft b 23 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_23 b k0 0 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 1 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 2 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 3 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 4 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 5 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 6 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 7 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 8 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 9 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 10 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 11 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 12 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 13 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 14 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 15 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 16 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 17 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 18 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 19 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 20 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 21 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 22 false true false true false false true false false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega)]
  decide

theorem postFaultInit23_2626_eq (b : Nat → Bool) (k0 : Nat)
    (hb2 : b (k0 + 2) = true) (hb3 : b (k0 + 3) = false) (hb4 : b (k0 + 4) = true)
    (hb5 : b (k0 + 5) = false) (hb6 : b (k0 + 6) = true) (hb7 : b (k0 + 7) = false)
    (hb8 : b (k0 + 8) = false) (hb9 : b (k0 + 9) = true) (hb10 : b (k0 + 10) = false)
    (hb11 : b (k0 + 11) = true) (hb12 : b (k0 + 12) = false) :
    postFaultInit23_2626 =
      ⟨reconLeft b 1 (2 * k0 + 4),
       reconLeft b 2 (2 * k0 + 4),
       reconLeft b 3 (2 * k0 + 4),
       reconLeft b 4 (2 * k0 + 4),
       reconLeft b 5 (2 * k0 + 4),
       reconLeft b 6 (2 * k0 + 4),
       reconLeft b 7 (2 * k0 + 4),
       reconLeft b 8 (2 * k0 + 4),
       reconLeft b 9 (2 * k0 + 4),
       reconLeft b 10 (2 * k0 + 4),
       reconLeft b 11 (2 * k0 + 4),
       reconLeft b 12 (2 * k0 + 4),
       reconLeft b 13 (2 * k0 + 4),
       reconLeft b 14 (2 * k0 + 4),
       reconLeft b 15 (2 * k0 + 4),
       reconLeft b 16 (2 * k0 + 4),
       reconLeft b 17 (2 * k0 + 4),
       reconLeft b 18 (2 * k0 + 4),
       reconLeft b 19 (2 * k0 + 4),
       reconLeft b 20 (2 * k0 + 4),
       reconLeft b 21 (2 * k0 + 4),
       reconLeft b 22 (2 * k0 + 4),
       reconLeft b 23 (2 * k0 + 4)⟩ := by
  rw [reconLeft_at_row_2k0_add_4_23 b k0 0 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 1 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 2 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 3 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 4 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 5 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 6 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 7 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 8 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 9 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 10 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 11 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 12 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 13 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 14 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 15 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 16 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 17 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 18 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 19 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 20 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 21 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega),
      reconLeft_at_row_2k0_add_4_23 b k0 22 true false true false true false false true false true false hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 (by omega)]
  decide

theorem postFaultStep23_add_28 (t : Nat) (s : PostFaultState23) :
    postFaultStep23 (t + 28) s = postFaultStep23 t s := by
  rw [postFaultStep23_eq, postFaultStep23_eq]
  have h0 : (t + 28) % 7 = t % 7 := by omega
  have h1 : (t + 28 + 1) % 7 = (t + 1) % 7 := by omega
  have h4 : (t + 28) % 4 = t % 4 := by omega
  rw [h0, h1, h4]

theorem postFaultStep23_add_224 (t : Nat) (s : PostFaultState23) :
    postFaultStep23 (t + 224) s = postFaultStep23 t s := by
  have h224 : t + 224 = (((((((t + 28) + 28) + 28) + 28) + 28) + 28) + 28) + 28 := by omega
  rw [h224]
  repeat rw [postFaultStep23_add_28]

theorem postFaultStep23_add_896 (t : Nat) (s : PostFaultState23) :
    postFaultStep23 (t + 896) s = postFaultStep23 t s := by
  have h896 : t + 896 = (((t + 224) + 224) + 224) + 224 := by omega
  rw [h896]
  repeat rw [postFaultStep23_add_224]

theorem postFaultStep23_add_1792 (t : Nat) (s : PostFaultState23) :
    postFaultStep23 (t + 1792) s = postFaultStep23 t s := by
  have h1792 : t + 1792 = (t + 896) + 896 := by omega
  rw [h1792]
  repeat rw [postFaultStep23_add_896]

theorem postFaultStep23_add_3584 (t : Nat) (s : PostFaultState23) :
    postFaultStep23 (t + 3584) s = postFaultStep23 t s := by
  have h3584 : t + 3584 = (t + 1792) + 1792 := by omega
  rw [h3584]
  repeat rw [postFaultStep23_add_1792]

theorem postFaultStep23_add_7168 (t : Nat) (s : PostFaultState23) :
    postFaultStep23 (t + 7168) s = postFaultStep23 t s := by
  have h7168 : t + 7168 = (t + 3584) + 3584 := by omega
  rw [h7168]
  repeat rw [postFaultStep23_add_3584]

theorem postFaultStep23_add_14336 (t : Nat) (s : PostFaultState23) :
    postFaultStep23 (t + 14336) s = postFaultStep23 t s := by
  have h14336 : t + 14336 = (t + 7168) + 7168 := by omega
  rw [h14336]
  repeat rw [postFaultStep23_add_7168]

theorem postFaultStep23_add_28672 (t : Nat) (s : PostFaultState23) :
    postFaultStep23 (t + 28672) s = postFaultStep23 t s := by
  have h28672 : t + 28672 = (t + 14336) + 14336 := by omega
  rw [h28672]
  repeat rw [postFaultStep23_add_14336]

theorem postFaultStep23_add_57344 (t : Nat) (s : PostFaultState23) :
    postFaultStep23 (t + 57344) s = postFaultStep23 t s := by
  have h57344 : t + 57344 = (t + 28672) + 28672 := by omega
  rw [h57344]
  repeat rw [postFaultStep23_add_28672]

/-- 896-step strict jump operator capping `decide` recursion depth at 896. -/
@[inline] def strictState23 (s : PostFaultState23) (k : PostFaultState23 → PostFaultState23) : PostFaultState23 :=
  match s with
  | ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩ =>
    k ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩

theorem strictState23_eq (s : PostFaultState23) (k : PostFaultState23 → PostFaultState23) :
    strictState23 s k = k s := by
  rcases s with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23⟩
  rfl

def strictClone23 (s : PostFaultState23) : PostFaultState23 :=
  strictState23 s id

theorem strictClone23_eq (s : PostFaultState23) :
    strictClone23 s = s :=
  strictState23_eq s id

def postFaultJump896_23 (s : PostFaultState23) : PostFaultState23 :=
  strictClone23 (postFaultVec23 s 896)

def postFaultJump896Iter23 : Nat → PostFaultState23 → PostFaultState23
  | 0, s => s
  | q + 1, s => strictState23 (postFaultJump896_23 s) (postFaultJump896Iter23 q)

theorem postFaultJump896_23_eq (s : PostFaultState23) :
    postFaultJump896_23 s = postFaultVec23 s 896 :=
  strictClone23_eq (postFaultVec23 s 896)

theorem postFaultJump896Iter23_succ (q : Nat) (s : PostFaultState23) :
    postFaultJump896Iter23 (q + 1) s = postFaultJump896Iter23 q (postFaultJump896_23 s) :=
  strictState23_eq (postFaultJump896_23 s) (postFaultJump896Iter23 q)

theorem postFaultVec23_zero (init : PostFaultState23) :
    postFaultVec23 init 0 = init := rfl

theorem postFaultVec23_add_896_left (init : PostFaultState23) :
    ∀ (b : Nat), postFaultVec23 init (896 + b) = postFaultVec23 (postFaultJump896_23 init) b
  | 0 => by
      rw [Nat.add_zero, postFaultVec23_zero, postFaultJump896_23_eq]
  | b + 1 => by
      have hAdd : 896 + (b + 1) = (896 + b) + 1 := by omega
      have hComm : 896 + b = b + 896 := by omega
      rw [hAdd, postFaultVec23_succ, postFaultVec23_succ, postFaultVec23_add_896_left init b]
      rw [hComm, postFaultStep23_add_896 b]

theorem postFaultVec23_jump896Iter (r : Nat) :
    ∀ (q : Nat) (init : PostFaultState23),
      postFaultVec23 init (r + 896 * q) = postFaultVec23 (postFaultJump896Iter23 q init) r
  | 0, _ => rfl
  | q + 1, init => by
      have hSplit : r + 896 * (q + 1) = 896 + (r + 896 * q) := by omega
      rw [hSplit, postFaultVec23_add_896_left init (r + 896 * q),
          postFaultVec23_jump896Iter r q (postFaultJump896_23 init),
          postFaultJump896Iter23_succ q init]

theorem postFaultVec23_eq_jump896 (init : PostFaultState23) (t : Nat) :
    postFaultVec23 init t =
      postFaultVec23 (postFaultJump896Iter23 (t / 896) init) (t % 896) := by
  have hDecomp : t = t % 896 + 896 * (t / 896) := (Nat.mod_add_div t 896).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec23_jump896Iter (t % 896) (t / 896) init

theorem postFaultVec23_add_period (init : PostFaultState23) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState23), postFaultStep23 (t + P) s = postFaultStep23 t s)
    (hBase : postFaultVec23 init P = postFaultVec23 init 0) :
    ∀ (t : Nat), postFaultVec23 init (t + P) = postFaultVec23 init t
  | 0 => by
      rw [Nat.zero_add]
      exact hBase
  | t + 1 => by
      have hL : (t + 1) + P = (t + P) + 1 := by omega
      rw [hL, postFaultVec23_succ init (t + P), postFaultVec23_succ init t]
      rw [postFaultVec23_add_period init P hStep hBase t, hStep t]

theorem postFaultVec23_add_period_mul (init : PostFaultState23) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState23), postFaultStep23 (t + P) s = postFaultStep23 t s)
    (hBase : postFaultVec23 init P = postFaultVec23 init 0) (t0 : Nat) :
    ∀ (q : Nat), postFaultVec23 init (t0 + P * q) = postFaultVec23 init t0
  | 0 => rfl
  | q + 1 => by
      have hAdd : t0 + P * (q + 1) = (t0 + P * q) + P := by
        rw [Nat.mul_succ, Nat.add_assoc]
      rw [hAdd, postFaultVec23_add_period init P hStep hBase (t0 + P * q),
          postFaultVec23_add_period_mul init P hStep hBase t0 q]

theorem postFaultVec23_mod_period (init : PostFaultState23) (P : Nat)
    (hStep : ∀ (t : Nat) (s : PostFaultState23), postFaultStep23 (t + P) s = postFaultStep23 t s)
    (hBase : postFaultVec23 init P = postFaultVec23 init 0) (t : Nat) :
    postFaultVec23 init t = postFaultVec23 init (t % P) := by
  have hDecomp : t = t % P + P * (t / P) := (Nat.mod_add_div t P).symm
  conv => lhs; rw [hDecomp]
  exact postFaultVec23_add_period_mul init P hStep hBase (t % P) (t / P)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
theorem postFaultVec23_9592_base :
    postFaultVec23 postFaultInit23_9592 28672 = postFaultVec23 postFaultInit23_9592 0 := by
  rw [postFaultVec23_eq_jump896 postFaultInit23_9592 28672]
  decide

theorem postFaultVec23_9592_mod_28672 (t : Nat) :
    postFaultVec23 postFaultInit23_9592 t =
      postFaultVec23 postFaultInit23_9592 (t % 28672) :=
  postFaultVec23_mod_period postFaultInit23_9592 28672 postFaultStep23_add_28672
    postFaultVec23_9592_base t

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
theorem postFaultVec23_2626_base :
    postFaultVec23 postFaultInit23_2626 57344 = postFaultVec23 postFaultInit23_2626 0 := by
  rw [postFaultVec23_eq_jump896 postFaultInit23_2626 57344]
  decide

theorem postFaultVec23_2626_mod_57344 (t : Nat) :
    postFaultVec23 postFaultInit23_2626 t =
      postFaultVec23 postFaultInit23_2626 (t % 57344) :=
  postFaultVec23_mod_period postFaultInit23_2626 57344 postFaultStep23_add_57344
    postFaultVec23_2626_base t

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
/-- **Section 2 Proof-Mined Theorem 88 (`0 sorry`) — Stage-11 Exclusion of `k0 % 14336 = 9592` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod14336_9592_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod14336 : k0 % 14336 = 9592) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod14336_9592_forces_b2_to_b12 b k0 hMod14336 hSurv with
    ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12⟩
  have hInit := postFaultInit23_9592_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12
  have hVec := postFaultVec23_eq_reconLeft b k0 postFaultInit23_9592 hEven hTri hz1 hInit (2 * k0 - 8) 12 (by omega)
  rw [postFaultVec23_9592_mod_28672 (2 * k0 - 8)] at hVec
  have hs11_1 : (postFaultVec23 postFaultInit23_9592 ((2 * k0 - 8) % 28672)).v22 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 11).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 11 = (2 * k0 - 8) + 22 := by omega
    have hR : 11 + 1 = 12 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState23.v22 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have htm8 : (2 * k0 - 8) % 28672 = 19176 := by omega
  rw [htm8, postFaultVec23_eq_jump896 postFaultInit23_9592 19176] at hs11_1
  revert hs11_1
  decide

/-- **Section 2 Proof-Mined Theorem 89 (`0 sorry`) — Complete Exclusion of `k0 % 3584 = 2424` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod3584_2424_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod3584 : k0 % 3584 = 2424) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hCases : k0 % 7168 = 6008 ∨ k0 % 14336 = 2424 ∨ k0 % 14336 = 9592 := by omega
  rcases hCases with h6008 | h2424 | h9592
  · exact branch_c_delta3_mod7168_6008_exclusion b k0 h6008 hSurv
  · exact branch_c_delta3_mod14336_2424_exclusion b k0 h2424 hSurv
  · exact branch_c_delta3_mod14336_9592_exclusion b k0 h9592 hSurv

/-- **Section 2 Proof-Mined Theorem 90 (`0 sorry`) — Complete Unconditional Exclusion of `k0 % 112 = 72` at `Δ_C = 3` (`M = 2 * k0 + 3`)**: -/
theorem branch_c_delta3_mod112_72_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod112 : k0 % 112 = 72) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  by_cases h2424 : k0 % 3584 = 2424
  · exact branch_c_delta3_mod3584_2424_exclusion b k0 h2424 hSurv
  · exact branch_c_delta3_mod3584_1790_of_1792_exclusion b k0 h2424 (by omega) hSurv

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3200000 in
/-- **Section 2 Proof-Mined Theorem 91 (`0 sorry`) — Stage-11/12 Exclusion of `k0 % 14336 = 2626` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod14336_2626_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod14336 : k0 % 14336 = 2626) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  rcases branch_c_delta3_mod14336_2626_forces_b2_to_b12 b k0 hMod14336 hSurv with
    ⟨hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12⟩
  have hInit := postFaultInit23_2626_eq b k0 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12
  have hVec := postFaultVec23_eq_reconLeft b k0 postFaultInit23_2626 hEven hTri hz1 hInit (2 * k0 - 8) 12 (by omega)
  rw [postFaultVec23_2626_mod_57344 (2 * k0 - 8)] at hVec
  have hs11_1 : (postFaultVec23 postFaultInit23_2626 ((2 * k0 - 8) % 57344)).v22 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 11).2
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 11 = (2 * k0 - 8) + 22 := by omega
    have hR : 11 + 1 = 12 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState23.v22 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hs12_0 : (postFaultVec23 postFaultInit23_2626 ((2 * k0 - 8) % 57344)).v23 = true := by
    have h := (hSurv.2.2.2.2.2.2.2.2 12).1
    unfold subDiag at h
    have hD : 2 * k0 + 3 + 12 = (2 * k0 - 8) + 23 := by omega
    have hR : 12 + 0 = 12 := rfl
    rw [hD, hR] at h
    have hProj := congrArg PostFaultState23.v23 hVec
    dsimp only at hProj
    rw [hProj]; exact h
  have hCases : (2 * k0 - 8) % 57344 = 5244 ∨ (2 * k0 - 8) % 57344 = 33916 := by omega
  rcases hCases with h5244 | h33916
  · rw [h5244, postFaultVec23_eq_jump896 postFaultInit23_2626 5244] at hs11_1
    revert hs11_1; decide
  · rw [h33916, postFaultVec23_eq_jump896 postFaultInit23_2626 33916] at hs12_0
    revert hs12_0; decide

/-- **Section 2 Proof-Mined Theorem 92 (`0 sorry`) — Complete Exclusion of `k0 % 3584 = 2626` at `M = 2 * k0 + 3` (`Δ_C = 3`)**: -/
theorem branch_c_delta3_mod3584_2626_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod3584 : k0 % 3584 = 2626) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hCases : k0 % 7168 = 6210 ∨ k0 % 14336 = 9794 ∨ k0 % 14336 = 2626 := by omega
  rcases hCases with h6210 | h9794 | h2626
  · exact branch_c_delta3_mod7168_6210_exclusion b k0 h6210 hSurv
  · exact branch_c_delta3_mod14336_9794_exclusion b k0 h9794 hSurv
  · exact branch_c_delta3_mod14336_2626_exclusion b k0 h2626 hSurv

/-- **Section 2 Proof-Mined Theorem 93 (`0 sorry`) — Complete Unconditional Exclusion of `k0 % 112 = 50` at `Δ_C = 3` (`M = 2 * k0 + 3`)**: -/
theorem branch_c_delta3_mod112_50_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod112 : k0 % 112 = 50) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  by_cases h2626 : k0 % 3584 = 2626
  · exact branch_c_delta3_mod3584_2626_exclusion b k0 h2626 hSurv
  · exact branch_c_delta3_mod3584_1790_of_1792_exclusion b k0 (by omega) h2626 hSurv

/-- **Section 2 Proof-Mined Theorem 94 (`0 sorry`) — Complete Unconditional Exclusion of `Δ_C = 3` (`M = 2 * k0 + 3`)**:
    Combines `branch_c_delta3_mod3584_1790_of_1792_exclusion`, `branch_c_delta3_mod3584_2424_exclusion`,
    and `branch_c_delta3_mod3584_2626_exclusion` to unconditionally exclude **100% of all `k0 : Nat`**
    at offset `M = 2 * k0 + 3` (`Δ_C = 3`)! -/
theorem branch_c_delta3_complete_exclusion
    (b : Nat → Bool) (k0 : Nat) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  by_cases h2424 : k0 % 3584 = 2424
  · exact branch_c_delta3_mod3584_2424_exclusion b k0 h2424 hSurv
  · by_cases h2626 : k0 % 3584 = 2626
    · exact branch_c_delta3_mod3584_2626_exclusion b k0 h2626 hSurv
    · exact branch_c_delta3_mod3584_1790_of_1792_exclusion b k0 h2424 h2626 hSurv

/-- **Section 2 Proof-Mined Theorem 95 (`0 sorry`) — Complete Unconditional Exclusion of All `Δ_C ∈ {1, 2, 3, 4}` (`2 * k0 + 1 ≤ M ≤ 2 * k0 + 4`)**:
    Combines `branch_c_delta1_complete_exclusion`, `branch_c_delta2_complete_exclusion`,
    `branch_c_delta3_complete_exclusion`, and `branch_c_delta4_complete_exclusion` to unconditionally
    exclude **100% of all `k0 : Nat`** across the entire post-fault band `2 * k0 + 1 ≤ M ≤ 2 * k0 + 4`! -/
theorem branch_c_delta1_to_4_complete_exclusion
    (b : Nat → Bool) (M k0 : Nat)
    (hLower : 2 * k0 + 1 ≤ M) (hUpper : M ≤ 2 * k0 + 4) :
    ¬ BranchCSurvives b M k0 := by
  intro hSurv
  have hCases : M = 2 * k0 + 1 ∨ M = 2 * k0 + 2 ∨ M = 2 * k0 + 3 ∨ M = 2 * k0 + 4 := by omega
  rcases hCases with h1 | h2 | h3 | h4
  · rw [h1] at hSurv; exact branch_c_delta1_complete_exclusion b k0 hSurv
  · rw [h2] at hSurv; exact branch_c_delta2_complete_exclusion b k0 hSurv
  · rw [h3] at hSurv; exact branch_c_delta3_complete_exclusion b k0 hSurv
  · rw [h4] at hSurv; exact branch_c_delta4_complete_exclusion b k0 hSurv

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
#print axioms branch_c_diag5_tail_free_rigidity
#print axioms branch_c_delta1_complete_exclusion
#print axioms branch_c_delta2_non_mod7_1_exclusion
#print axioms branch_c_delta3_stage0_exclusion
#print axioms branch_c_delta4_non_mod7_2_exclusion
#print axioms branch_c_unique_tail_of_le_five
#print axioms diag5Wave_eq_reconLeft
#print axioms diag5Wave_row_add_four
#print axioms diag5Wave_depth_add_28
#print axioms diag5Wave_depth_add_56
#print axioms branch_c_delta4_mod28_6_exclusion
#print axioms branch_c_delta4_non_mod28_20_exclusion
#print axioms branch_c_delta2_mod28_24_exclusion
#print axioms branch_c_delta2_non_mod28_10_exclusion
#print axioms postFaultVec_eq_reconLeft
#print axioms postFaultVec_add_224
#print axioms branch_c_delta2_mod28_10_exclusion
#print axioms branch_c_delta2_complete_exclusion
#print axioms branch_c_delta4_mod56_48_exclusion
#print axioms branch_c_delta4_non_mod56_20_exclusion
#print axioms branch_c_delta4_mod112_76_exclusion
#print axioms branch_c_delta4_non_mod112_20_exclusion
#print axioms branch_c_delta4_mod112_20_forces_b2_b3
#print axioms postFaultVec9_eq_reconLeft
#print axioms postFaultVec9_add_896
#print axioms branch_c_delta4_mod112_20_exclusion
#print axioms branch_c_delta4_complete_exclusion
#print axioms branch_c_delta3_stage3_necessity
#print axioms branch_c_delta3_mod7_5_exclusion
#print axioms branch_c_delta3_mod7_0_exclusion
#print axioms branch_c_delta3_mod7_0_3_5_6_exclusion
#print axioms branch_c_delta3_mod14_2_stage3_exclusion
#print axioms branch_c_delta3_mod14_4_stage3_exclusion
#print axioms branch_c_delta3_mod14_8_stage3_exclusion
#print axioms branch_c_delta3_mod112_51_of_56_exclusion
#print axioms branch_c_delta3_mod112_50_forces_b2_b3
#print axioms branch_c_delta3_mod224_50_exclusion
#print axioms branch_c_delta3_mod112_72_88_forces_b2_b3_b4
#print axioms postFaultVec10_010_eq_reconLeft
#print axioms postFaultVec10_010_add_896
#print axioms branch_c_delta3_mod112_88_exclusion
#print axioms branch_c_delta3_mod112_52_of_56_exclusion
#print axioms branch_c_delta3_mod448_72_296_408_exclusion
#print axioms branch_c_delta3_mod112_16_32_forces_b2_b3
#print axioms postFaultVec9_00_eq_reconLeft
#print axioms postFaultVec9_00_add_896
#print axioms branch_c_delta3_mod448_16_352_32_144_exclusion
#print axioms branch_c_delta3_mod448_217_of_224_exclusion
#print axioms postFaultVec11_eq_reconLeft
#print axioms postFaultVec11_0010_add_896
#print axioms postFaultVec11_0000_add_1792
#print axioms postFaultVec11_1010_add_1792
#print axioms branch_c_delta3_mod448_240_368_exclusion
#print axioms branch_c_delta3_mod448_128_exclusion
#print axioms branch_c_delta3_mod112_16_exclusion
#print axioms branch_c_delta3_mod112_53_of_56_exclusion
#print axioms branch_c_delta3_mod448_162_exclusion
#print axioms branch_c_delta3_mod448_221_of_224_exclusion
#print axioms branch_c_delta3_mod448_256_forces_b2_to_b7
#print axioms branch_c_delta3_mod448_386_forces_b2_to_b7
#print axioms branch_c_delta3_mod448_184_forces_b2_to_b6
#print axioms fastReconPair_eq
#print axioms postFaultVec13_eq_reconLeft
#print axioms postFaultVec13_256_386_mod_3584
#print axioms postFaultVec13_184_mod_3584
#print axioms branch_c_delta3_mod896_704_386_mod1792_1152_exclusion
#print axioms branch_c_delta3_mod896_184_exclusion
#print axioms branch_c_delta3_mod1792_891_of_896_exclusion
#print axioms branch_c_delta3_mod896_632_forces_b2_to_b7
#print axioms postFaultVec15_eq_reconLeft
#print axioms postFaultVec15_632_mod_1792
#print axioms postFaultVec15_386_mod_3584
#print axioms postFaultVec15_256_mod_7168
#print axioms branch_c_delta3_mod896_632_forces_b2_to_b9
#print axioms branch_c_delta3_mod1792_1730_exclusion
#print axioms branch_c_delta3_mod1792_834_forces_b2_to_b8
#print axioms branch_c_delta3_mod3584_256_exclusion
#print axioms branch_c_delta3_mod3584_2048_forces_b2_to_b9
#print axioms branch_c_delta3_mod3584_1785_of_1792_exclusion
#print axioms fastReconAt_eq
#print axioms postFaultVec17_eq_reconLeft
#print axioms postFaultVec17_2048_mod_7168
#print axioms postFaultVec17_632_mod_7168
#print axioms postFaultVec17_834_mod_7168
#print axioms branch_c_delta3_mod3584_2048_exclusion
#print axioms branch_c_delta3_mod112_32_exclusion
#print axioms branch_c_delta3_mod112_54_of_56_exclusion
#print axioms branch_c_delta3_mod448_222_of_224_exclusion
#print axioms branch_c_delta3_mod3584_632_mod1792_1528_exclusion
#print axioms branch_c_delta3_mod3584_834_exclusion
#print axioms branch_c_delta3_mod3584_1790_of_1792_exclusion
#print axioms branch_c_delta3_mod3584_2626_forces_b2_to_b10
#print axioms postFaultVec19_eq_reconLeft
#print axioms postFaultVec19_2424_mod_14336
#print axioms postFaultVec19_2626_mod_14336
#print axioms branch_c_delta3_mod7168_6008_exclusion
#print axioms branch_c_delta3_mod7168_2424_forces_b2_to_b10
#print axioms branch_c_delta3_mod7168_6210_exclusion
#print axioms postFaultVec21_eq_reconLeft
#print axioms postFaultVec21_2424_mod_28672
#print axioms postFaultVec21_2626_mod_28672
#print axioms branch_c_delta3_mod14336_2424_exclusion
#print axioms branch_c_delta3_mod14336_9592_forces_b2_to_b12
#print axioms branch_c_delta3_mod14336_9794_exclusion
#print axioms branch_c_delta3_mod14336_2626_forces_b2_to_b12
#print axioms postFaultVec23_eq_reconLeft
#print axioms postFaultVec23_9592_mod_28672
#print axioms postFaultVec23_2626_mod_57344
#print axioms branch_c_delta3_mod14336_9592_exclusion
#print axioms branch_c_delta3_mod3584_2424_exclusion
#print axioms branch_c_delta3_mod112_72_exclusion
#print axioms branch_c_delta3_mod14336_2626_exclusion
#print axioms branch_c_delta3_mod3584_2626_exclusion
#print axioms branch_c_delta3_mod112_50_exclusion
#print axioms branch_c_delta3_complete_exclusion
#print axioms branch_c_delta1_to_4_complete_exclusion
#print axioms section2ErrorConnectorManifest_counts

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
