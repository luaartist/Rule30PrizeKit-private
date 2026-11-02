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
    Stage-0 fault-line exclusion of `M = 2 * k0 + 3` for `(2 * k0 + 3) % 7 ∈ {1, 2}`:
    - `(2 * k0 + 3) % 7 = 2` fails at `(M, 0)` inside the alternating triangle `d + r = 2 * k0 + 3`.
    - `(2 * k0 + 3) % 7 = 1` fails at `(M, 1)` on the fault line `d + r = 2 * k0 + 4` via `fault_line_exact_complement_all_d`. -/
theorem branch_c_delta3_stage0_exclusion
    (b : Nat → Bool) (k0 : Nat)
    (hMod : (2 * k0 + 3) % 7 = 1 ∨ (2 * k0 + 3) % 7 = 2) :
    ¬ BranchCSurvives b (2 * k0 + 3) k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b (2 * k0 + 3) k0 hSurv
  have hEven : k0 % 2 = 0 := hSurv.2.1
  have hz1 : b (k0 + 1) = false := hSurv.2.2.2.2.2.1
  have hs0 := hSurv.2.2.2.2.2.2.2.2 0
  rcases hMod with hm1 | hm2
  · have h10 : subDiag b (2 * k0 + 3) 1 0 = !(alternatingTriangleValue ((2 * k0 + 3) % 7) 1) := by
      unfold subDiag
      rw [Nat.add_zero, Nat.zero_add]
      rw [fault_line_exact_complement_all_d b k0 hEven hTri hz1 (2 * k0 + 3) (by omega) 1 (by omega)]
      rw [alternatingTriangleValue_mod_seven_four (2 * k0 + 3) 1]
    have h := hs0.2
    rw [h10, hm1] at h
    revert h; decide
  · have h00 : subDiag b (2 * k0 + 3) 0 0 = alternatingTriangleValue ((2 * k0 + 3) % 7) 0 := by
      unfold subDiag
      rw [Nat.add_zero, Nat.add_zero, hTri (2 * k0 + 3) 0 (by omega)]
      exact alternatingTriangleValue_mod_seven_four (2 * k0 + 3) 0
    have h := hs0.1
    rw [h00, hm2] at h
    revert h; decide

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
#print axioms section2ErrorConnectorManifest_counts

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
