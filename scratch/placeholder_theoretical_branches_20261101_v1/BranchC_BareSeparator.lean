import CorePredicates

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

/-!
# Branch C Bare Separator Exclusion (`R30-BR-130`) — Theoretical Sub-Branches

This module decomposes `branch_c_bare_separator_exclusion` into:
1. **Proved Foundation**:
   - `branch_c_alternating_triangle_rigidity` (PROVED without `sorry` via `reconLeft_cone_locality`!)
   - `branch_c_subdiag_bounded_pinch` (PROVED without `sorry`)
   - `no_adjacent_ones_of_golden_mean` (PROVED without `sorry`)
2. **Three Pluggable Theoretical Sub-Routes** (in case one proof route ducks):
   - **Route C-A (`WavefrontParityPinch`)**: Tracks the separator fault line `d + r = 2 * k0 + 4`
     across stages `s ≤ branchCHorizon M k0`, forcing two adjacent `true` bits in the tail `b`,
     contradicting `GoldenMean b`.
   - **Route C-B (`TransferMatrixDefectObstruction`)**: Tracks the stage-by-stage state vector
     `stageWindow b M k0 s` along the diagonal `d = M + s` and proves that no Golden-Mean tail
     can satisfy both `subDiag b M 0 s = true` and `subDiag b M 1 s = true` past `branchCHorizon M k0`.
   - **Route C-C (`NormalizedShiftToBranchA`)**: Shifts the origin past the bare separator `2 * k0 + 4`
     to embed a surviving Branch C trajectory into an effective Branch A / finite-horizon check.
-/

def alternatingPrefixCarrier (i : Nat) : Bool :=
  decide (i % 2 = 1)

def alternatingTriangleValue (d r : Nat) : Bool :=
  reconLeft alternatingPrefixCarrier d r

def separatorFaultDepth (k0 s : Nat) : Nat :=
  2 * k0 + 4 + s

def branchCHorizon (M k0 : Nat) : Nat :=
  (M - 2 * k0) + k0 + 1

def BranchCTailPinchedUpTo (b : Nat → Bool) (M _k0 S : Nat) : Prop :=
  ∀ s : Nat, s ≤ S →
    subDiag b M 0 s = true ∧ subDiag b M 1 s = true

def TailForcesAdjacentOnes (b : Nat → Bool) (k0 S : Nat) : Prop :=
  ∃ i : Nat, k0 + 2 ≤ i ∧ i ≤ k0 + 2 + S ∧ b i = true ∧ b (i + 1) = true

/-- **PROVED (Zero `sorry`)**: Inside the upper-left triangle `d + r ≤ 2 * k0 + 3`
    (including index `k0` since `k0` is even and `b k0 = false = decide (k0 % 2 = 1)`),
    every Branch C carrier `b` agrees identically with `alternatingTriangleValue d r`. -/
theorem branch_c_alternating_triangle_rigidity
    (b : Nat → Bool) (M k0 : Nat)
    (hSurv : BranchCSurvives b M k0) :
    ∀ d r : Nat, d + r ≤ 2 * k0 + 3 →
      reconLeft b d r = alternatingTriangleValue d r := by
  intro d r hdr
  unfold alternatingTriangleValue
  apply reconLeft_cone_locality b alternatingPrefixCarrier d r
  intro i hi
  by_cases hik0 : i < k0
  · exact hSurv.2.2.2.1 i hik0
  · have hiEq : i = k0 := by omega
    rw [hiEq]
    unfold alternatingPrefixCarrier
    have hEven : k0 % 2 = 0 := hSurv.2.1
    have hbk0 : b k0 = false := hSurv.2.2.2.2.1
    rw [hbk0]
    simp [hEven]

/-- **PROVED (Zero `sorry`)**: Global sub-diagonal survival restricts to any finite horizon `S`. -/
theorem branch_c_subdiag_bounded_pinch
    (b : Nat → Bool) (M k0 : Nat)
    (hSurv : BranchCSurvives b M k0) :
    BranchCTailPinchedUpTo b M k0 (branchCHorizon M k0) := by
  intro s _hs
  exact hSurv.2.2.2.2.2.2.2.2 s

/-- **PROVED (Zero `sorry`)**: `GoldenMean b` refutes `TailForcesAdjacentOnes b k0 S`. -/
theorem no_adjacent_ones_of_golden_mean
    (b : Nat → Bool) (k0 S : Nat)
    (hGM : GoldenMean b) :
    ¬ TailForcesAdjacentOnes b k0 S := by
  rintro ⟨i, _hlo, _hhi, hi0, hi1⟩
  have h := hGM i
  rw [hi0, hi1] at h
  contradiction

/-!
### Pluggable Route C-A: Fault-Wavefront Parity Pinch
Decomposes `branch_c_fault_wavefront_forces_adjacent_ones` into:
1. `fault_line_initial_defect` (**PROVED, Zero `sorry`**): Since `k0` is even, `b k0 = false`
   still matches `decide (k0 % 2 = 1) = false`, so the bare `001` separator first breaks
   alternation at the odd index `k0 + 1` (`b (k0 + 1) = false ≠ true = decide ((k0 + 1) % 2 = 1)`),
   creating a proved initial defect at `(d, r) = (1, 2 * k0 + 3)` (`d + r = 2 * k0 + 4`).
2. `defect_propagation_forces_adjacent_ones`: Each sub-diagonal stage `s` transfers the defect
   outward along `d = M + s`, pinning the next tail bit `b (k0 + 2 + s)` until a `11` pair is forced.
-/

def FaultLineDefectAt (b : Nat → Bool) (k0 d r : Nat) : Prop :=
  d + r = 2 * k0 + 4 ∧
  reconLeft b d r ≠ alternatingTriangleValue d r

/-- **PROVED (Zero `sorry`)**:
    The bare separator `b (k0 + 1) = false` at odd index `k0 + 1` creates a strict defect
    `reconLeft b 1 (2 * k0 + 3) = true ≠ false = alternatingTriangleValue 1 (2 * k0 + 3)`
    along the fault wavefront `d + r = 2 * k0 + 4`. -/
theorem fault_line_initial_defect
    (b : Nat → Bool) (k0 : Nat)
    (_hk0 : 4 ≤ k0) (hEven : k0 % 2 = 0)
    (_hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (_hz0 : b k0 = false) (hz1 : b (k0 + 1) = false) :
    FaultLineDefectAt b k0 1 (2 * k0 + 3) := by
  refine ⟨by omega, ?_⟩
  unfold alternatingTriangleValue alternatingPrefixCarrier
  dsimp [reconLeft, recoverLeftBit]
  have hOdd : (2 * k0 + 3) % 2 = 1 := by omega
  have hEvenNext : (2 * k0 + 3 + 1) % 2 = 0 := by omega
  have hDiv : (2 * k0 + 3) / 2 = k0 + 1 := by omega
  have hk1Odd : (k0 + 1) % 2 = 1 := by omega
  simp [hOdd, hEvenNext, hDiv, hz1, hk1Odd]

theorem defect_propagation_forces_adjacent_ones
    (b : Nat → Bool) (M k0 : Nat)
    (hk0 : 4 ≤ k0) (hEven : k0 % 2 = 0) (hlt : 2 * k0 < M)
    (hz0 : b k0 = false) (hz1 : b (k0 + 1) = false) (hz2 : b (k0 + 2) = true)
    (hDefect : FaultLineDefectAt b k0 1 (2 * k0 + 3))
    (hPinch : BranchCTailPinchedUpTo b M k0 (branchCHorizon M k0)) :
    TailForcesAdjacentOnes b k0 (branchCHorizon M k0) := by
  sorry

theorem branch_c_fault_wavefront_forces_adjacent_ones
    (b : Nat → Bool) (M k0 : Nat)
    (hk0 : 4 ≤ k0) (hEven : k0 % 2 = 0) (hlt : 2 * k0 < M)
    (_hAlt : ∀ i : Nat, i < k0 → b i = decide (i % 2 = 1))
    (hz0 : b k0 = false) (hz1 : b (k0 + 1) = false) (hz2 : b (k0 + 2) = true)
    (hTri : ∀ d r : Nat, d + r ≤ 2 * k0 + 3 → reconLeft b d r = alternatingTriangleValue d r)
    (hPinch : BranchCTailPinchedUpTo b M k0 (branchCHorizon M k0)) :
    TailForcesAdjacentOnes b k0 (branchCHorizon M k0) := by
  have hDefect := fault_line_initial_defect b k0 hk0 hEven hTri hz0 hz1
  exact defect_propagation_forces_adjacent_ones b M k0 hk0 hEven hlt hz0 hz1 hz2 hDefect hPinch

/-- **Primary Branch C Exclusion (via Route C-A)** -/
theorem branch_c_bare_separator_exclusion
    (b : Nat → Bool) (M k0 : Nat) :
    ¬ BranchCSurvives b M k0 := by
  intro hSurv
  have hTri := branch_c_alternating_triangle_rigidity b M k0 hSurv
  have hPinch := branch_c_subdiag_bounded_pinch b M k0 hSurv
  have hAdj := branch_c_fault_wavefront_forces_adjacent_ones b M k0
    hSurv.1 hSurv.2.1 hSurv.2.2.1 hSurv.2.2.2.1
    hSurv.2.2.2.2.1 hSurv.2.2.2.2.2.1 hSurv.2.2.2.2.2.2.1
    hTri hPinch
  exact no_adjacent_ones_of_golden_mean b k0 (branchCHorizon M k0)
    hSurv.2.2.2.2.2.2.2.1 hAdj

/-!
### Backup Route C-B (If Route C-A Ducks): Direct Stage-Horizon Probe Failure
Directly asserts that for any Golden-Mean tail after `(01)^(k0/2) 001`, at least one
sub-diagonal probe `(subDiag b M 0 s, subDiag b M 1 s)` evaluates to `false` for `s ≤ branchCHorizon M k0`.
-/

theorem branch_c_route_b_stage_probe_refutation
    (b : Nat → Bool) (M k0 : Nat)
    (hk0 : 4 ≤ k0) (hEven : k0 % 2 = 0) (hlt : 2 * k0 < M)
    (hAlt : ∀ i : Nat, i < k0 → b i = decide (i % 2 = 1))
    (hz0 : b k0 = false) (hz1 : b (k0 + 1) = false) (hz2 : b (k0 + 2) = true)
    (hGM : GoldenMean b) :
    ∃ s : Nat, s ≤ branchCHorizon M k0 ∧
      (subDiag b M 0 s = false ∨ subDiag b M 1 s = false) := by
  sorry

theorem branch_c_exclusion_via_route_b
    (b : Nat → Bool) (M k0 : Nat) :
    ¬ BranchCSurvives b M k0 := by
  intro hSurv
  obtain ⟨s, _hs, hFail⟩ := branch_c_route_b_stage_probe_refutation b M k0
    hSurv.1 hSurv.2.1 hSurv.2.2.1 hSurv.2.2.2.1
    hSurv.2.2.2.2.1 hSurv.2.2.2.2.2.1 hSurv.2.2.2.2.2.2.1 hSurv.2.2.2.2.2.2.2.1
  have hOk := hSurv.2.2.2.2.2.2.2.2 s
  rcases hFail with h0 | h1
  · rw [hOk.1] at h0; contradiction
  · rw [hOk.2] at h1; contradiction

/-!
### Backup Route C-C (If Routes C-A and C-B Duck): Re-Anchored Carrier Shift to Branch A
Shifts the carrier past the bare separator `k0 + 2` to reduce a Branch C survivor to a
Branch A candidate at an effective slice `Delta'`.
-/

def shiftPastSeparator (b : Nat → Bool) (k0 nEff : Nat) (i : Nat) : Bool :=
  if i < nEff then false else b (k0 + 2 + (i - nEff))

theorem branch_c_route_c_reduces_to_branch_a
    (b : Nat → Bool) (M k0 : Nat)
    (hSurv : BranchCSurvives b M k0) :
    ∃ (b' : Nat → Bool) (n' Delta' : Nat),
      BranchACandidateSurvives b' n' Delta' := by
  sorry

theorem branch_c_exclusion_via_route_c
    (hBranchAAll : ∀ (b' : Nat → Bool) (n' Delta' : Nat), ¬ BranchACandidateSurvives b' n' Delta')
    (b : Nat → Bool) (M k0 : Nat) :
    ¬ BranchCSurvives b M k0 := by
  intro hSurv
  obtain ⟨b', n', Delta', hA⟩ := branch_c_route_c_reduces_to_branch_a b M k0 hSurv
  exact hBranchAAll b' n' Delta' hA

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
