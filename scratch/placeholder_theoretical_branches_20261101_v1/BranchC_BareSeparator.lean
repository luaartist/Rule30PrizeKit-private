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

theorem alternatingPrefixCarrier_add_two (i : Nat) :
    alternatingPrefixCarrier (i + 2) = alternatingPrefixCarrier i := by
  unfold alternatingPrefixCarrier
  have hMod : (i + 2) % 2 = i % 2 := Nat.add_mod_right i 2
  rw [hMod]

theorem reconLeft_shift_any (a : Nat → Bool) :
    ∀ (d r : Nat), reconLeft a d (r + 2) = reconLeft (fun i => a (i + 1)) d r
  | 0, r => by
      dsimp [reconLeft]
      rw [Nat.add_mod_right r 2]
  | 1, r => by
      dsimp [reconLeft]
      have hMod : (r + 2) % 2 = r % 2 := Nat.add_mod_right r 2
      have hMod1 : (r + 3) % 2 = (r + 1) % 2 := by
        change ((r + 1) + 2) % 2 = (r + 1) % 2
        exact Nat.add_mod_right (r + 1) 2
      have hDiv : (r + 2) / 2 = r / 2 + 1 := by omega
      by_cases hEven : r % 2 = 0
      · simp [hMod, hMod1, hEven]
      · simp [hMod, hMod1, hEven, hDiv]
  | d + 2, r => by
      rw [reconLeft_succ_succ, reconLeft_succ_succ]
      rw [reconLeft_shift_any a (d + 1) r,
          reconLeft_shift_any a d r,
          reconLeft_shift_any a (d + 1) (r + 1)]

theorem alternatingTriangleValue_row_add_four (d r : Nat) :
    alternatingTriangleValue d (r + 4) = alternatingTriangleValue d r := by
  unfold alternatingTriangleValue
  have h1 := reconLeft_shift_any alternatingPrefixCarrier d (r + 2)
  have h2 := reconLeft_shift_any (fun i => alternatingPrefixCarrier (i + 1)) d r
  have hEq : (r + 2) + 2 = r + 4 := by omega
  rw [hEq] at h1
  rw [h1, h2]
  have hFun : (fun i => alternatingPrefixCarrier (i + 1 + 1)) = alternatingPrefixCarrier := by
    funext i
    exact alternatingPrefixCarrier_add_two i
  rw [hFun]

theorem alternatingTriangleValue_row_mod_four (d r : Nat) :
    alternatingTriangleValue d r = alternatingTriangleValue d (r % 4) := by
  have hStep : ∀ (q r0 : Nat), alternatingTriangleValue d (r0 + 4 * q) = alternatingTriangleValue d r0 := by
    intro q
    induction q with
    | zero => intro r0; rfl
    | succ q ih =>
        intro r0
        have hAdd : r0 + 4 * (q + 1) = (r0 + 4 * q) + 4 := by omega
        rw [hAdd, alternatingTriangleValue_row_add_four d (r0 + 4 * q), ih r0]
  have hDecomp : r = r % 4 + 4 * (r / 4) := (Nat.mod_add_div r 4).symm
  conv => lhs; rw [hDecomp]
  exact hStep (r / 4) (r % 4)

theorem alternatingTriangleValue_depth_add_seven_pair :
    ∀ (d : Nat),
      (∀ r : Nat, alternatingTriangleValue (d + 7) r = alternatingTriangleValue d r) ∧
      (∀ r : Nat, alternatingTriangleValue (d + 8) r = alternatingTriangleValue (d + 1) r)
  | 0 => by
      refine ⟨?_, ?_⟩
      · intro r
        rw [alternatingTriangleValue_row_mod_four 7 r, alternatingTriangleValue_row_mod_four 0 r]
        have hRem : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
        rcases hRem with h0 | h1 | h2 | h3
        · rw [h0]; rfl
        · rw [h1]; rfl
        · rw [h2]; rfl
        · rw [h3]; rfl
      · intro r
        rw [alternatingTriangleValue_row_mod_four 8 r, alternatingTriangleValue_row_mod_four 1 r]
        have hRem : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
        rcases hRem with h0 | h1 | h2 | h3
        · rw [h0]; rfl
        · rw [h1]; rfl
        · rw [h2]; rfl
        · rw [h3]; rfl
  | d + 1 => by
      obtain ⟨ih0, ih1⟩ := alternatingTriangleValue_depth_add_seven_pair d
      refine ⟨ih1, ?_⟩
      intro r
      unfold alternatingTriangleValue at ih0 ih1 ⊢
      have hL : d + 1 + 8 = (d + 7) + 2 := by omega
      have hR : d + 1 + 1 = d + 2 := by omega
      rw [hL, hR,
          reconLeft_succ_succ alternatingPrefixCarrier (d + 7) r,
          reconLeft_succ_succ alternatingPrefixCarrier d r]
      have h1 : d + 7 + 1 = d + 8 := by omega
      rw [h1, ih1 r, ih0 r, ih1 (r + 1)]

/-- **PROVED (Zero `sorry`)**: Exact $7 \times 4$ Toroidal Crystal Periodicity of `alternatingTriangleValue`. -/
theorem alternatingTriangleValue_mod_seven_four (d r : Nat) :
    alternatingTriangleValue d r = alternatingTriangleValue (d % 7) (r % 4) := by
  have hStep : ∀ (q d0 : Nat), alternatingTriangleValue (d0 + 7 * q) r = alternatingTriangleValue d0 r := by
    intro q
    induction q with
    | zero => intro d0; rfl
    | succ q ih =>
        intro d0
        have hAdd : d0 + 7 * (q + 1) = (d0 + 7 * q) + 7 := by omega
        rw [hAdd, (alternatingTriangleValue_depth_add_seven_pair (d0 + 7 * q)).1 r, ih d0]
  have hDecomp : d = d % 7 + 7 * (d / 7) := (Nat.mod_add_div d 7).symm
  conv => lhs; rw [hDecomp]
  rw [hStep (d / 7) (d % 7)]
  exact alternatingTriangleValue_row_mod_four (d % 7) r

/-- **PROVED (Zero `sorry`)**:
    No carrier `b` that alternates (`b i = decide (i % 2 = 1)`) up to `M / 2` can survive
    stages `s = 0` and `s = 1` of `SubDiagSurvives b M`. -/
theorem alternating_prefix_refuted_by_stage_one
    (b : Nat → Bool) (M : Nat)
    (hAlt : ∀ i : Nat, i ≤ M / 2 → b i = decide (i % 2 = 1))
    (hSurv : SubDiagSurvives b M) : False := by
  have h00 : subDiag b M 0 0 = alternatingTriangleValue (M % 7) 0 := by
    unfold subDiag alternatingTriangleValue
    rw [Nat.add_zero, Nat.add_zero]
    rw [reconLeft_cone_locality b alternatingPrefixCarrier M 0 (fun i hi => hAlt i (by omega))]
    exact alternatingTriangleValue_mod_seven_four M 0
  have h10 : subDiag b M 1 0 = alternatingTriangleValue (M % 7) 1 := by
    unfold subDiag alternatingTriangleValue
    rw [Nat.add_zero, Nat.zero_add]
    rw [reconLeft_cone_locality b alternatingPrefixCarrier M 1 (fun i hi => hAlt i (by omega))]
    exact alternatingTriangleValue_mod_seven_four M 1
  have h01 : subDiag b M 0 1 = alternatingTriangleValue ((M + 1) % 7) 1 := by
    unfold subDiag alternatingTriangleValue
    rw [Nat.add_zero]
    rw [reconLeft_cone_locality b alternatingPrefixCarrier (M + 1) 1 (fun i hi => hAlt i (by omega))]
    exact alternatingTriangleValue_mod_seven_four (M + 1) 1
  have hs0 := hSurv 0
  have hs1 := hSurv 1
  have hM7 : M % 7 = 0 ∨ M % 7 = 1 ∨ M % 7 = 2 ∨ M % 7 = 3 ∨
             M % 7 = 4 ∨ M % 7 = 5 ∨ M % 7 = 6 := by omega
  rcases hM7 with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6
  · have h := hs0.2; rw [h10, hm0] at h; revert h; decide
  · have h := hs1.1; have hm1' : (M + 1) % 7 = 2 := by omega
    rw [h01, hm1'] at h; revert h; decide
  · have h := hs0.1; rw [h00, hm2] at h; revert h; decide
  · have h := hs0.2; rw [h10, hm3] at h; revert h; decide
  · have h := hs0.2; rw [h10, hm4] at h; revert h; decide
  · have h := hs0.2; rw [h10, hm5] at h; revert h; decide
  · have h := hs0.2; rw [h10, hm6] at h; revert h; decide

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
    (hz0 : b k0 = false) (hz1 : b (k0 + 1) = false) (hz2 : b (k0 - 1) = true)
    (hDefect : FaultLineDefectAt b k0 1 (2 * k0 + 3))
    (hPinch : BranchCTailPinchedUpTo b M k0 (branchCHorizon M k0)) :
    TailForcesAdjacentOnes b k0 (branchCHorizon M k0) := by
  sorry

theorem branch_c_fault_wavefront_forces_adjacent_ones
    (b : Nat → Bool) (M k0 : Nat)
    (hk0 : 4 ≤ k0) (hEven : k0 % 2 = 0) (hlt : 2 * k0 < M)
    (_hAlt : ∀ i : Nat, i < k0 → b i = decide (i % 2 = 1))
    (hz0 : b k0 = false) (hz1 : b (k0 + 1) = false) (hz2 : b (k0 - 1) = true)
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
    (hz0 : b k0 = false) (hz1 : b (k0 + 1) = false) (hz2 : b (k0 - 1) = true)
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
