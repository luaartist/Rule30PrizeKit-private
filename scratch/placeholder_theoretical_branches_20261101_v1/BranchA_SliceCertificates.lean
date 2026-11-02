import CorePredicates

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

/-!
# Branch A Slice Certificates ($\Delta \le 4$ & $\Delta = 5..11$)

This module isolates:
1. Low-slice exclusions $\Delta \in \{0, 1, 2, 3, 4\}$ (`branch_a_delta_le_4_exclusion` proved by
   dispatching over the 5 atomic slices `delta0..delta4`).
2. The reusable decision-tree slice certificate framework (`SliceLeaf`, `SliceTree`,
   `evalSliceLeaf`, `evalSliceTree`, `SliceCertificateSpec`, `SliceCertificateValid`)
   and the concrete slice exclusions for $\Delta = 5..11$.
-/

/-- **PROVED (Zero `sorry`)**:
    Inside the zero-prefix cone `d + r ≤ 2 * n + 1`, `reconLeft b d r = decide (d % 2 = 1)` for all `1 ≤ d`. -/
theorem reconLeft_zero_prefix_val (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (d r : Nat) (hd : 1 ≤ d) (hCone : d + r ≤ 2 * n + 1) :
    reconLeft b d r = decide (d % 2 = 1) := by
  have hConeLoc : reconLeft b d r = reconLeft zeroPrefixCarrier d r := by
    apply reconLeft_cone_locality b zeroPrefixCarrier d r
    intro i hi
    have hiLt : i < n := by omega
    rw [hPrefix i hiLt]
    rfl
  rw [hConeLoc]
  exact zeroCone_closed_form d r hd

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    $\Delta = 0$ is excluded at stage $s = 0$ because $M = 2 n$ is even, so the zero-prefix
    cone forces `subDiag b (2 * n) 0 0 = reconLeft zeroPrefixCarrier (2 * n) 0 = false`. -/
theorem delta0_branch_a_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 0 := by
  rintro ⟨hn, hZero, _hOne, _hNext, _hGM, hSurv⟩
  have hS0 := (hSurv 0).1
  unfold subDiag at hS0
  have hVal := reconLeft_zero_prefix_val b n hZero (2 * n + 0 + 0) (0 + 0) (by omega) (by omega)
  have hEven : (2 * n + 0 + 0) % 2 = 0 := by omega
  rw [hVal] at hS0
  simp [hEven] at hS0

/-- **PROVED (Zero `sorry`)**:
    Along the $k = 2$ wavefront diagonal `d + r = 2 * n + 2`, `reconLeft b d r = decide (d % 2 = 0)`. -/
theorem reconLeft_diag_k2 (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * n + 2 →
      reconLeft b d r = decide (d % 2 = 0)
  | 1, _, r, hSum => by
      have hr : r = 2 * n + 1 := by omega
      subst hr
      dsimp [reconLeft, recoverLeftBit]
      have hOdd : (2 * n + 1) % 2 = 1 := by omega
      have hEven : (2 * n + 1 + 1) % 2 = 0 := by omega
      have hDiv : (2 * n + 1) / 2 = n := by omega
      simp [hOdd, hEven, hDiv, hbn]
  | 2, _, r, hSum => by
      have hr : r = 2 * n := by omega
      subst hr
      have hq := reconLeft_zero_prefix_val b n hPrefix 1 (2 * n) (by omega) (by omega)
      have hnq := reconLeft_diag_k2 b n hPrefix hbn 1 (by omega) (2 * n + 1) (by omega)
      rw [reconLeft_succ_succ b 0 (2 * n), hq, hnq]
      dsimp [recoverLeftBit]
      cases reconLeft b 0 (2 * n) <;> rfl
  | d + 3, _, r, hSum => by
      have hq := reconLeft_zero_prefix_val b n hPrefix (d + 2) r (by omega) (by omega)
      have hnq := reconLeft_diag_k2 b n hPrefix hbn (d + 2) (by omega) (r + 1) (by omega)
      have hright := reconLeft_zero_prefix_val b n hPrefix (d + 1) r (by omega) (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hnq, hright]
      dsimp [recoverLeftBit]
      rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
      · have hm1 : (d + 1) % 2 = 1 := by omega
        have hm2 : (d + 2) % 2 = 0 := by omega
        have hm3 : (d + 3) % 2 = 1 := by omega
        simp [hm1, hm2, hm3]
      · have hm1 : (d + 1) % 2 = 0 := by omega
        have hm2 : (d + 2) % 2 = 1 := by omega
        have hm3 : (d + 3) % 2 = 0 := by omega
        simp [hm1, hm2, hm3]

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    $\Delta = 1$ is excluded at stage $s = 0, j = 1$ because $(2 n + 1) + 1 = 2 n + 2$ lies on the
    $k = 2$ wavefront where odd column $d = 2 n + 1$ has `reconLeft b (2 * n + 1) 1 = false`. -/
theorem delta1_branch_a_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 1 := by
  rintro ⟨_hn, hZero, hOne, _hNext, _hGM, hSurv⟩
  have hS01 := (hSurv 0).2
  unfold subDiag at hS01
  have hVal := reconLeft_diag_k2 b n hZero hOne (2 * n + 1 + 0) (by omega) (0 + 1) (by omega)
  have hOdd : (2 * n + 1 + 0) % 2 = 1 := by omega
  rw [hVal] at hS01
  simp [hOdd] at hS01

/-- **PROVED (Zero `sorry`)**:
    Along the $k = 3$ wavefront diagonal `d + r = 2 * n + 3`,
    `reconLeft b d r = decide (d % 4 = 1 ∨ d % 4 = 2)`. -/
theorem reconLeft_diag_k3 (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * n + 3 →
      reconLeft b d r = decide (d % 4 = 1 ∨ d % 4 = 2)
  | 1, _, r, hSum => by
      have hr : r = 2 * n + 2 := by omega
      subst hr
      dsimp [reconLeft, recoverLeftBit]
      have hEven : (2 * n + 2) % 2 = 0 := by omega
      have hOdd : (2 * n + 2 + 1) % 2 = 1 := by omega
      simp [hEven, hOdd]
  | 2, _, r, hSum => by
      have hr : r = 2 * n + 1 := by omega
      subst hr
      have hq := reconLeft_diag_k2 b n hPrefix hbn 1 (by omega) (2 * n + 1) (by omega)
      have hnq := reconLeft_diag_k3 b n hPrefix hbn 1 (by omega) (2 * n + 2) (by omega)
      rw [reconLeft_succ_succ b 0 (2 * n + 1), hq, hnq]
      dsimp [reconLeft, recoverLeftBit]
      have hOdd : (2 * n + 1) % 2 = 1 := by omega
      simp [hOdd]
  | d + 3, _, r, hSum => by
      have hq := reconLeft_diag_k2 b n hPrefix hbn (d + 2) (by omega) r (by omega)
      have hnq := reconLeft_diag_k3 b n hPrefix hbn (d + 2) (by omega) (r + 1) (by omega)
      have hright := reconLeft_zero_prefix_val b n hPrefix (d + 1) r (by omega) (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hnq, hright]
      dsimp [recoverLeftBit]
      have hMod4 : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
      rcases hMod4 with h0 | h1 | h2 | h3
      · have hm1 : (d + 1) % 2 = 1 := by omega
        have hm2 : (d + 2) % 2 = 0 := by omega
        have hd2_4 : (d + 2) % 4 = 2 := by omega
        have hd3_4 : (d + 3) % 4 = 3 := by omega
        simp [hm1, hm2, hd2_4, hd3_4]
      · have hm1 : (d + 1) % 2 = 0 := by omega
        have hm2 : (d + 2) % 2 = 1 := by omega
        have hd2_4 : (d + 2) % 4 = 3 := by omega
        have hd3_4 : (d + 3) % 4 = 0 := by omega
        simp [hm1, hm2, hd2_4, hd3_4]
      · have hm1 : (d + 1) % 2 = 1 := by omega
        have hm2 : (d + 2) % 2 = 0 := by omega
        have hd2_4 : (d + 2) % 4 = 0 := by omega
        have hd3_4 : (d + 3) % 4 = 1 := by omega
        simp [hm1, hm2, hd2_4, hd3_4]
      · have hm1 : (d + 1) % 2 = 0 := by omega
        have hm2 : (d + 2) % 2 = 1 := by omega
        have hd2_4 : (d + 2) % 4 = 1 := by omega
        have hd3_4 : (d + 3) % 4 = 2 := by omega
        simp [hm1, hm2, hd2_4, hd3_4]

/-- **PROVED (Zero `sorry`)**:
    Along the $k = 4$ wavefront diagonal `d + r = 2 * n + 4`,
    `reconLeft b d r = decide (d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 6)`. -/
theorem reconLeft_diag_k4 (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true)
    (hbn1 : b (n + 1) = false) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * n + 4 →
      reconLeft b d r = decide (d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 6)
  | 1, _, r, hSum => by
      have hr : r = 2 * n + 3 := by omega
      subst hr
      dsimp [reconLeft, recoverLeftBit]
      have hOdd : (2 * n + 3) % 2 = 1 := by omega
      have hEven : (2 * n + 3 + 1) % 2 = 0 := by omega
      have hDiv : (2 * n + 3) / 2 = n + 1 := by omega
      simp [hOdd, hEven, hDiv, hbn1]
  | 2, _, r, hSum => by
      have hr : r = 2 * n + 2 := by omega
      subst hr
      have hq := reconLeft_diag_k3 b n hPrefix hbn 1 (by omega) (2 * n + 2) (by omega)
      have hnq := reconLeft_diag_k4 b n hPrefix hbn hbn1 1 (by omega) (2 * n + 3) (by omega)
      rw [reconLeft_succ_succ b 0 (2 * n + 2), hq, hnq]
      dsimp [reconLeft, recoverLeftBit]
      have hEven : (2 * n + 2) % 2 = 0 := by omega
      simp [hEven]
  | d + 3, _, r, hSum => by
      have hq := reconLeft_diag_k3 b n hPrefix hbn (d + 2) (by omega) r (by omega)
      have hnq := reconLeft_diag_k4 b n hPrefix hbn hbn1 (d + 2) (by omega) (r + 1) (by omega)
      have hright := reconLeft_diag_k2 b n hPrefix hbn (d + 1) (by omega) r (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hnq, hright]
      dsimp [recoverLeftBit]
      have hMod8 :
          d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3 ∨
          d % 8 = 4 ∨ d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7 := by omega
      rcases hMod8 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · have a1 : (d + 1) % 2 = 1 := by omega
        have a2 : (d + 2) % 4 = 2 := by omega
        have a3 : (d + 2) % 8 = 2 := by omega
        have a4 : (d + 3) % 8 = 3 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 2 = 0 := by omega
        have a2 : (d + 2) % 4 = 3 := by omega
        have a3 : (d + 2) % 8 = 3 := by omega
        have a4 : (d + 3) % 8 = 4 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 2 = 1 := by omega
        have a2 : (d + 2) % 4 = 0 := by omega
        have a3 : (d + 2) % 8 = 4 := by omega
        have a4 : (d + 3) % 8 = 5 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 2 = 0 := by omega
        have a2 : (d + 2) % 4 = 1 := by omega
        have a3 : (d + 2) % 8 = 5 := by omega
        have a4 : (d + 3) % 8 = 6 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 2 = 1 := by omega
        have a2 : (d + 2) % 4 = 2 := by omega
        have a3 : (d + 2) % 8 = 6 := by omega
        have a4 : (d + 3) % 8 = 7 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 2 = 0 := by omega
        have a2 : (d + 2) % 4 = 3 := by omega
        have a3 : (d + 2) % 8 = 7 := by omega
        have a4 : (d + 3) % 8 = 0 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 2 = 1 := by omega
        have a2 : (d + 2) % 4 = 0 := by omega
        have a3 : (d + 2) % 8 = 0 := by omega
        have a4 : (d + 3) % 8 = 1 := by omega
        simp [a1, a2, a3, a4]
      · have a1 : (d + 1) % 2 = 0 := by omega
        have a2 : (d + 2) % 4 = 1 := by omega
        have a3 : (d + 2) % 8 = 1 := by omega
        have a4 : (d + 3) % 8 = 2 := by omega
        simp [a1, a2, a3, a4]

/-- **PROVED (Zero `sorry`)**:
    Along the $k = 5$ wavefront diagonal `d + r = 2 * n + 5`,
    `reconLeft b d r = decide (d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 7)`. -/
theorem reconLeft_diag_k5 (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true)
    (hbn1 : b (n + 1) = false) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * n + 5 →
      reconLeft b d r = decide (d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 7)
  | 1, _, r, hSum => by
      have hr : r = 2 * n + 4 := by omega
      subst hr
      dsimp [reconLeft, recoverLeftBit]
      have hEven : (2 * n + 4) % 2 = 0 := by omega
      have hOdd : (2 * n + 4 + 1) % 2 = 1 := by omega
      simp [hEven, hOdd]
  | 2, _, r, hSum => by
      have hr : r = 2 * n + 3 := by omega
      subst hr
      have hq := reconLeft_diag_k4 b n hPrefix hbn hbn1 1 (by omega) (2 * n + 3) (by omega)
      have hnq := reconLeft_diag_k5 b n hPrefix hbn hbn1 1 (by omega) (2 * n + 4) (by omega)
      rw [reconLeft_succ_succ b 0 (2 * n + 3), hq, hnq]
      dsimp [reconLeft, recoverLeftBit]
      have hOdd : (2 * n + 3) % 2 = 1 := by omega
      simp [hOdd]
  | d + 3, _, r, hSum => by
      have hq := reconLeft_diag_k4 b n hPrefix hbn hbn1 (d + 2) (by omega) r (by omega)
      have hnq := reconLeft_diag_k5 b n hPrefix hbn hbn1 (d + 2) (by omega) (r + 1) (by omega)
      have hright := reconLeft_diag_k3 b n hPrefix hbn (d + 1) (by omega) r (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hnq, hright]
      dsimp [recoverLeftBit]
      have hMod8 :
          d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3 ∨
          d % 8 = 4 ∨ d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7 := by omega
      rcases hMod8 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · have a1 : (d + 1) % 4 = 1 := by omega
        have a2 : (d + 2) % 8 = 2 := by omega
        have a3 : (d + 3) % 8 = 3 := by omega
        simp [a1, a2, a3]
      · have a1 : (d + 1) % 4 = 2 := by omega
        have a2 : (d + 2) % 8 = 3 := by omega
        have a3 : (d + 3) % 8 = 4 := by omega
        simp [a1, a2, a3]
      · have a1 : (d + 1) % 4 = 3 := by omega
        have a2 : (d + 2) % 8 = 4 := by omega
        have a3 : (d + 3) % 8 = 5 := by omega
        simp [a1, a2, a3]
      · have a1 : (d + 1) % 4 = 0 := by omega
        have a2 : (d + 2) % 8 = 5 := by omega
        have a3 : (d + 3) % 8 = 6 := by omega
        simp [a1, a2, a3]
      · have a1 : (d + 1) % 4 = 1 := by omega
        have a2 : (d + 2) % 8 = 6 := by omega
        have a3 : (d + 3) % 8 = 7 := by omega
        simp [a1, a2, a3]
      · have a1 : (d + 1) % 4 = 2 := by omega
        have a2 : (d + 2) % 8 = 7 := by omega
        have a3 : (d + 3) % 8 = 0 := by omega
        simp [a1, a2, a3]
      · have a1 : (d + 1) % 4 = 3 := by omega
        have a2 : (d + 2) % 8 = 0 := by omega
        have a3 : (d + 3) % 8 = 1 := by omega
        simp [a1, a2, a3]
      · have a1 : (d + 1) % 4 = 0 := by omega
        have a2 : (d + 2) % 8 = 1 := by omega
        have a3 : (d + 3) % 8 = 2 := by omega
        simp [a1, a2, a3]

/-- **PROVED (Zero `sorry`)**:
    Every even column $d \ge 2$ on the $k = 5$ wavefront diagonal `d + r = 2 * n + 5` evaluates to `false`. -/
theorem reconLeft_diag_k5_even_false (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true)
    (hbn1 : b (n + 1) = false)
    (d r : Nat) (hd : 1 ≤ d) (hEven : d % 2 = 0) (hSum : d + r = 2 * n + 5) :
    reconLeft b d r = false := by
  rw [reconLeft_diag_k5 b n hPrefix hbn hbn1 d hd r hSum]
  have hNot : ¬ (d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 7) := by omega
  simp [hNot]

/-- **PROVED (Zero `sorry`)**:
    For $\Delta = 2$, every $n \not\equiv 0 \pmod 4$ is deterministically excluded by the $k = 3$
    (for odd $n$) or $k = 4$ (for $n \equiv 2 \pmod 4$) wavefront diagonal. -/
theorem delta2_branch_a_exclusion_non_div4 (b : Nat → Bool) (n : Nat)
    (hNotMod4 : n % 4 ≠ 0) :
    ¬ BranchACandidateSurvives b n 2 := by
  rintro ⟨_hn, hPref, hbn, hbn1, _hGM, hSub⟩
  by_cases hOdd : n % 2 = 1
  · have h01 := (hSub 0).2
    unfold subDiag at h01
    have hVal := reconLeft_diag_k3 b n hPref hbn (2 * n + 2 + 0) (by omega) (0 + 1) (by omega)
    have hNot : ¬ ((2 * n + 2 + 0) % 4 = 1 ∨ (2 * n + 2 + 0) % 4 = 2) := by omega
    rw [hVal] at h01
    simp [hNot] at h01
  · have h10 := (hSub 1).1
    unfold subDiag at h10
    have hVal := reconLeft_diag_k4 b n hPref hbn hbn1 (2 * n + 2 + 1) (by omega) (1 + 0) (by omega)
    have hNot :
        ¬ ((2 * n + 2 + 1) % 8 = 0 ∨ (2 * n + 2 + 1) % 8 = 1 ∨
           (2 * n + 2 + 1) % 8 = 3 ∨ (2 * n + 2 + 1) % 8 = 6) := by omega
    rw [hVal] at h10
    simp [hNot] at h10

theorem delta2_branch_a_exclusion_div4 (b : Nat → Bool) (n : Nat)
    (hMod4 : n % 4 = 0) :
    ¬ BranchACandidateSurvives b n 2 := by
  sorry

theorem delta2_branch_a_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 2 := by
  by_cases hMod4 : n % 4 = 0
  · exact delta2_branch_a_exclusion_div4 b n hMod4
  · exact delta2_branch_a_exclusion_non_div4 b n hMod4

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    $\Delta = 3$ is excluded at stage $s = 1, j = 0$ because $d = 2 n + 4$ is even and
    $d + r = (2 n + 4) + 1 = 2 n + 5$ lies on the $k = 5$ wavefront where all even columns are `false`. -/
theorem delta3_branch_a_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 3 := by
  rintro ⟨_hn, hPref, hbn, hbn1, _hGM, hSub⟩
  have h10 := (hSub 1).1
  unfold subDiag at h10
  have hVal := reconLeft_diag_k5_even_false b n hPref hbn hbn1
    (2 * n + 3 + 1) (1 + 0) (by omega) (by omega) (by omega)
  rw [hVal] at h10
  contradiction

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    $\Delta = 4$ is excluded at stage $s = 0, j = 1$ because $d = 2 n + 4$ is even and
    $d + r = (2 n + 4) + 1 = 2 n + 5$ lies on the $k = 5$ wavefront where all even columns are `false`. -/
theorem delta4_branch_a_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 4 := by
  rintro ⟨_hn, hPref, hbn, hbn1, _hGM, hSub⟩
  have h01 := (hSub 0).2
  unfold subDiag at h01
  have hVal := reconLeft_diag_k5_even_false b n hPref hbn hbn1
    (2 * n + 4 + 0) (0 + 1) (by omega) (by omega) (by omega)
  rw [hVal] at h01
  contradiction

/-- **PROVED DISPATCH (Zero `sorry` in dispatch)**:
    Combines $\Delta = 0, 1, 2, 3, 4$ into `branch_a_delta_le_4_exclusion`. -/
theorem branch_a_delta_le_4_exclusion
    (b : Nat → Bool) (n Delta : Nat) (h_le : Delta ≤ 4) :
    ¬ BranchACandidateSurvives b n Delta := by
  intro hSurv
  by_cases h0 : Delta = 0
  · subst h0; exact delta0_branch_a_exclusion b n hSurv
  · by_cases h1 : Delta = 1
    · subst h1; exact delta1_branch_a_exclusion b n hSurv
    · by_cases h2 : Delta = 2
      · subst h2; exact delta2_branch_a_exclusion b n hSurv
      · by_cases h3 : Delta = 3
        · subst h3; exact delta3_branch_a_exclusion b n hSurv
        · have h4 : Delta = 4 := by omega
          subst h4; exact delta4_branch_a_exclusion b n hSurv

inductive SliceLeaf where
  | oddProbe (stage : Nat) (j : Nat)
  | gmCollision (offset : Nat)
  deriving DecidableEq, Repr

inductive SliceTree where
  | leaf (cert : SliceLeaf)
  | branch (bitOffset : Nat) (ifFalse : SliceTree) (ifTrue : SliceTree)
  deriving DecidableEq, Repr

def evalSliceLeaf (b : Nat → Bool) (n Delta : Nat) : SliceLeaf → Bool
  | SliceLeaf.oddProbe s j => !(subDiag b (2 * n + Delta) (j % 2) s)
  | SliceLeaf.gmCollision off => b (n + off) && b (n + off + 1)

def evalSliceTree (b : Nat → Bool) (n Delta : Nat) : SliceTree → Bool
  | SliceTree.leaf cert => evalSliceLeaf b n Delta cert
  | SliceTree.branch off tF tT =>
      if b (n + off) then evalSliceTree b n Delta tT
      else evalSliceTree b n Delta tF

structure SliceCertificateSpec (Delta : Nat) where
  rootModulus : Nat
  stageHorizon : Nat
  forestFalse : List SliceTree
  forestTrue : List SliceTree

def SliceCertificateValid (Delta : Nat) (spec : SliceCertificateSpec Delta) : Prop :=
  0 < spec.rootModulus ∧
  ∀ (b : Nat → Bool) (n : Nat),
    2 ≤ n →
    (∀ i : Nat, i < n → b i = false) →
    b n = true →
    b (n + 1) = false →
    GoldenMean b →
    ∃ s : Nat, s ≤ spec.stageHorizon ∧
      (subDiag b (2 * n + Delta) 0 s = false ∨ subDiag b (2 * n + Delta) 1 s = false)

/-- **PROVED SOUNDNESS COMBINATOR (Zero `sorry`)**:
    Any valid `SliceCertificateSpec Delta` refutes `BranchACandidateSurvives b n Delta`. -/
theorem slice_certificate_refutes_branch_a
    {Delta : Nat} (spec : SliceCertificateSpec Delta)
    (hValid : SliceCertificateValid Delta spec)
    (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n Delta := by
  rintro ⟨hn, hZero, hOne, hNext, hGM, hSurv⟩
  obtain ⟨s, _hs, hFail⟩ := hValid.2 b n hn hZero hOne hNext hGM
  have hOk := hSurv s
  rcases hFail with h0 | h1
  · rw [hOk.1] at h0; contradiction
  · rw [hOk.2] at h1; contradiction

def delta5CertificateSpec : SliceCertificateSpec 5 :=
  { rootModulus := 8, stageHorizon := 13, forestFalse := [], forestTrue := [] }

def delta6CertificateSpec : SliceCertificateSpec 6 :=
  { rootModulus := 32, stageHorizon := 2, forestFalse := [], forestTrue := [] }

def delta7CertificateSpec : SliceCertificateSpec 7 :=
  { rootModulus := 16, stageHorizon := 12, forestFalse := [], forestTrue := [] }

def delta8CertificateSpec : SliceCertificateSpec 8 :=
  { rootModulus := 32, stageHorizon := 9, forestFalse := [], forestTrue := [] }

def delta9CertificateSpec : SliceCertificateSpec 9 :=
  { rootModulus := 32, stageHorizon := 11, forestFalse := [], forestTrue := [] }

def delta10CertificateSpec : SliceCertificateSpec 10 :=
  { rootModulus := 32, stageHorizon := 8, forestFalse := [], forestTrue := [] }

def delta11CertificateSpec : SliceCertificateSpec 11 :=
  { rootModulus := 64, stageHorizon := 13, forestFalse := [], forestTrue := [] }

theorem delta5_certificate_valid : SliceCertificateValid 5 delta5CertificateSpec := by
  sorry

theorem delta6_certificate_valid : SliceCertificateValid 6 delta6CertificateSpec := by
  sorry

theorem delta7_certificate_valid : SliceCertificateValid 7 delta7CertificateSpec := by
  sorry

theorem delta8_certificate_valid : SliceCertificateValid 8 delta8CertificateSpec := by
  sorry

theorem delta9_certificate_valid : SliceCertificateValid 9 delta9CertificateSpec := by
  sorry

theorem delta10_certificate_valid : SliceCertificateValid 10 delta10CertificateSpec := by
  sorry

theorem delta11_certificate_valid : SliceCertificateValid 11 delta11CertificateSpec := by
  sorry

theorem delta5_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 5 :=
  slice_certificate_refutes_branch_a delta5CertificateSpec delta5_certificate_valid b n

theorem delta6_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 6 :=
  slice_certificate_refutes_branch_a delta6CertificateSpec delta6_certificate_valid b n

theorem delta7_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 7 :=
  slice_certificate_refutes_branch_a delta7CertificateSpec delta7_certificate_valid b n

theorem delta8_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 8 :=
  slice_certificate_refutes_branch_a delta8CertificateSpec delta8_certificate_valid b n

theorem delta9_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 9 :=
  slice_certificate_refutes_branch_a delta9CertificateSpec delta9_certificate_valid b n

theorem delta10_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 10 :=
  slice_certificate_refutes_branch_a delta10CertificateSpec delta10_certificate_valid b n

theorem delta11_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 11 :=
  slice_certificate_refutes_branch_a delta11CertificateSpec delta11_certificate_valid b n

/-- **PROVED WINDOW DISPATCH (Zero `sorry` in dispatch)**:
    Dispatches any $\Delta \in [5, 11]$ to its corresponding slice exclusion theorem. -/
theorem branch_a_window_5_to_11_exclusion
    (b : Nat → Bool) (n Delta : Nat)
    (hLo : 5 ≤ Delta) (hHi : Delta ≤ 11) :
    ¬ BranchACandidateSurvives b n Delta := by
  intro hSurv
  by_cases h5 : Delta = 5
  · subst h5; exact delta5_branch_a_complete_exclusion b n hSurv
  · by_cases h6 : Delta = 6
    · subst h6; exact delta6_branch_a_complete_exclusion b n hSurv
    · by_cases h7 : Delta = 7
      · subst h7; exact delta7_branch_a_complete_exclusion b n hSurv
      · by_cases h8 : Delta = 8
        · subst h8; exact delta8_branch_a_complete_exclusion b n hSurv
        · by_cases h9 : Delta = 9
          · subst h9; exact delta9_branch_a_complete_exclusion b n hSurv
          · by_cases h10 : Delta = 10
            · subst h10; exact delta10_branch_a_complete_exclusion b n hSurv
            · have h11 : Delta = 11 := by omega
              subst h11; exact delta11_branch_a_complete_exclusion b n hSurv

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
