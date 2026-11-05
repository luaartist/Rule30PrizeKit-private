import CorePredicates
import Rule30Delta8SliceCertificateChecker
import Rule30Delta9SliceCertificateChecker
import Rule30Delta10SliceCertificateChecker
import Rule30Delta11SliceCertificateChecker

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

/-!
### Wavefront Diagonals $k = 6, 7, 8, 9, 10$ and Complete `0 sorry` Exclusion of $\Delta = 2$ ($4 \mid n$)
-/

def diagK4Val (m : Nat) : Bool :=
  decide (m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 6)

def diagK5Val (m : Nat) : Bool :=
  decide (m = 1 ∨ m = 3 ∨ m = 7)

theorem reconLeft_diag_k4_val (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true)
    (hbn1 : b (n + 1) = false)
    (d : Nat) (hd : 1 ≤ d) (r : Nat) (hSum : d + r = 2 * n + 4) :
    reconLeft b d r = diagK4Val (d % 8) := by
  rw [reconLeft_diag_k4 b n hPrefix hbn hbn1 d hd r hSum]
  rfl

theorem reconLeft_diag_k5_val (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true)
    (hbn1 : b (n + 1) = false)
    (d : Nat) (hd : 1 ≤ d) (r : Nat) (hSum : d + r = 2 * n + 5) :
    reconLeft b d r = diagK5Val (d % 8) := by
  rw [reconLeft_diag_k5 b n hPrefix hbn hbn1 d hd r hSum]
  rfl

/-- Period-16 base pattern along the $k = 6$ wavefront diagonal `d + r = 2 * n + 6`
    when `b (n + 2) = false`: `d % 16 ∈ {0, 1, 3, 5, 6, 7, 10, 12}`. -/
def diagK6Base (d : Nat) : Bool :=
  decide
    (d % 16 = 0 ∨ d % 16 = 1 ∨ d % 16 = 3 ∨ d % 16 = 5 ∨
     d % 16 = 6 ∨ d % 16 = 7 ∨ d % 16 = 10 ∨ d % 16 = 12)

def diagK6BaseVal (m : Nat) : Bool :=
  decide
    (m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 5 ∨
     m = 6 ∨ m = 7 ∨ m = 10 ∨ m = 12)

theorem diagK6_step_fin (b2 : Bool) :
    ∀ m : Fin 16,
      recoverLeftBit
        (diagK5Val ((m.1 + 2) % 8))
        (diagK4Val ((m.1 + 1) % 8))
        (xor b2 (diagK6BaseVal ((m.1 + 2) % 16))) =
      xor b2 (diagK6BaseVal ((m.1 + 3) % 16)) := by
  revert b2; decide

/-- **PROVED (Zero `sorry`)**:
    Along the $k = 6$ wavefront diagonal `d + r = 2 * n + 6`, for EVERY carrier `b` with
    zero prefix `< n`, `b n = true`, and `b (n + 1) = false`,
    `reconLeft b d r = xor (b (n + 2)) (diagK6Base d)`. -/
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
      have hq := reconLeft_diag_k5_val b n hPrefix hbn hbn1 (d + 2) (by omega) r (by omega)
      have hnq := reconLeft_diag_k6 b n hPrefix hbn hbn1 (d + 2) (by omega) (r + 1) (by omega)
      have hright := reconLeft_diag_k4_val b n hPrefix hbn hbn1 (d + 1) (by omega) r (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hnq, hright]
      unfold diagK6Base
      let m : Fin 16 := ⟨d % 16, Nat.mod_lt d (by decide)⟩
      have hm1 : (d + 1) % 8 = (m.1 + 1) % 8 := by dsimp [m]; omega
      have hm2 : (d + 2) % 8 = (m.1 + 2) % 8 := by dsimp [m]; omega
      have hm3 : (d + 2) % 16 = (m.1 + 2) % 16 := by dsimp [m]; omega
      have hm4 : (d + 3) % 16 = (m.1 + 3) % 16 := by dsimp [m]; omega
      rw [hm1, hm2, hm3, hm4]
      exact diagK6_step_fin (b (n + 2)) m

/-- **PROVED (Zero `sorry`)**:
    For any $\Delta = 2$ Branch A survivor (`BranchACandidateSurvives b n 2`) with `n % 4 = 0`,
    stage `s = 2, j = 0` (`d = 2 * n + 4, r = 2, d + r = 2 * n + 6`) uniquely forces
    `b (n + 2) = decide (n % 8 = 0)`. -/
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

/-- **PROVED (Zero `sorry`)**:
    When `n % 8 = 0`, any $\Delta = 2$ Branch A survivor has `b (n + 2) = true` and `b (n + 3) = false`. -/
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

/-- Period-32 pattern along the $k = 7$ wavefront diagonal `d + r = 2 * n + 7` as a function of
    `b2 = b (n + 2)` and `m = d % 32`. -/
def diagK7Val (b2 : Bool) (m : Nat) : Bool :=
  if b2 then
    decide
      (m = 1 ∨ m = 2 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 10 ∨ m = 12 ∨
       m = 14 ∨ m = 16 ∨ m = 19 ∨ m = 20 ∨ m = 25 ∨ m = 27 ∨ m = 29 ∨ m = 31)
  else
    decide
      (m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 10 ∨ m = 13 ∨ m = 14 ∨
       m = 15 ∨ m = 16 ∨ m = 18 ∨ m = 20 ∨ m = 22 ∨ m = 24 ∨ m = 27 ∨ m = 28)

theorem diagK7_step_fin (b2 : Bool) :
    ∀ m : Fin 32,
      recoverLeftBit
        (xor b2 (diagK6BaseVal ((m.1 + 2) % 16)))
        (diagK5Val ((m.1 + 1) % 8))
        (diagK7Val b2 ((m.1 + 2) % 32)) =
      diagK7Val b2 ((m.1 + 3) % 32) := by
  revert b2; decide

/-- **PROVED (Zero `sorry`)**:
    Along the $k = 7$ wavefront diagonal `d + r = 2 * n + 7`, `reconLeft b d r = diagK7Val (b (n + 2)) (d % 32)`. -/
theorem reconLeft_diag_k7 (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true)
    (hbn1 : b (n + 1) = false) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * n + 7 →
      reconLeft b d r = diagK7Val (b (n + 2)) (d % 32)
  | 1, _, r, hSum => by
      have hr : r = 2 * n + 6 := by omega
      subst hr
      dsimp [reconLeft, recoverLeftBit, diagK7Val]
      have hEven : (2 * n + 6) % 2 = 0 := by omega
      have hOdd : (2 * n + 6 + 1) % 2 = 1 := by omega
      cases b (n + 2) <;> simp [hEven, hOdd]
  | 2, _, r, hSum => by
      have hr : r = 2 * n + 5 := by omega
      subst hr
      have hq := reconLeft_diag_k6 b n hPrefix hbn hbn1 1 (by omega) (2 * n + 5) (by omega)
      have hnq := reconLeft_diag_k7 b n hPrefix hbn hbn1 1 (by omega) (2 * n + 6) (by omega)
      rw [reconLeft_succ_succ b 0 (2 * n + 5), hq, hnq]
      dsimp [reconLeft, recoverLeftBit, diagK6Base, diagK7Val]
      have hOdd : (2 * n + 5) % 2 = 1 := by omega
      cases b (n + 2) <;> simp [hOdd]
  | d + 3, _, r, hSum => by
      have hq := reconLeft_diag_k6 b n hPrefix hbn hbn1 (d + 2) (by omega) r (by omega)
      have hnq := reconLeft_diag_k7 b n hPrefix hbn hbn1 (d + 2) (by omega) (r + 1) (by omega)
      have hright := reconLeft_diag_k5_val b n hPrefix hbn hbn1 (d + 1) (by omega) r (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hnq, hright]
      change recoverLeftBit
        (xor (b (n + 2)) (diagK6BaseVal ((d + 2) % 16)))
        (diagK5Val ((d + 1) % 8))
        (diagK7Val (b (n + 2)) ((d + 2) % 32)) =
        diagK7Val (b (n + 2)) ((d + 3) % 32)
      let m : Fin 32 := ⟨d % 32, Nat.mod_lt d (by decide)⟩
      have hm1 : (d + 1) % 8 = (m.1 + 1) % 8 := by dsimp [m]; omega
      have hm2 : (d + 2) % 16 = (m.1 + 2) % 16 := by dsimp [m]; omega
      have hm3 : (d + 2) % 32 = (m.1 + 2) % 32 := by dsimp [m]; omega
      have hm4 : (d + 3) % 32 = (m.1 + 3) % 32 := by dsimp [m]; omega
      rw [hm1, hm2, hm3, hm4]
      exact diagK7_step_fin (b (n + 2)) m

/-- Period-32 pattern along the $k = 8$ wavefront diagonal `d + r = 2 * n + 8` as a function of
    `b2 = b (n + 2)`, `b3 = b (n + 3)`, and `m = d % 32`. -/
def diagK8Val (b2 b3 : Bool) (m : Nat) : Bool :=
  if b2 then
    xor b3
      (decide
        (m = 1 ∨ m = 3 ∨ m = 6 ∨ m = 8 ∨ m = 10 ∨ m = 13 ∨ m = 14 ∨ m = 16 ∨
         m = 20 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 27 ∨ m = 29 ∨ m = 31))
  else
    xor b3
      (decide
        (m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 14 ∨
         m = 16 ∨ m = 18 ∨ m = 21 ∨ m = 22 ∨ m = 24 ∨ m = 28 ∨ m = 30 ∨ m = 31))

theorem diagK8_step_fin (b2 b3 : Bool) :
    ∀ m : Fin 32,
      recoverLeftBit
        (diagK7Val b2 ((m.1 + 2) % 32))
        (xor b2 (diagK6BaseVal ((m.1 + 1) % 16)))
        (diagK8Val b2 b3 ((m.1 + 2) % 32)) =
      diagK8Val b2 b3 ((m.1 + 3) % 32) := by
  revert b2 b3; decide

/-- **PROVED (Zero `sorry`)**:
    Along the $k = 8$ wavefront diagonal `d + r = 2 * n + 8`,
    `reconLeft b d r = diagK8Val (b (n + 2)) (b (n + 3)) (d % 32)`. -/
theorem reconLeft_diag_k8 (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true)
    (hbn1 : b (n + 1) = false) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * n + 8 →
      reconLeft b d r = diagK8Val (b (n + 2)) (b (n + 3)) (d % 32)
  | 1, _, r, hSum => by
      have hr : r = 2 * n + 7 := by omega
      subst hr
      dsimp [reconLeft, recoverLeftBit, diagK8Val]
      have hOdd : (2 * n + 7) % 2 = 1 := by omega
      have hEven : (2 * n + 7 + 1) % 2 = 0 := by omega
      have hDiv : (2 * n + 7) / 2 = n + 3 := by omega
      simp [hOdd, hEven, hDiv]
  | 2, _, r, hSum => by
      have hr : r = 2 * n + 6 := by omega
      subst hr
      have hq := reconLeft_diag_k7 b n hPrefix hbn hbn1 1 (by omega) (2 * n + 6) (by omega)
      have hnq := reconLeft_diag_k8 b n hPrefix hbn hbn1 1 (by omega) (2 * n + 7) (by omega)
      rw [reconLeft_succ_succ b 0 (2 * n + 6), hq, hnq]
      dsimp [reconLeft, recoverLeftBit, diagK7Val, diagK8Val]
      have hEven : (2 * n + 6) % 2 = 0 := by omega
      cases b (n + 2) <;> cases b (n + 3) <;> simp [hEven]
  | d + 3, _, r, hSum => by
      have hq := reconLeft_diag_k7 b n hPrefix hbn hbn1 (d + 2) (by omega) r (by omega)
      have hnq := reconLeft_diag_k8 b n hPrefix hbn hbn1 (d + 2) (by omega) (r + 1) (by omega)
      have hright := reconLeft_diag_k6 b n hPrefix hbn hbn1 (d + 1) (by omega) r (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hnq, hright]
      change recoverLeftBit
        (diagK7Val (b (n + 2)) ((d + 2) % 32))
        (xor (b (n + 2)) (diagK6BaseVal ((d + 1) % 16)))
        (diagK8Val (b (n + 2)) (b (n + 3)) ((d + 2) % 32)) =
        diagK8Val (b (n + 2)) (b (n + 3)) ((d + 3) % 32)
      let m : Fin 32 := ⟨d % 32, Nat.mod_lt d (by decide)⟩
      have hm1 : (d + 1) % 16 = (m.1 + 1) % 16 := by dsimp [m]; omega
      have hm2 : (d + 2) % 32 = (m.1 + 2) % 32 := by dsimp [m]; omega
      have hm3 : (d + 3) % 32 = (m.1 + 3) % 32 := by dsimp [m]; omega
      rw [hm1, hm2, hm3]
      exact diagK8_step_fin (b (n + 2)) (b (n + 3)) m

/-- Period-64 pattern along the $k = 9$ wavefront diagonal `d + r = 2 * n + 9` when
    `b (n + 2) = false` and `b (n + 3) = true`. -/
def diagK9FalseTrueVal (m : Nat) : Bool :=
  decide
    (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 5 ∨ m = 6 ∨ m = 9 ∨ m = 10 ∨ m = 12 ∨
     m = 14 ∨ m = 16 ∨ m = 18 ∨ m = 19 ∨ m = 21 ∨ m = 24 ∨ m = 25 ∨ m = 27 ∨
     m = 29 ∨ m = 35 ∨ m = 36 ∨ m = 39 ∨ m = 40 ∨ m = 43 ∨ m = 45 ∨ m = 47 ∨
     m = 49 ∨ m = 52 ∨ m = 54 ∨ m = 55 ∨ m = 58 ∨ m = 60 ∨ m = 62 ∨ m = 63)

theorem diagK9_step_fin :
    ∀ m : Fin 64,
      recoverLeftBit
        (diagK8Val false true ((m.1 + 2) % 32))
        (diagK7Val false ((m.1 + 1) % 32))
        (diagK9FalseTrueVal ((m.1 + 2) % 64)) =
      diagK9FalseTrueVal ((m.1 + 3) % 64) := by
  decide

/-- **PROVED (Zero `sorry`)**:
    Along the $k = 9$ wavefront diagonal `d + r = 2 * n + 9` with `b (n + 2) = false` and `b (n + 3) = true`,
    `reconLeft b d r = diagK9FalseTrueVal (d % 64)`. -/
theorem reconLeft_diag_k9_false_true (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true)
    (hbn1 : b (n + 1) = false)
    (hbn2 : b (n + 2) = false)
    (hbn3 : b (n + 3) = true) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * n + 9 →
      reconLeft b d r = diagK9FalseTrueVal (d % 64)
  | 1, _, r, hSum => by
      have hr : r = 2 * n + 8 := by omega
      subst hr
      dsimp [reconLeft, recoverLeftBit, diagK9FalseTrueVal]
      have hEven : (2 * n + 8) % 2 = 0 := by omega
      have hOdd : (2 * n + 8 + 1) % 2 = 1 := by omega
      simp [hEven, hOdd]
  | 2, _, r, hSum => by
      have hr : r = 2 * n + 7 := by omega
      subst hr
      have hq := reconLeft_diag_k8 b n hPrefix hbn hbn1 1 (by omega) (2 * n + 7) (by omega)
      have hnq := reconLeft_diag_k9_false_true b n hPrefix hbn hbn1 hbn2 hbn3 1 (by omega) (2 * n + 8) (by omega)
      rw [reconLeft_succ_succ b 0 (2 * n + 7), hq, hnq, hbn2, hbn3]
      dsimp [reconLeft, recoverLeftBit, diagK8Val, diagK9FalseTrueVal]
      have hOdd : (2 * n + 7) % 2 = 1 := by omega
      simp [hOdd]
  | d + 3, _, r, hSum => by
      have hq := reconLeft_diag_k8 b n hPrefix hbn hbn1 (d + 2) (by omega) r (by omega)
      have hnq := reconLeft_diag_k9_false_true b n hPrefix hbn hbn1 hbn2 hbn3 (d + 2) (by omega) (r + 1) (by omega)
      have hright := reconLeft_diag_k7 b n hPrefix hbn hbn1 (d + 1) (by omega) r (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hnq, hright, hbn2, hbn3]
      let m : Fin 64 := ⟨d % 64, Nat.mod_lt d (by decide)⟩
      have hm1 : (d + 1) % 32 = (m.1 + 1) % 32 := by dsimp [m]; omega
      have hm2 : (d + 2) % 32 = (m.1 + 2) % 32 := by dsimp [m]; omega
      have hm3 : (d + 2) % 64 = (m.1 + 2) % 64 := by dsimp [m]; omega
      have hm4 : (d + 3) % 64 = (m.1 + 3) % 64 := by dsimp [m]; omega
      rw [hm1, hm2, hm3, hm4]
      exact diagK9_step_fin m

/-- Period-64 pattern along the $k = 10$ wavefront diagonal `d + r = 2 * n + 10` when
    `b (n + 2) = false`, `b (n + 3) = true`, and `b (n + 4) = false`. -/
def diagK10FalseTrueFalseVal (m : Nat) : Bool :=
  decide
    (m = 1 ∨ m = 3 ∨ m = 6 ∨ m = 8 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 ∨
     m = 16 ∨ m = 19 ∨ m = 21 ∨ m = 25 ∨ m = 27 ∨ m = 29 ∨ m = 31 ∨ m = 32 ∨
     m = 33 ∨ m = 34 ∨ m = 35 ∨ m = 37 ∨ m = 40 ∨ m = 42 ∨ m = 43 ∨ m = 46 ∨
     m = 48 ∨ m = 50 ∨ m = 53 ∨ m = 55 ∨ m = 57 ∨ m = 58 ∨ m = 60 ∨ m = 63)

theorem diagK10_step_fin :
    ∀ m : Fin 64,
      recoverLeftBit
        (diagK9FalseTrueVal ((m.1 + 2) % 64))
        (diagK8Val false true ((m.1 + 1) % 32))
        (diagK10FalseTrueFalseVal ((m.1 + 2) % 64)) =
      diagK10FalseTrueFalseVal ((m.1 + 3) % 64) := by
  decide

/-- **PROVED (Zero `sorry`)**:
    Along the $k = 10$ wavefront diagonal `d + r = 2 * n + 10` with
    `b (n + 2) = false`, `b (n + 3) = true`, and `b (n + 4) = false`,
    `reconLeft b d r = diagK10FalseTrueFalseVal (d % 64)`. -/
theorem reconLeft_diag_k10_false_true_false (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true)
    (hbn1 : b (n + 1) = false)
    (hbn2 : b (n + 2) = false)
    (hbn3 : b (n + 3) = true)
    (hbn4 : b (n + 4) = false) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * n + 10 →
      reconLeft b d r = diagK10FalseTrueFalseVal (d % 64)
  | 1, _, r, hSum => by
      have hr : r = 2 * n + 9 := by omega
      subst hr
      dsimp [reconLeft, recoverLeftBit, diagK10FalseTrueFalseVal]
      have hOdd : (2 * n + 9) % 2 = 1 := by omega
      have hEven : (2 * n + 9 + 1) % 2 = 0 := by omega
      have hDiv : (2 * n + 9) / 2 = n + 4 := by omega
      simp [hOdd, hEven, hDiv, hbn4]
  | 2, _, r, hSum => by
      have hr : r = 2 * n + 8 := by omega
      subst hr
      have hq := reconLeft_diag_k9_false_true b n hPrefix hbn hbn1 hbn2 hbn3 1 (by omega) (2 * n + 8) (by omega)
      have hnq := reconLeft_diag_k10_false_true_false b n hPrefix hbn hbn1 hbn2 hbn3 hbn4 1 (by omega) (2 * n + 9) (by omega)
      rw [reconLeft_succ_succ b 0 (2 * n + 8), hq, hnq]
      dsimp [reconLeft, recoverLeftBit, diagK9FalseTrueVal, diagK10FalseTrueFalseVal]
      have hEven : (2 * n + 8) % 2 = 0 := by omega
      simp [hEven]
  | d + 3, _, r, hSum => by
      have hq := reconLeft_diag_k9_false_true b n hPrefix hbn hbn1 hbn2 hbn3 (d + 2) (by omega) r (by omega)
      have hnq := reconLeft_diag_k10_false_true_false b n hPrefix hbn hbn1 hbn2 hbn3 hbn4 (d + 2) (by omega) (r + 1) (by omega)
      have hright := reconLeft_diag_k8 b n hPrefix hbn hbn1 (d + 1) (by omega) r (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hnq, hright, hbn2, hbn3]
      let m : Fin 64 := ⟨d % 64, Nat.mod_lt d (by decide)⟩
      have hm1 : (d + 1) % 32 = (m.1 + 1) % 32 := by dsimp [m]; omega
      have hm2 : (d + 2) % 64 = (m.1 + 2) % 64 := by dsimp [m]; omega
      have hm3 : (d + 3) % 64 = (m.1 + 3) % 64 := by dsimp [m]; omega
      rw [hm1, hm2, hm3]
      exact diagK10_step_fin m

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    For $\Delta = 2$, every $n \equiv 0 \pmod 4$ (`n % 16 ∈ {0, 4, 8, 12}`) is deterministically
    excluded across the 4-vector center residue classes by wavefront diagonals $k = 6, 7, 8, 9, 10$:
    - $n \equiv 0 \pmod{16}$: refuted at $(s = 2, j = 1)$ on $k = 7$ (`(2n + 4) % 32 = 4`),
    - $n \equiv 4 \pmod{16}$: refuted at $(s = 2, j = 1)$ on $k = 7$ (`(2n + 4) % 32 = 12`),
    - $n \equiv 8 \pmod{16}$: refuted at $(s = 3, j = 0)$ on $k = 8$ (`(2n + 5) % 32 = 21`),
    - $n \equiv 28 \pmod{32}$: $k = 8$ forces `b(n+3) = true`, then refuted at $(s = 3, j = 1)$ on $k = 9$ (`(2n + 5) % 64 = 61`),
    - $n \equiv 12 \pmod{32}$: $k = 8$ + `GoldenMean` force `b(n+3) = true, b(n+4) = false`, then refuted at $(s = 4, j = 0)$ on $k = 10$ (`(2n + 6) % 64 = 30`). -/
theorem delta2_branch_a_exclusion_div4 (b : Nat → Bool) (n : Nat)
    (hMod4 : n % 4 = 0) :
    ¬ BranchACandidateSurvives b n 2 := by
  intro hSurv
  have hbn2 := delta2_div4_forces_bn2 b n hMod4 hSurv
  rcases hSurv with ⟨_hn, hPref, hbn, hbn1, hGM, hSub⟩
  have hMod16 : n % 16 = 0 ∨ n % 16 = 4 ∨ n % 16 = 8 ∨ n % 16 = 12 := by omega
  rcases hMod16 with h0 | h4 | h8 | h12
  · -- Case 1: n % 16 = 0 -> b(n+2) = true, refuted at (s=2, j=1) on k=7 where (2n+4)%32 = 4
    have hbn2_true : b (n + 2) = true := by
      have h8 : n % 8 = 0 := by omega
      rw [hbn2]; simp [h8]
    have h21 := (hSub 2).2
    unfold subDiag at h21
    have hVal := reconLeft_diag_k7 b n hPref hbn hbn1 (2 * n + 2 + 2) (by omega) (2 + 1) (by omega)
    have hd32 : (2 * n + 2 + 2) % 32 = 4 := by omega
    rw [hVal, hbn2_true, hd32] at h21
    revert h21; decide
  · -- Case 2: n % 16 = 4 -> b(n+2) = false, refuted at (s=2, j=1) on k=7 where (2n+4)%32 = 12
    have hbn2_false : b (n + 2) = false := by
      have h8 : n % 8 = 4 := by omega
      rw [hbn2]; simp [h8]
    have h21 := (hSub 2).2
    unfold subDiag at h21
    have hVal := reconLeft_diag_k7 b n hPref hbn hbn1 (2 * n + 2 + 2) (by omega) (2 + 1) (by omega)
    have hd32 : (2 * n + 2 + 2) % 32 = 12 := by omega
    rw [hVal, hbn2_false, hd32] at h21
    revert h21; decide
  · -- Case 3: n % 16 = 8 -> b(n+2) = true, b(n+3) = false, refuted at (s=3, j=0) on k=8 where (2n+5)%32 = 21
    have hbn2_true : b (n + 2) = true := by
      have h8' : n % 8 = 0 := by omega
      rw [hbn2]; simp [h8']
    have hbn3_false : b (n + 3) = false := by
      have hAdj := hGM (n + 2)
      rw [hbn2_true] at hAdj
      cases hB3 : b (n + 3)
      · rfl
      · rw [hB3] at hAdj; contradiction
    have h30 := (hSub 3).1
    unfold subDiag at h30
    have hVal := reconLeft_diag_k8 b n hPref hbn hbn1 (2 * n + 2 + 3) (by omega) (3 + 0) (by omega)
    have hd32 : (2 * n + 2 + 3) % 32 = 21 := by omega
    rw [hVal, hbn2_true, hbn3_false, hd32] at h30
    revert h30; decide
  · -- Case 4: n % 16 = 12 -> b(n+2) = false, k=8 at (s=3, j=0) forces b(n+3) = true, GoldenMean forces b(n+4) = false
    have hbn2_false : b (n + 2) = false := by
      have h8' : n % 8 = 4 := by omega
      rw [hbn2]; simp [h8']
    have hbn3_true : b (n + 3) = true := by
      have h30 := (hSub 3).1
      unfold subDiag at h30
      have hVal := reconLeft_diag_k8 b n hPref hbn hbn1 (2 * n + 2 + 3) (by omega) (3 + 0) (by omega)
      have hd32 : (2 * n + 2 + 3) % 32 = 29 := by omega
      rw [hVal, hbn2_false, hd32] at h30
      cases hB3 : b (n + 3)
      · rw [hB3] at h30
        revert h30; decide
      · rfl
    have hbn4_false : b (n + 4) = false := by
      have hAdj := hGM (n + 3)
      rw [hbn3_true] at hAdj
      cases hB4 : b (n + 4)
      · rfl
      · rw [hB4] at hAdj; contradiction
    have hMod32 : n % 32 = 12 ∨ n % 32 = 28 := by omega
    rcases hMod32 with h12_32 | h28_32
    · -- Subcase 4a: n % 32 = 12 -> refuted at (s=4, j=0) on k=10 where (2n+6)%64 = 30
      have h40 := (hSub 4).1
      unfold subDiag at h40
      have hVal := reconLeft_diag_k10_false_true_false b n hPref hbn hbn1 hbn2_false hbn3_true hbn4_false
        (2 * n + 2 + 4) (by omega) (4 + 0) (by omega)
      have hd64 : (2 * n + 2 + 4) % 64 = 30 := by omega
      rw [hVal, hd64] at h40
      revert h40; decide
    · -- Subcase 4b: n % 32 = 28 -> refuted at (s=3, j=1) on k=9 where (2n+5)%64 = 61
      have h31 := (hSub 3).2
      unfold subDiag at h31
      have hVal := reconLeft_diag_k9_false_true b n hPref hbn hbn1 hbn2_false hbn3_true
        (2 * n + 2 + 3) (by omega) (3 + 1) (by omega)
      have hd64 : (2 * n + 2 + 3) % 64 = 61 := by omega
      rw [hVal, hd64] at h31
      revert h31; decide

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    $\Delta = 2$ is unconditionally excluded for all $n$. -/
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

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- General Period-64 Wavefront Diagonals k = 9, 10, 11 & Zero-Sorry Δ = 6 Proof
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- General period-64 pattern along the $k = 9$ wavefront diagonal `d + r = 2 * n + 9`
    parameterized by `(b (n + 2), b (n + 3))` under Golden-Mean (`(b2 && b3) = false`). -/
def diagK9Val (b2 b3 : Bool) (m : Nat) : Bool :=
  let mask : Nat :=
    match b2, b3 with
    | false, false => 0xa2b575555d4a8aaa
    | false, true  => 0xd4d2a9982b2d5667
    | true,  false => 0xaaa2b575555d4a8a
    | true,  true  => 0
  Nat.testBit mask m

theorem diagK9_general_step_fin :
    ∀ (b2 b3 : Bool), (b2 && b3) = false → ∀ (m : Fin 64),
      recoverLeftBit
        (diagK8Val b2 b3 ((m.1 + 2) % 32))
        (diagK7Val b2 ((m.1 + 1) % 32))
        (diagK9Val b2 b3 ((m.1 + 2) % 64)) =
      diagK9Val b2 b3 ((m.1 + 3) % 64) := by
  decide

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    Along the $k = 9$ wavefront diagonal `d + r = 2 * n + 9` under Golden-Mean `(b (n + 2) && b (n + 3)) = false`,
    `reconLeft b d r = diagK9Val (b (n + 2)) (b (n + 3)) (d % 64)` for all $d \ge 1$. -/
theorem reconLeft_diag_k9 (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true)
    (hbn1 : b (n + 1) = false)
    (hGM2 : (b (n + 2) && b (n + 3)) = false) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * n + 9 →
      reconLeft b d r = diagK9Val (b (n + 2)) (b (n + 3)) (d % 64)
  | 1, _, r, hSum => by
      have hr : r = 2 * n + 8 := by omega
      subst hr
      dsimp [reconLeft, recoverLeftBit]
      have hEven : (2 * n + 8) % 2 = 0 := by omega
      have hOdd : (2 * n + 8 + 1) % 2 = 1 := by omega
      simp [hEven, hOdd]
      revert hGM2
      generalize b (n + 2) = b2
      generalize b (n + 3) = b3
      decide +revert
  | 2, _, r, hSum => by
      have hr : r = 2 * n + 7 := by omega
      subst hr
      have hq := reconLeft_diag_k8 b n hPrefix hbn hbn1 1 (by omega) (2 * n + 7) (by omega)
      have hnq := reconLeft_diag_k9 b n hPrefix hbn hbn1 hGM2 1 (by omega) (2 * n + 8) (by omega)
      rw [reconLeft_succ_succ b 0 (2 * n + 7), hq, hnq]
      dsimp [reconLeft, recoverLeftBit]
      have hOdd : (2 * n + 7) % 2 = 1 := by omega
      simp [hOdd]
      revert hGM2
      generalize b (n + 2) = b2
      generalize b (n + 3) = b3
      decide +revert
  | d + 3, _, r, hSum => by
      have hq := reconLeft_diag_k8 b n hPrefix hbn hbn1 (d + 2) (by omega) r (by omega)
      have hnq := reconLeft_diag_k9 b n hPrefix hbn hbn1 hGM2 (d + 2) (by omega) (r + 1) (by omega)
      have hright := reconLeft_diag_k7 b n hPrefix hbn hbn1 (d + 1) (by omega) r (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hnq, hright]
      let m : Fin 64 := ⟨d % 64, Nat.mod_lt d (by decide)⟩
      have hm1 : (d + 1) % 32 = (m.1 + 1) % 32 := by dsimp [m]; omega
      have hm2 : (d + 2) % 32 = (m.1 + 2) % 32 := by dsimp [m]; omega
      have hm3 : (d + 2) % 64 = (m.1 + 2) % 64 := by dsimp [m]; omega
      have hm4 : (d + 3) % 64 = (m.1 + 3) % 64 := by dsimp [m]; omega
      rw [hm1, hm2, hm3, hm4]
      exact diagK9_general_step_fin (b (n + 2)) (b (n + 3)) hGM2 m

/-- General period-64 pattern along the $k = 10$ wavefront diagonal `d + r = 2 * n + 10`
    parameterized by `(b (n + 2), b (n + 3), b (n + 4))` under Golden-Mean. -/
def diagK10Val (b2 b3 b4 : Bool) (m : Nat) : Bool :=
  let mask : Nat :=
    match b2, b3, b4 with
    | false, false, false => 0xc355599aaa8ceaaa
    | false, false, true  => 0x3caaa66555731555
    | false, true,  false => 0x96a54d2faa29ab4a
    | true,  false, false => 0xaac355599aaa8cea
    | true,  false, true  => 0x553caaa665557315
    | _,     _,     _     => 0
  Nat.testBit mask m

theorem diagK10_general_step_fin :
    ∀ (b2 b3 b4 : Bool),
      (b2 && b3) = false →
      (b3 && b4) = false →
      ∀ (m : Fin 64),
        recoverLeftBit
          (diagK9Val b2 b3 ((m.1 + 2) % 64))
          (diagK8Val b2 b3 ((m.1 + 1) % 32))
          (diagK10Val b2 b3 b4 ((m.1 + 2) % 64)) =
        diagK10Val b2 b3 b4 ((m.1 + 3) % 64) := by
  decide

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    Along the $k = 10$ wavefront diagonal `d + r = 2 * n + 10` under Golden-Mean,
    `reconLeft b d r = diagK10Val (b (n + 2)) (b (n + 3)) (b (n + 4)) (d % 64)` for all $d \ge 1$. -/
theorem reconLeft_diag_k10 (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true)
    (hbn1 : b (n + 1) = false)
    (hGM2 : (b (n + 2) && b (n + 3)) = false)
    (hGM3 : (b (n + 3) && b (n + 4)) = false) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * n + 10 →
      reconLeft b d r = diagK10Val (b (n + 2)) (b (n + 3)) (b (n + 4)) (d % 64)
  | 1, _, r, hSum => by
      have hr : r = 2 * n + 9 := by omega
      subst hr
      dsimp [reconLeft, recoverLeftBit]
      have hOdd : (2 * n + 9) % 2 = 1 := by omega
      have hEven : (2 * n + 9 + 1) % 2 = 0 := by omega
      have hDiv : (2 * n + 9) / 2 = n + 4 := by omega
      simp [hOdd, hEven, hDiv]
      revert hGM2 hGM3
      generalize b (n + 2) = b2
      generalize b (n + 3) = b3
      generalize b (n + 4) = b4
      decide +revert
  | 2, _, r, hSum => by
      have hr : r = 2 * n + 8 := by omega
      subst hr
      have hq := reconLeft_diag_k9 b n hPrefix hbn hbn1 hGM2 1 (by omega) (2 * n + 8) (by omega)
      have hnq := reconLeft_diag_k10 b n hPrefix hbn hbn1 hGM2 hGM3 1 (by omega) (2 * n + 9) (by omega)
      rw [reconLeft_succ_succ b 0 (2 * n + 8), hq, hnq]
      dsimp [reconLeft, recoverLeftBit]
      have hEven : (2 * n + 8) % 2 = 0 := by omega
      simp [hEven]
      revert hGM2 hGM3
      generalize b (n + 2) = b2
      generalize b (n + 3) = b3
      generalize b (n + 4) = b4
      decide +revert
  | d + 3, _, r, hSum => by
      have hq := reconLeft_diag_k9 b n hPrefix hbn hbn1 hGM2 (d + 2) (by omega) r (by omega)
      have hnq := reconLeft_diag_k10 b n hPrefix hbn hbn1 hGM2 hGM3 (d + 2) (by omega) (r + 1) (by omega)
      have hright := reconLeft_diag_k8 b n hPrefix hbn hbn1 (d + 1) (by omega) r (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hnq, hright]
      let m : Fin 64 := ⟨d % 64, Nat.mod_lt d (by decide)⟩
      have hm1 : (d + 1) % 32 = (m.1 + 1) % 32 := by dsimp [m]; omega
      have hm2 : (d + 2) % 64 = (m.1 + 2) % 64 := by dsimp [m]; omega
      have hm3 : (d + 3) % 64 = (m.1 + 3) % 64 := by dsimp [m]; omega
      rw [hm1, hm2, hm3]
      exact diagK10_general_step_fin (b (n + 2)) (b (n + 3)) (b (n + 4)) hGM2 hGM3 m

/-- General period-64 pattern along the $k = 11$ wavefront diagonal `d + r = 2 * n + 11`
    parameterized by `(b (n + 2), b (n + 3), b (n + 4))` under Golden-Mean. -/
def diagK11Val (b2 b3 b4 : Bool) (m : Nat) : Bool :=
  let mask : Nat :=
    match b2, b3, b4 with
    | false, false, false => 0x85aaad2cd316aaaa
    | false, false, true  => 0x56b34b4aaaa5e666
    | false, true,  false => 0xd53995d55452ca8a
    | true,  false, false => 0xaa85aaad2cd316aa
    | true,  false, true  => 0x6656b34b4aaaa5e6
    | _,     _,     _     => 0
  Nat.testBit mask m

theorem diagK11_general_step_fin :
    ∀ (b2 b3 b4 : Bool),
      (b2 && b3) = false →
      (b3 && b4) = false →
      ∀ (m : Fin 64),
        recoverLeftBit
          (diagK10Val b2 b3 b4 ((m.1 + 2) % 64))
          (diagK9Val b2 b3 ((m.1 + 1) % 64))
          (diagK11Val b2 b3 b4 ((m.1 + 2) % 64)) =
        diagK11Val b2 b3 b4 ((m.1 + 3) % 64) := by
  decide

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    Along the $k = 11$ wavefront diagonal `d + r = 2 * n + 11` under Golden-Mean,
    `reconLeft b d r = diagK11Val (b (n + 2)) (b (n + 3)) (b (n + 4)) (d % 64)` for all $d \ge 1$. -/
theorem reconLeft_diag_k11 (b : Nat → Bool) (n : Nat)
    (hPrefix : ∀ i : Nat, i < n → b i = false)
    (hbn : b n = true)
    (hbn1 : b (n + 1) = false)
    (hGM2 : (b (n + 2) && b (n + 3)) = false)
    (hGM3 : (b (n + 3) && b (n + 4)) = false) :
    ∀ (d : Nat), 1 ≤ d → ∀ (r : Nat), d + r = 2 * n + 11 →
      reconLeft b d r = diagK11Val (b (n + 2)) (b (n + 3)) (b (n + 4)) (d % 64)
  | 1, _, r, hSum => by
      have hr : r = 2 * n + 10 := by omega
      subst hr
      dsimp [reconLeft, recoverLeftBit]
      have hEven : (2 * n + 10) % 2 = 0 := by omega
      have hOdd : (2 * n + 10 + 1) % 2 = 1 := by omega
      simp [hEven, hOdd]
      revert hGM2 hGM3
      generalize b (n + 2) = b2
      generalize b (n + 3) = b3
      generalize b (n + 4) = b4
      decide +revert
  | 2, _, r, hSum => by
      have hr : r = 2 * n + 9 := by omega
      subst hr
      have hq := reconLeft_diag_k10 b n hPrefix hbn hbn1 hGM2 hGM3 1 (by omega) (2 * n + 9) (by omega)
      have hnq := reconLeft_diag_k11 b n hPrefix hbn hbn1 hGM2 hGM3 1 (by omega) (2 * n + 10) (by omega)
      rw [reconLeft_succ_succ b 0 (2 * n + 9), hq, hnq]
      dsimp [reconLeft, recoverLeftBit]
      have hOdd : (2 * n + 9) % 2 = 1 := by omega
      simp [hOdd]
      revert hGM2 hGM3
      generalize b (n + 2) = b2
      generalize b (n + 3) = b3
      generalize b (n + 4) = b4
      decide +revert
  | d + 3, _, r, hSum => by
      have hq := reconLeft_diag_k10 b n hPrefix hbn hbn1 hGM2 hGM3 (d + 2) (by omega) r (by omega)
      have hnq := reconLeft_diag_k11 b n hPrefix hbn hbn1 hGM2 hGM3 (d + 2) (by omega) (r + 1) (by omega)
      have hright := reconLeft_diag_k9 b n hPrefix hbn hbn1 hGM2 (d + 1) (by omega) r (by omega)
      rw [reconLeft_succ_succ b (d + 1) r, hq, hnq, hright]
      let m : Fin 64 := ⟨d % 64, Nat.mod_lt d (by decide)⟩
      have hm1 : (d + 1) % 64 = (m.1 + 1) % 64 := by dsimp [m]; omega
      have hm2 : (d + 2) % 64 = (m.1 + 2) % 64 := by dsimp [m]; omega
      have hm3 : (d + 3) % 64 = (m.1 + 3) % 64 := by dsimp [m]; omega
      rw [hm1, hm2, hm3]
      exact diagK11_general_step_fin (b (n + 2)) (b (n + 3)) (b (n + 4)) hGM2 hGM3 m

/-- Finite period-32 models of `subDiag b (2 * n + 6) j s` for $s \in \{0, 1, 2\}, j \in \{0, 1\}$. -/
def delta6SubDiagModel00 (b2 : Bool) (m : Nat) : Bool :=
  xor b2 (diagK6BaseVal ((2 * m + 6) % 16))

def delta6SubDiagModel01 (b2 : Bool) (m : Nat) : Bool :=
  diagK7Val b2 ((2 * m + 6) % 32)

def delta6SubDiagModel10 (b2 b3 : Bool) (m : Nat) : Bool :=
  diagK8Val b2 b3 ((2 * m + 7) % 32)

def delta6SubDiagModel11 (b2 b3 : Bool) (m : Nat) : Bool :=
  diagK9Val b2 b3 ((2 * m + 7) % 64)

def delta6SubDiagModel20 (b2 b3 b4 : Bool) (m : Nat) : Bool :=
  diagK10Val b2 b3 b4 ((2 * m + 8) % 64)

def delta6SubDiagModel21 (b2 b3 b4 : Bool) (m : Nat) : Bool :=
  diagK11Val b2 b3 b4 ((2 * m + 8) % 64)

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    For every residue $m = n \bmod 32 \in \mathrm{Fin}\ 32$ and every Golden-Mean triple $(b_2, b_3, b_4)$,
    at least one sub-diagonal check $(s, j)$ with $s \le 2, j \in \{0, 1\}$ evaluates to `false`. -/
theorem delta6_model_refutes_all :
    ∀ (m : Fin 32) (b2 b3 b4 : Bool),
      (b2 && b3) = false →
      (b3 && b4) = false →
      delta6SubDiagModel00 b2 m.1 = false ∨
      delta6SubDiagModel01 b2 m.1 = false ∨
      delta6SubDiagModel10 b2 b3 m.1 = false ∨
      delta6SubDiagModel11 b2 b3 m.1 = false ∨
      delta6SubDiagModel20 b2 b3 b4 m.1 = false ∨
      delta6SubDiagModel21 b2 b3 b4 m.1 = false := by
  decide

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    Complete slice certificate validity for $\Delta = 6$ (`rootModulus = 32, stageHorizon = 2`)
    via wavefront diagonals $k = 6, 7, 8, 9, 10, 11$. -/
theorem delta6_certificate_valid : SliceCertificateValid 6 delta6CertificateSpec := by
  refine ⟨by decide, ?_⟩
  intro b n _hn hPref hbn hbn1 hGM
  have hGM2 : (b (n + 2) && b (n + 3)) = false := hGM (n + 2)
  have hGM3 : (b (n + 3) && b (n + 4)) = false := hGM (n + 3)
  let m : Fin 32 := ⟨n % 32, Nat.mod_lt n (by decide)⟩
  have h00 : subDiag b (2 * n + 6) 0 0 = delta6SubDiagModel00 (b (n + 2)) m.1 := by
    unfold subDiag delta6SubDiagModel00
    have hVal := reconLeft_diag_k6 b n hPref hbn hbn1 (2 * n + 6 + 0) (by omega) (0 + 0) (by omega)
    rw [hVal]
    unfold diagK6Base diagK6BaseVal
    have hm : (2 * n + 6 + 0) % 16 = (2 * m.1 + 6) % 16 := by dsimp [m]; omega
    rw [hm]
  have h01 : subDiag b (2 * n + 6) 1 0 = delta6SubDiagModel01 (b (n + 2)) m.1 := by
    unfold subDiag delta6SubDiagModel01
    have hVal := reconLeft_diag_k7 b n hPref hbn hbn1 (2 * n + 6 + 0) (by omega) (0 + 1) (by omega)
    have hm : (2 * n + 6 + 0) % 32 = (2 * m.1 + 6) % 32 := by dsimp [m]; omega
    rw [hVal, hm]
  have h10 : subDiag b (2 * n + 6) 0 1 = delta6SubDiagModel10 (b (n + 2)) (b (n + 3)) m.1 := by
    unfold subDiag delta6SubDiagModel10
    have hVal := reconLeft_diag_k8 b n hPref hbn hbn1 (2 * n + 6 + 1) (by omega) (1 + 0) (by omega)
    have hm : (2 * n + 6 + 1) % 32 = (2 * m.1 + 7) % 32 := by dsimp [m]; omega
    rw [hVal, hm]
  have h11 : subDiag b (2 * n + 6) 1 1 = delta6SubDiagModel11 (b (n + 2)) (b (n + 3)) m.1 := by
    unfold subDiag delta6SubDiagModel11
    have hVal := reconLeft_diag_k9 b n hPref hbn hbn1 hGM2 (2 * n + 6 + 1) (by omega) (1 + 1) (by omega)
    have hm : (2 * n + 6 + 1) % 64 = (2 * m.1 + 7) % 64 := by dsimp [m]; omega
    rw [hVal, hm]
  have h20 : subDiag b (2 * n + 6) 0 2 = delta6SubDiagModel20 (b (n + 2)) (b (n + 3)) (b (n + 4)) m.1 := by
    unfold subDiag delta6SubDiagModel20
    have hVal := reconLeft_diag_k10 b n hPref hbn hbn1 hGM2 hGM3 (2 * n + 6 + 2) (by omega) (2 + 0) (by omega)
    have hm : (2 * n + 6 + 2) % 64 = (2 * m.1 + 8) % 64 := by dsimp [m]; omega
    rw [hVal, hm]
  have h21 : subDiag b (2 * n + 6) 1 2 = delta6SubDiagModel21 (b (n + 2)) (b (n + 3)) (b (n + 4)) m.1 := by
    unfold subDiag delta6SubDiagModel21
    have hVal := reconLeft_diag_k11 b n hPref hbn hbn1 hGM2 hGM3 (2 * n + 6 + 2) (by omega) (2 + 1) (by omega)
    have hm : (2 * n + 6 + 2) % 64 = (2 * m.1 + 8) % 64 := by dsimp [m]; omega
    rw [hVal, hm]
  have hRef := delta6_model_refutes_all m (b (n + 2)) (b (n + 3)) (b (n + 4)) hGM2 hGM3
  rcases hRef with c00 | c01 | c10 | c11 | c20 | c21
  · exact ⟨0, by decide, Or.inl (by rw [h00, c00])⟩
  · exact ⟨0, by decide, Or.inr (by rw [h01, c01])⟩
  · exact ⟨1, by decide, Or.inl (by rw [h10, c10])⟩
  · exact ⟨1, by decide, Or.inr (by rw [h11, c11])⟩
  · exact ⟨2, by decide, Or.inl (by rw [h20, c20])⟩
  · exact ⟨2, by decide, Or.inr (by rw [h21, c21])⟩

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    Equivalence between `CorePredicates.reconLeft` and `WolframRule30CertificateSoundness.reconLeft`. -/
theorem reconLeft_eq_wolfram_reconLeft (b : Nat → Bool) :
    ∀ (d r : Nat),
      reconLeft b d r = WolframRule30CertificateSoundness.reconLeft b d r
  | 0, _r => rfl
  | 1, r => by
      dsimp [reconLeft, recoverLeftBit, WolframRule30CertificateSoundness.reconLeft]
      by_cases hEven : r % 2 = 0
      · have hOdd : (r + 1) % 2 = 1 := by omega
        simp [hEven, hOdd]
      · have hOdd : r % 2 = 1 := by omega
        have hNextEven : (r + 1) % 2 = 0 := by omega
        simp [hOdd, hNextEven]
  | d + 2, r => by
      have ih1 := reconLeft_eq_wolfram_reconLeft b (d + 1) r
      have ih2 := reconLeft_eq_wolfram_reconLeft b (d + 1) (r + 1)
      have ih3 := reconLeft_eq_wolfram_reconLeft b d r
      rw [reconLeft_succ_succ b d r, ih1, ih2, ih3]
      rfl

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    Equivalence between `CorePredicates.subDiag` and `WolframRule30CertificateSoundness.subDiag`. -/
theorem subDiag_eq_wolfram_subDiag (b : Nat → Bool) (M j s : Nat) :
    subDiag b M j s = WolframRule30CertificateSoundness.subDiag b M j s := by
  unfold subDiag WolframRule30CertificateSoundness.subDiag
  exact reconLeft_eq_wolfram_reconLeft b (M + s) (s + j)

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    $\Delta = 5$ is unconditionally excluded for all $n$ via the verified 116-row `PTree` certificate forest. -/
theorem delta5_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 5 := by
  rintro ⟨hn, hLeadZero, hFirstOne, hSecondZero, hGM, hSurv⟩
  apply WolframRule30CertificateSoundness.delta5_branch_a_complete_exclusion b n
  refine ⟨hn, hLeadZero, hFirstOne, hSecondZero, hGM, ?_⟩
  intro s
  have h := hSurv s
  rw [subDiag_eq_wolfram_subDiag b (2 * n + 5) 0 s,
      subDiag_eq_wolfram_subDiag b (2 * n + 5) 1 s] at h
  exact h

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    $\Delta = 6$ is unconditionally excluded for all $n$. -/
theorem delta6_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 6 :=
  slice_certificate_refutes_branch_a delta6CertificateSpec delta6_certificate_valid b n

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    $\Delta = 7$ is unconditionally excluded for all $n$ via the verified 185-row `PTree` certificate forest. -/
theorem delta7_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 7 := by
  rintro ⟨hn, hLeadZero, hFirstOne, hSecondZero, hGM, hSurv⟩
  apply WolframRule30CertificateSoundness.delta7_branch_a_complete_exclusion b n
  refine ⟨hn, hLeadZero, hFirstOne, hSecondZero, hGM, ?_⟩
  intro s
  have h := hSurv s
  rw [subDiag_eq_wolfram_subDiag b (2 * n + 7) 0 s,
      subDiag_eq_wolfram_subDiag b (2 * n + 7) 1 s] at h
  exact h

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    $\Delta = 8$ is unconditionally excluded for all $n$ via the verified 222-row `PTree` certificate forest. -/
theorem delta8_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 8 := by
  rintro ⟨hn, hLeadZero, hFirstOne, hSecondZero, hGM, hSurv⟩
  apply WolframRule30CertificateSoundness.delta8_branch_a_complete_exclusion b n
  refine ⟨hn, hLeadZero, hFirstOne, hSecondZero, hGM, ?_⟩
  intro s
  have h := hSurv s
  rw [subDiag_eq_wolfram_subDiag b (2 * n + 8) 0 s,
      subDiag_eq_wolfram_subDiag b (2 * n + 8) 1 s] at h
  exact h

theorem reconLeft_eq_wolfram_reconLeft_d9 (b : Nat → Bool) :
    ∀ (d r : Nat),
      reconLeft b d r = WolframRule30CertificateSoundnessD9.reconLeft b d r
  | 0, _r => rfl
  | 1, r => by
      dsimp [reconLeft, recoverLeftBit, WolframRule30CertificateSoundnessD9.reconLeft]
      by_cases hEven : r % 2 = 0
      · have hOdd : (r + 1) % 2 = 1 := by omega
        simp [hEven, hOdd]
      · have hOdd : r % 2 = 1 := by omega
        have hNextEven : (r + 1) % 2 = 0 := by omega
        simp [hOdd, hNextEven]
  | d + 2, r => by
      have ih1 := reconLeft_eq_wolfram_reconLeft_d9 b (d + 1) r
      have ih2 := reconLeft_eq_wolfram_reconLeft_d9 b (d + 1) (r + 1)
      have ih3 := reconLeft_eq_wolfram_reconLeft_d9 b d r
      rw [reconLeft_succ_succ b d r, ih1, ih2, ih3]
      rfl

theorem subDiag_eq_wolfram_subDiag_d9 (b : Nat → Bool) (M j s : Nat) :
    subDiag b M j s = WolframRule30CertificateSoundnessD9.subDiag b M j s := by
  unfold subDiag WolframRule30CertificateSoundnessD9.subDiag
  exact reconLeft_eq_wolfram_reconLeft_d9 b (M + s) (s + j)

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    $\Delta = 9$ is unconditionally excluded for all $n$ via the verified 485-row `PTree` certificate forest. -/
theorem delta9_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 9 := by
  rintro ⟨hn, hLeadZero, hFirstOne, hSecondZero, hGM, hSurv⟩
  apply WolframRule30CertificateSoundnessD9.delta9_branch_a_complete_exclusion b n
  refine ⟨hn, hLeadZero, hFirstOne, hSecondZero, hGM, ?_⟩
  intro s
  have h := hSurv s
  rw [subDiag_eq_wolfram_subDiag_d9 b (2 * n + 9) 0 s,
      subDiag_eq_wolfram_subDiag_d9 b (2 * n + 9) 1 s] at h
  exact h

theorem reconLeft_eq_wolfram_reconLeft_d10 (b : Nat → Bool) :
    ∀ (d r : Nat),
      reconLeft b d r = WolframRule30CertificateSoundnessD10.reconLeft b d r
  | 0, _r => rfl
  | 1, r => by
      dsimp [reconLeft, recoverLeftBit, WolframRule30CertificateSoundnessD10.reconLeft]
      by_cases hEven : r % 2 = 0
      · have hOdd : (r + 1) % 2 = 1 := by omega
        simp [hEven, hOdd]
      · have hOdd : r % 2 = 1 := by omega
        have hNextEven : (r + 1) % 2 = 0 := by omega
        simp [hOdd, hNextEven]
  | d + 2, r => by
      have ih1 := reconLeft_eq_wolfram_reconLeft_d10 b (d + 1) r
      have ih2 := reconLeft_eq_wolfram_reconLeft_d10 b (d + 1) (r + 1)
      have ih3 := reconLeft_eq_wolfram_reconLeft_d10 b d r
      rw [reconLeft_succ_succ b d r, ih1, ih2, ih3]
      rfl

theorem subDiag_eq_wolfram_subDiag_d10 (b : Nat → Bool) (M j s : Nat) :
    subDiag b M j s = WolframRule30CertificateSoundnessD10.subDiag b M j s := by
  unfold subDiag WolframRule30CertificateSoundnessD10.subDiag
  exact reconLeft_eq_wolfram_reconLeft_d10 b (M + s) (s + j)

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    $\Delta = 10$ is unconditionally excluded for all $n$ via the verified 373-row `PTree` certificate forest. -/
theorem delta10_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 10 := by
  rintro ⟨hn, hLeadZero, hFirstOne, hSecondZero, hGM, hSurv⟩
  apply WolframRule30CertificateSoundnessD10.delta10_branch_a_complete_exclusion b n
  refine ⟨hn, hLeadZero, hFirstOne, hSecondZero, hGM, ?_⟩
  intro s
  have h := hSurv s
  rw [subDiag_eq_wolfram_subDiag_d10 b (2 * n + 10) 0 s,
      subDiag_eq_wolfram_subDiag_d10 b (2 * n + 10) 1 s] at h
  exact h

theorem reconLeft_eq_wolfram_reconLeft_d11 (b : Nat → Bool) :
    ∀ (d r : Nat),
      reconLeft b d r = WolframRule30CertificateSoundnessD11.reconLeft b d r
  | 0, _r => rfl
  | 1, r => by
      dsimp [reconLeft, recoverLeftBit, WolframRule30CertificateSoundnessD11.reconLeft]
      by_cases hEven : r % 2 = 0
      · have hOdd : (r + 1) % 2 = 1 := by omega
        simp [hEven, hOdd]
      · have hOdd : r % 2 = 1 := by omega
        have hNextEven : (r + 1) % 2 = 0 := by omega
        simp [hOdd, hNextEven]
  | d + 2, r => by
      have ih1 := reconLeft_eq_wolfram_reconLeft_d11 b (d + 1) r
      have ih2 := reconLeft_eq_wolfram_reconLeft_d11 b (d + 1) (r + 1)
      have ih3 := reconLeft_eq_wolfram_reconLeft_d11 b d r
      rw [reconLeft_succ_succ b d r, ih1, ih2, ih3]
      rfl

theorem subDiag_eq_wolfram_subDiag_d11 (b : Nat → Bool) (M j s : Nat) :
    subDiag b M j s = WolframRule30CertificateSoundnessD11.subDiag b M j s := by
  unfold subDiag WolframRule30CertificateSoundnessD11.subDiag
  exact reconLeft_eq_wolfram_reconLeft_d11 b (M + s) (s + j)

/-- **PROVED (Zero `sorry`, Zero `native_decide`)**:
    $\Delta = 11$ is unconditionally excluded for all $n$ via the verified 1,367-row `PTree` certificate forest. -/
theorem delta11_branch_a_complete_exclusion (b : Nat → Bool) (n : Nat) :
    ¬ BranchACandidateSurvives b n 11 := by
  rintro ⟨hn, hLeadZero, hFirstOne, hSecondZero, hGM, hSurv⟩
  apply WolframRule30CertificateSoundnessD11.delta11_branch_a_complete_exclusion b n
  refine ⟨hn, hLeadZero, hFirstOne, hSecondZero, hGM, ?_⟩
  intro s
  have h := hSurv s
  rw [subDiag_eq_wolfram_subDiag_d11 b (2 * n + 11) 0 s,
      subDiag_eq_wolfram_subDiag_d11 b (2 * n + 11) 1 s] at h
  exact h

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

/-- **PROVED COMPLETE EXCLUSION FOR ALL $\Delta \le 11$ (Zero `sorryAx`, Zero `native_decide`)**:
    Combines `branch_a_delta_le_4_exclusion` ($\Delta \in \{0..4\}$) and
    `branch_a_window_5_to_11_exclusion` ($\Delta \in \{5..11\}$) to unconditionally exclude
    every Branch-A candidate with $\Delta \le 11$ across all $n \in \mathbb{N}$. -/
theorem branch_a_delta_le_11_exclusion
    (b : Nat → Bool) (n Delta : Nat) (hHi : Delta ≤ 11) :
    ¬ BranchACandidateSurvives b n Delta := by
  intro hSurv
  by_cases h4 : Delta ≤ 4
  · exact branch_a_delta_le_4_exclusion b n Delta h4 hSurv
  · exact branch_a_window_5_to_11_exclusion b n Delta (by omega) hHi hSurv

#print axioms delta5_branch_a_complete_exclusion
#print axioms delta6_branch_a_complete_exclusion
#print axioms delta7_branch_a_complete_exclusion
#print axioms delta8_branch_a_complete_exclusion
#print axioms delta9_branch_a_complete_exclusion
#print axioms delta10_branch_a_complete_exclusion
#print axioms delta11_branch_a_complete_exclusion
#print axioms branch_a_window_5_to_11_exclusion
#print axioms branch_a_delta_le_11_exclusion

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
