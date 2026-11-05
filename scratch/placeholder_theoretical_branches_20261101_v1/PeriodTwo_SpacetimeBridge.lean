import BranchA_TailDescent
import BranchC_BareSeparator

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

/-!
# Period-2 Spacetime-to-Carrier Bridge & Stage I–IV Normalization (`R30-BR-140`)

This module decomposes the Period-2 bridge and normalization pipeline into modular sub-steps:
1. **Branch B Reduction (`branch_b_exclusion`)**:
   - `zeroFirst_two_preserves_golden_mean` (PROVED without `sorry`!)
   - `zeroFirst_two_preserves_subdiag` (`sorry` leaf — Theorem 147 Part 2 in `BitCollapse173`)
   - `branch_b_zeroFirst_two_reduces_to_branch_a` & `branch_b_exclusion`
2. **Spacetime Alignment & Carrier Extraction**:
   - `period_two_aligned_onset` (via `Rule30PeriodTwo.normalize`)
   - `right_col_carrier_golden_mean` (Theorem 37 in `BitCollapse173`)
   - `reconLeft_eq_spacetime_cell` & `right_col_carrier_subdiag_survives` (Theorems 125 & 126)
3. **Stage I–IV Shielding & Three-Way Dichotomy**:
   - `zeroFirst_one_preserves_golden_mean` (PROVED without `sorry`!)
   - `bit0_shielding_preserves_survival` (Theorem 141)
   - `shielded_carrier_three_way_dichotomy` (Theorem 148 Part 2)
   - `period_two_center_dichotomy` & `center_not_eventually_period_two` (PROVED assembly!)
-/

/-- **PROVED (Zero `sorry`)**: Zeroing out any prefix of length `k` preserves `GoldenMean`. -/
theorem zeroFirst_preserves_golden_mean
    (k : Nat) (a : Nat → Bool) (hGM : GoldenMean a) :
    GoldenMean (zeroFirst k a) := by
  intro i
  unfold zeroFirst
  by_cases hi : i < k
  · simp [hi]
  · by_cases hi1 : i + 1 < k
    · omega
    · simp [hi, hi1, hGM i]

/-- **PROVED (Zero `sorry`)**: `(zeroFirst 1 a) 0 = false`. -/
theorem zeroFirst_one_at_zero (a : Nat → Bool) :
    (zeroFirst 1 a) 0 = false := by
  rfl

/-- **PROVED (Zero `sorry`)**:
    Any carrier not identically `false` on `[0, K)` has a unique least index `n < K` where `a n = true`. -/
theorem exists_first_one_of_not_all_false :
    ∀ (K : Nat) (a : Nat → Bool),
      (¬ ∀ i : Nat, i < K → a i = false) →
      ∃ n : Nat, n < K ∧ (∀ i : Nat, i < n → a i = false) ∧ a n = true
  | 0, _a, hNot => False.elim (hNot (fun _ hi => nomatch hi))
  | K + 1, a, hNot => by
      by_cases hAllK : ∀ i : Nat, i < K → a i = false
      · refine ⟨K, by omega, hAllK, ?_⟩
        cases hK : a K
        · exfalso
          apply hNot
          intro i hi
          by_cases hLt : i < K
          · exact hAllK i hLt
          · have hEq : i = K := by omega
            subst hEq
            exact hK
        · rfl
      · obtain ⟨n, hnK, hPref, han⟩ := exists_first_one_of_not_all_false K a hAllK
        exact ⟨n, by omega, hPref, han⟩

/-- **PROVED (Zero `sorry`)**:
    No carrier `a` satisfying `SubDiagSurvives a M` (`1 ≤ M`) can be all-zero on `[0, M / 2 + 1)`,
    because the zero-prefix cone forces `subDiag a M 0 0 = decide (M % 2 = 1)` and
    `subDiag a M 0 1 = decide ((M + 1) % 2 = 1)`, which cannot both be `true`. -/
theorem not_all_false_of_subDiagSurvives (a : Nat → Bool) (M : Nat) (hM : 1 ≤ M)
    (hSurv : SubDiagSurvives a M) :
    ¬ (∀ i : Nat, i < M / 2 + 1 → a i = false) := by
  intro hAll
  have h0 := (hSurv 0).1
  have h1 := (hSurv 1).1
  unfold subDiag at h0 h1
  have hVal0 := reconLeft_zero_prefix_val a (M / 2 + 1) hAll (M + 0) (0 + 0) (by omega) (by omega)
  have hVal1 := reconLeft_zero_prefix_val a (M / 2 + 1) hAll (M + 1) (1 + 0) (by omega) (by omega)
  rw [hVal0] at h0
  rw [hVal1] at h1
  simp at h0 h1
  omega

/-- **PROVED (Zero `sorry`)**:
    Every `GoldenMean` carrier satisfying `SubDiagSurvives a M` (`1 ≤ M`) has a least `1`-index
    `n ≤ M / 2` with `M = 2 * n + Delta`, `∀ i < n, a i = false`, `a n = true`, and `a (n + 1) = false`. -/
theorem exists_first_one_of_subDiagSurvives (a : Nat → Bool) (M : Nat) (hM : 1 ≤ M)
    (hGM : GoldenMean a) (hSurv : SubDiagSurvives a M) :
    ∃ (n Delta : Nat),
      M = 2 * n + Delta ∧
      (∀ i : Nat, i < n → a i = false) ∧
      a n = true ∧
      a (n + 1) = false := by
  obtain ⟨n, hnBound, hPref, han⟩ :=
    exists_first_one_of_not_all_false (M / 2 + 1) a (not_all_false_of_subDiagSurvives a M hM hSurv)
  have hNext : a (n + 1) = false := by
    have hgm := hGM n
    rw [han] at hgm
    simpa using hgm
  exact ⟨n, M - 2 * n, by omega, hPref, han, hNext⟩

/-- **PROVED (Zero `sorry`)**:
    For any `BranchBCandidateSurvives b M`, `zeroFirst 2 b` is `false` on `[0, 4)`. -/
theorem branch_b_zeroFirst_two_prefix_four_zero (b : Nat → Bool) (M : Nat)
    (hSurvB : BranchBCandidateSurvives b M) :
    ∀ i : Nat, i < 4 → zeroFirst 2 b i = false := by
  rcases hSurvB with ⟨_hM, _hb0, _hb1, hb2, hb3, _hGM, _hSub⟩
  intro i hi
  unfold zeroFirst
  by_cases hlt2 : i < 2
  · rw [if_pos hlt2]
  · rw [if_neg hlt2]
    have hCases : i = 2 ∨ i = 3 := by omega
    rcases hCases with rfl | rfl
    · exact hb2
    · exact hb3

/-- **PROVED (Zero `sorry`)**:
    Zeroing the first `k` bits of `a` leaves `reconLeft` unchanged for all rows `r ≥ 2 * k`. -/
theorem reconLeft_zeroFirst_row_ge (k : Nat) (a : Nat → Bool) :
    ∀ (d r : Nat), 2 * k ≤ r → reconLeft (zeroFirst k a) d r = reconLeft a d r
  | 0, _r, _hr => rfl
  | 1, r, hr => by
      dsimp [reconLeft, zeroFirst]
      by_cases hEven : r % 2 = 0
      · simp [hEven]
      · have hNotLt : ¬ (r / 2 < k) := by omega
        simp [hEven, hNotLt]
  | d + 2, r, hr => by
      rw [reconLeft_succ_succ, reconLeft_succ_succ]
      rw [reconLeft_zeroFirst_row_ge k a (d + 1) r hr,
          reconLeft_zeroFirst_row_ge k a d r hr,
          reconLeft_zeroFirst_row_ge k a (d + 1) (r + 1) (by omega)]

/-- **PROVED (Zero `sorry`)**:
    Agreement of `reconLeft` at two consecutive depths `d0, d0 + 1` across all rows `r`
    propagates to all depths `d0 + m`. -/
theorem reconLeft_propagate_from_two_depths (a b : Nat → Bool) (d0 : Nat)
    (h0 : ∀ r : Nat, reconLeft a d0 r = reconLeft b d0 r)
    (h1 : ∀ r : Nat, reconLeft a (d0 + 1) r = reconLeft b (d0 + 1) r) :
    ∀ (m : Nat),
      (∀ r : Nat, reconLeft a (d0 + m) r = reconLeft b (d0 + m) r) ∧
      (∀ r : Nat, reconLeft a (d0 + m + 1) r = reconLeft b (d0 + m + 1) r)
  | 0 => ⟨h0, h1⟩
  | m + 1 => by
      obtain ⟨ih0, ih1⟩ := reconLeft_propagate_from_two_depths a b d0 h0 h1 m
      refine ⟨ih1, ?_⟩
      intro r
      have hEq : d0 + (m + 1) + 1 = (d0 + m) + 2 := by omega
      rw [hEq, reconLeft_succ_succ, reconLeft_succ_succ, ih1 r, ih0 r, ih1 (r + 1)]

/-- 5-bit carrier prefix truncation for finite cone checks at `d + r ≤ 11`. -/
def trunc5 (b0 b1 b2 b3 b4 : Bool) : Nat → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | _ => false

theorem reconLeft_eq_trunc5 (a : Nat → Bool) (d r : Nat) (hdr : d + r ≤ 11) :
    reconLeft a d r = reconLeft (trunc5 (a 0) (a 1) (a 2) (a 3) (a 4)) d r := by
  apply reconLeft_cone_locality
  intro i hi
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem reconLeft_zeroFirst1_eq_trunc5 (a : Nat → Bool) (d r : Nat) (hdr : d + r ≤ 11) :
    reconLeft (zeroFirst 1 a) d r = reconLeft (trunc5 false (a 1) (a 2) (a 3) (a 4)) d r := by
  apply reconLeft_cone_locality
  intro i hi
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem reconLeft_zeroFirst2_eq_trunc5 (a : Nat → Bool) (d r : Nat) (hdr : d + r ≤ 11) :
    reconLeft (zeroFirst 2 a) d r = reconLeft (trunc5 false false (a 2) (a 3) (a 4)) d r := by
  apply reconLeft_cone_locality
  intro i hi
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **PROVED (Zero `sorry`)**:
    In Branch B (`b 0 = false, b 1 = true, b 2 = false, b 3 = false`), `zeroFirst 2 b`
    agrees identically with `b` at depths `d ≥ 7` (via `reconLeft_zero_prefix_val` and
    wavefront diagonals $k = 5, 6, 7, 8$) and therefore preserves `SubDiagSurvives` for `M ≥ 8`. -/
theorem branch_b_zeroFirst_two_preserves_subdiag
    (b : Nat → Bool) (M : Nat)
    (hB : BranchBCandidateSurvives b M) :
    SubDiagSurvives (zeroFirst 2 b) M := by
  have hPref4 := branch_b_zeroFirst_two_prefix_four_zero b M hB
  rcases hB with ⟨hM, hb0, hb1, hb2, hb3, _hGM, hSurv⟩
  have hPref1 : ∀ i : Nat, i < 1 → b i = false := by
    intro i hi
    have h0 : i = 0 := by omega
    subst h0
    exact hb0
  let z2 := zeroFirst 2 b
  have hz70 : reconLeft z2 7 0 = true := by
    simpa using reconLeft_zero_prefix_val z2 4 hPref4 7 0 (by omega) (by omega)
  have hb70 : reconLeft b 7 0 = true := by
    simpa using reconLeft_diag_k5 b 1 hPref1 hb1 hb2 7 (by omega) 0 (by omega)
  have hz71 : reconLeft z2 7 1 = true := by
    simpa using reconLeft_zero_prefix_val z2 4 hPref4 7 1 (by omega) (by omega)
  have hb71 : reconLeft b 7 1 = true := by
    have h := reconLeft_diag_k6 b 1 hPref1 hb1 hb2 7 (by omega) 1 (by omega)
    rw [hb3] at h
    simpa [diagK6Base] using h
  have hz72 : reconLeft z2 7 2 = true := by
    simpa using reconLeft_zero_prefix_val z2 4 hPref4 7 2 (by omega) (by omega)
  have hb72 : reconLeft b 7 2 = true := by
    have h := reconLeft_diag_k7 b 1 hPref1 hb1 hb2 7 (by omega) 2 (by omega)
    rw [hb3] at h
    simpa [diagK7Val] using h
  have h73 : reconLeft z2 7 3 = reconLeft b 7 3 := by
    have hb := reconLeft_diag_k8 b 1 hPref1 hb1 hb2 7 (by omega) 3 (by omega)
    rw [hb3] at hb
    change reconLeft b 7 3 = diagK8Val false (b 4) 7 at hb
    cases hb4 : b 4
    · have hPref5 : ∀ i : Nat, i < 5 → z2 i = false := by
        intro i hi
        by_cases h4 : i < 4
        · exact hPref4 i h4
        · have hi4 : i = 4 := by omega
          subst hi4
          dsimp [z2, zeroFirst]
          exact hb4
      have hz := reconLeft_zero_prefix_val z2 5 hPref5 7 3 (by omega) (by omega)
      rw [hz, hb, hb4]
      rfl
    · have hz4 : z2 4 = true := by
        dsimp [z2, zeroFirst]
        exact hb4
      have hz := reconLeft_diag_k2 z2 4 hPref4 hz4 7 (by omega) 3 (by omega)
      rw [hz, hb, hb4]
      rfl
  have hz80 : reconLeft z2 8 0 = false := by
    simpa using reconLeft_zero_prefix_val z2 4 hPref4 8 0 (by omega) (by omega)
  have hb80 : reconLeft b 8 0 = false := by
    have h := reconLeft_diag_k6 b 1 hPref1 hb1 hb2 8 (by omega) 0 (by omega)
    rw [hb3] at h
    simpa [diagK6Base] using h
  have hz81 : reconLeft z2 8 1 = false := by
    simpa using reconLeft_zero_prefix_val z2 4 hPref4 8 1 (by omega) (by omega)
  have hb81 : reconLeft b 8 1 = false := by
    have h := reconLeft_diag_k7 b 1 hPref1 hb1 hb2 8 (by omega) 1 (by omega)
    rw [hb3] at h
    simpa [diagK7Val] using h
  have h82 : reconLeft z2 8 2 = reconLeft b 8 2 := by
    rw [reconLeft_succ_succ z2 6 2, reconLeft_succ_succ b 6 2, hz72, hb72, h73]
    unfold recoverLeftBit
    simp
  have hz63 : reconLeft z2 6 3 = false := by
    simpa using reconLeft_zero_prefix_val z2 4 hPref4 6 3 (by omega) (by omega)
  have hb63 : reconLeft b 6 3 = false := by
    have h := reconLeft_diag_k7 b 1 hPref1 hb1 hb2 6 (by omega) 3 (by omega)
    rw [hb3] at h
    simpa [diagK7Val] using h
  have h83 : reconLeft z2 8 3 = reconLeft b 8 3 := by
    rw [reconLeft_succ_succ z2 6 3, reconLeft_succ_succ b 6 3,
        h73, hz63, hb63, reconLeft_zeroFirst_row_ge 2 b 7 4 (by omega)]
  have hDepth7 : ∀ r : Nat, reconLeft z2 7 r = reconLeft b 7 r := by
    intro r
    by_cases hr : 4 ≤ r
    · exact reconLeft_zeroFirst_row_ge 2 b 7 r hr
    · have hrCases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hrCases with rfl | rfl | rfl | rfl
      · rw [hz70, hb70]
      · rw [hz71, hb71]
      · rw [hz72, hb72]
      · exact h73
  have hDepth8 : ∀ r : Nat, reconLeft z2 8 r = reconLeft b 8 r := by
    intro r
    by_cases hr : 4 ≤ r
    · exact reconLeft_zeroFirst_row_ge 2 b 8 r hr
    · have hrCases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hrCases with rfl | rfl | rfl | rfl
      · rw [hz80, hb80]
      · rw [hz81, hb81]
      · exact h82
      · exact h83
  have hProp := reconLeft_propagate_from_two_depths z2 b 7 hDepth7 hDepth8
  intro s
  have hEq : M + s = 7 + (M + s - 7) := by omega
  have h0 : subDiag z2 M 0 s = subDiag b M 0 s := by
    unfold subDiag
    rw [hEq]
    exact (hProp (M + s - 7)).1 (s + 0)
  have h1 : subDiag z2 M 1 s = subDiag b M 1 s := by
    unfold subDiag
    rw [hEq]
    exact (hProp (M + s - 7)).1 (s + 1)
  rw [h0, h1]
  exact hSurv s

/-- **PROVED (Zero `sorry` modulo `branch_b_zeroFirst_two_preserves_subdiag`)**:
    Extracts the first `1` index `n ≥ 4` and slice `Delta = M - 2 * n` of `zeroFirst 2 b`. -/
theorem branch_b_zeroFirst_two_has_first_one
    (b : Nat → Bool) (M : Nat)
    (hB : BranchBCandidateSurvives b M) :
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
  have hSurv2 : SubDiagSurvives (zeroFirst 2 b) M :=
    branch_b_zeroFirst_two_preserves_subdiag b M hB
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

/-- **PROVED COMBINATOR (Zero `sorry` in assembly)**:
    Combines `zeroFirst_preserves_golden_mean`, `branch_b_zeroFirst_two_preserves_subdiag`,
    and `branch_b_zeroFirst_two_has_first_one` to produce `BranchACandidateSurvives (zeroFirst 2 b) n Delta`. -/
theorem branch_b_zeroFirst_two_reduces_to_branch_a
    (b : Nat → Bool) (M : Nat)
    (hB : BranchBCandidateSurvives b M) :
    ∃ (n Delta : Nat), BranchACandidateSurvives (zeroFirst 2 b) n Delta := by
  have hGM2 : GoldenMean (zeroFirst 2 b) :=
    zeroFirst_preserves_golden_mean 2 b hB.2.2.2.2.2.1
  have hSurv2 : SubDiagSurvives (zeroFirst 2 b) M :=
    branch_b_zeroFirst_two_preserves_subdiag b M hB
  obtain ⟨n, Delta, hn4, hM, hZero, hOne, hNext⟩ :=
    branch_b_zeroFirst_two_has_first_one b M hB
  refine ⟨n, Delta, ?_, hZero, hOne, hNext, hGM2, ?_⟩
  · omega
  · subst hM; exact hSurv2

theorem branch_b_exclusion
    (b : Nat → Bool) (M : Nat) :
    ¬ BranchBCandidateSurvives b M := by
  intro hB
  obtain ⟨n, Delta, hA⟩ := branch_b_zeroFirst_two_reduces_to_branch_a b M hB
  exact branch_a_all_delta_exclusion (zeroFirst 2 b) n Delta hA

def rightColCarrier (M : Nat) (i : Nat) : Bool :=
  cell (M + 2 * i + 1) 1

def normalizedCarrier (M : Nat) : Nat → Bool :=
  zeroFirst 1 (rightColCarrier M)

/-- **PROVED (Zero `sorry`)**:
    Normalizes any eventually Period-2 center column to an aligned onset `M ≥ 16` where
    `cell (M + u) 0 = decide (u % 2 = 0)` for all `u : Nat`. -/
theorem period_two_aligned_onset
    (h_p2 : ∃ T0 : Nat, ∀ t : Nat, T0 ≤ t → center (t + 2) = center t) :
    ∃ M : Nat, 16 ≤ M ∧ ∀ u : Nat, cell (M + u) 0 = decide (u % 2 = 0) := by
  obtain ⟨T0, hp⟩ := h_p2
  obtain ⟨T, hT⟩ := Ruliology.CellularAutomata.Rule30PeriodTwo.normalize hp
  refine ⟨T + 16, by omega, ?_⟩
  intro u
  by_cases hEven : u % 2 = 0
  · have hEq : T + 16 + u = T + 2 * (8 + u / 2) := by omega
    rw [hEq, (hT (8 + u / 2)).1]
    simp [hEven]
  · have hEq : T + 16 + u = T + 2 * (8 + u / 2) + 1 := by omega
    rw [hEq, (hT (8 + u / 2)).2]
    simp [hEven]

/-- **PROVED (Zero `sorry`)**:
    Under an alternating center column, the odd-step column-1 carrier `rightColCarrier M`
    satisfies `GoldenMean` (`(rightColCarrier M i && rightColCarrier M (i + 1)) = false`). -/
theorem right_col_carrier_golden_mean
    (M : Nat) (hAlt : ∀ u : Nat, cell (M + u) 0 = decide (u % 2 = 0)) :
    GoldenMean (rightColCarrier M) := by
  intro i
  unfold rightColCarrier
  have hStep1 := Ruliology.CellularAutomata.Rule30PeriodTwo.step'
    (M + 2 * i + 1) 1 0 1 2 rfl rfl rfl
  have hStep2 := Ruliology.CellularAutomata.Rule30PeriodTwo.step'
    (M + 2 * i + 2) 1 0 1 2 rfl rfl rfl
  have hAlt1 : cell (M + 2 * i + 1) 0 = false := by
    have h := hAlt (2 * i + 1)
    have hEq : M + (2 * i + 1) = M + 2 * i + 1 := by omega
    have hMod : (2 * i + 1) % 2 = 1 := by omega
    rw [hEq] at h
    simpa [hMod] using h
  have hAlt2 : cell (M + 2 * i + 2) 0 = true := by
    have h := hAlt (2 * i + 2)
    have hEq : M + (2 * i + 2) = M + 2 * i + 2 := by omega
    have hMod : (2 * i + 2) % 2 = 0 := by omega
    rw [hEq] at h
    simpa [hMod] using h
  have hIdx : M + 2 * (i + 1) + 1 = M + 2 * i + 2 + 1 := by omega
  rw [hIdx, hStep2, hAlt2, hStep1, hAlt1]
  unfold rule
  clear hStep1 hStep2
  generalize cell (M + 2 * i + 1) 1 = x
  generalize cell (M + 2 * i + 1) 2 = y
  generalize cell (M + 2 * i + 2) 2 = z
  cases x <;> cases y <;> cases z <;> rfl

/-- **PROVED (Zero `sorry`)**:
    One-step leftward reconstruction identity in Rule 30 spacetime. -/
theorem recoverLeftBit_spacetime_cell (t : Nat) (p : Int) :
    recoverLeftBit (cell t p) (cell t (p + 1)) (cell (t + 1) p) = cell t (p - 1) := by
  have hStep := Ruliology.CellularAutomata.Rule30PeriodTwo.step' t p (p - 1) p (p + 1) rfl rfl rfl
  rw [hStep]
  unfold recoverLeftBit rule
  cases cell t (p - 1) <;> cases cell t p <;> cases cell t (p + 1) <;> rfl

/-- **PROVED (Zero `sorry`)**:
    Exact bijection between `reconLeft (rightColCarrier M) d r` and the spacetime cell
    `cell (M + r) (-d)` across all depths `d` and rows `r`. -/
theorem reconLeft_eq_spacetime_cell
    (M : Nat) (hAlt : ∀ u : Nat, cell (M + u) 0 = decide (u % 2 = 0)) :
    ∀ (d r : Nat),
      reconLeft (rightColCarrier M) d r = cell (M + r) (-(d : Int))
  | 0, r => by
      dsimp [reconLeft]
      exact (hAlt r).symm
  | 1, r => by
      have hStep := recoverLeftBit_spacetime_cell (M + r) 0
      have hNext : cell (M + r + 1) 0 = decide ((r + 1) % 2 = 0) := by
        have h := hAlt (r + 1)
        have hEq : M + (r + 1) = M + r + 1 := by omega
        rw [← hEq]
        exact h
      have hCur : cell (M + r) 0 = decide (r % 2 = 0) := hAlt r
      have h01 : -((1 : Nat) : Int) = (0 : Int) - 1 := rfl
      rw [h01, ← hStep, hCur, hNext]
      dsimp [reconLeft]
      unfold recoverLeftBit rightColCarrier
      by_cases hEven : r % 2 = 0
      · simp [hEven]
      · have hrEq : M + 2 * (r / 2) + 1 = M + r := by omega
        rw [hrEq]
        simp [hEven]
  | d + 2, r => by
      rw [reconLeft_succ_succ]
      have ih1 := reconLeft_eq_spacetime_cell M hAlt (d + 1) r
      have ih2 := reconLeft_eq_spacetime_cell M hAlt d r
      have ih3 := reconLeft_eq_spacetime_cell M hAlt (d + 1) (r + 1)
      have hTime : M + (r + 1) = M + r + 1 := by omega
      have hColRight : -((d : Int)) = -(((d + 1 : Nat) : Int)) + 1 := by omega
      have hColLeft : -(((d + 2 : Nat) : Int)) = -(((d + 1 : Nat) : Int)) - 1 := by omega
      rw [ih1, ih2, ih3, hTime, hColRight, hColLeft]
      exact recoverLeftBit_spacetime_cell (M + r) (-(((d + 1 : Nat) : Int)))

/-- **PROVED (Zero `sorry`)**:
    Sub-diagonal `j = 1` pinning (`reconLeft (rightColCarrier M) (M + s) (s + 1) = true`)
    via the left light-cone boundary `cell_eq_false_of_lt` and `cell_left_edge`. -/
theorem right_col_carrier_subdiag_j1_pinning
    (M : Nat) (hAlt : ∀ u : Nat, cell (M + u) 0 = decide (u % 2 = 0))
    (s : Nat) :
    reconLeft (rightColCarrier M) (M + s) (s + 1) = true := by
  rw [reconLeft_eq_spacetime_cell M hAlt (M + s) (s + 1)]
  have hTime : M + (s + 1) = (M + s) + 1 := by omega
  rw [hTime]
  have hStep := Ruliology.CellularAutomata.Rule30PeriodTwo.step'
    (M + s) (-(((M + s : Nat) : Int)))
    (-(((M + s : Nat) : Int)) - 1)
    (-(((M + s : Nat) : Int)))
    (-(((M + s : Nat) : Int)) + 1) rfl rfl rfl
  rw [hStep]
  have hLeftZero : cell (M + s) (-(((M + s : Nat) : Int)) - 1) = false :=
    cell_eq_false_of_lt (M + s) (-(((M + s : Nat) : Int)) - 1) (by omega)
  have hMidOne : cell (M + s) (-(((M + s : Nat) : Int))) = true :=
    cell_left_edge (M + s)
  rw [hLeftZero, hMidOne]
  unfold rule
  cases cell (M + s) (-(((M + s : Nat) : Int)) + 1) <;> rfl

/-- **PROVED COMBINATOR (Zero `sorry`)**:
    Uses `cell_left_edge` for `j = 0` and `right_col_carrier_subdiag_j1_pinning` for `j = 1`. -/
theorem right_col_carrier_subdiag_survives
    (M : Nat) (hAlt : ∀ u : Nat, cell (M + u) 0 = decide (u % 2 = 0)) :
    SubDiagSurvives (rightColCarrier M) M := by
  intro s
  constructor
  · unfold subDiag
    rw [reconLeft_eq_spacetime_cell M hAlt (M + s) (s + 0)]
    have hEdge := cell_left_edge (M + s)
    simpa [Nat.add_zero] using hEdge
  · unfold subDiag
    exact right_col_carrier_subdiag_j1_pinning M hAlt s

/-- **PROVED (Zero `sorry`)**:
    Universal Golden-Mean Bit-0 Shielding at depth `d ≥ 8`: zeroing `a 0` leaves `reconLeft`
    unchanged at all `d ≥ 8` and therefore preserves `SubDiagSurvives` for `M ≥ 16`. -/
theorem bit0_shielding_preserves_subdiag
    (a : Nat → Bool) (M : Nat) (hM : 16 ≤ M)
    (hGM : GoldenMean a) (hSurv : SubDiagSurvives a M) :
    SubDiagSurvives (zeroFirst 1 a) M := by
  have hgm0 := hGM 0
  have hgm1 := hGM 1
  have hgm2 := hGM 2
  have hDepth8 : ∀ r : Nat, reconLeft (zeroFirst 1 a) 8 r = reconLeft a 8 r := by
    intro r
    by_cases hr : 2 ≤ r
    · exact reconLeft_zeroFirst_row_ge 1 a 8 r hr
    · have hrCases : r = 0 ∨ r = 1 := by omega
      rcases hrCases with rfl | rfl <;>
      · rw [reconLeft_zeroFirst1_eq_trunc5 a _ _ (by omega),
            reconLeft_eq_trunc5 a _ _ (by omega)]
        revert hgm0 hgm1 hgm2
        generalize a 0 = b0, a 1 = b1, a 2 = b2, a 3 = b3, a 4 = b4
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  have hDepth9 : ∀ r : Nat, reconLeft (zeroFirst 1 a) 9 r = reconLeft a 9 r := by
    intro r
    by_cases hr : 2 ≤ r
    · exact reconLeft_zeroFirst_row_ge 1 a 9 r hr
    · have hrCases : r = 0 ∨ r = 1 := by omega
      rcases hrCases with rfl | rfl <;>
      · rw [reconLeft_zeroFirst1_eq_trunc5 a _ _ (by omega),
            reconLeft_eq_trunc5 a _ _ (by omega)]
        revert hgm0 hgm1 hgm2
        generalize a 0 = b0, a 1 = b1, a 2 = b2, a 3 = b3, a 4 = b4
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  have hProp := reconLeft_propagate_from_two_depths (zeroFirst 1 a) a 8 hDepth8 hDepth9
  intro s
  have hEq : M + s = 8 + (M + s - 8) := by omega
  have h0 : subDiag (zeroFirst 1 a) M 0 s = subDiag a M 0 s := by
    unfold subDiag
    rw [hEq]
    exact (hProp (M + s - 8)).1 (s + 0)
  have h1 : subDiag (zeroFirst 1 a) M 1 s = subDiag a M 1 s := by
    unfold subDiag
    rw [hEq]
    exact (hProp (M + s - 8)).1 (s + 1)
  rw [h0, h1]
  exact hSurv s

/-- **PROVED COMBINATOR (Zero `sorry`)**:
    Combines `zeroFirst_one_at_zero`, `zeroFirst_preserves_golden_mean`,
    and `bit0_shielding_preserves_subdiag`. -/
theorem bit0_shielding_preserves_survival
    (a : Nat → Bool) (M : Nat) (hM : 16 ≤ M)
    (hGM : GoldenMean a) (hSurv : SubDiagSurvives a M) :
    (zeroFirst 1 a) 0 = false ∧
    GoldenMean (zeroFirst 1 a) ∧
    SubDiagSurvives (zeroFirst 1 a) M :=
  ⟨zeroFirst_one_at_zero a,
   zeroFirst_preserves_golden_mean 1 a hGM,
   bit0_shielding_preserves_subdiag a M hM hGM hSurv⟩

/-- **PROVED (Zero `sorry`)**:
    On any prefix `[0, K]`, a `GoldenMean` carrier with `b 0 = false` either has a least
    `00` separator `k0 < K` (with `b i = decide (i % 2 = 1)` for all `i ≤ k0`) or alternates
    `b i = decide (i % 2 = 1)` across the entire `[0, K]`. -/
theorem golden_mean_least_zero_separator_or_alternating (b : Nat → Bool) (hb0 : b 0 = false)
    (hGM : GoldenMean b) :
    ∀ (K : Nat),
      (∃ k0 : Nat,
        k0 < K ∧
        (∀ i : Nat, i ≤ k0 → b i = decide (i % 2 = 1)) ∧
        b k0 = false ∧
        b (k0 + 1) = false) ∨
      (∀ i : Nat, i ≤ K → b i = decide (i % 2 = 1))
  | 0 => Or.inr (fun i hi => by
      have h0 : i = 0 := by omega
      subst h0
      exact hb0)
  | K + 1 => by
      rcases golden_mean_least_zero_separator_or_alternating b hb0 hGM K with
        ⟨k0, hk0, hAlt, hz0, hz1⟩ | hAltK
      · exact Or.inl ⟨k0, by omega, hAlt, hz0, hz1⟩
      · by_cases hSep : b K = false ∧ b (K + 1) = false
        · exact Or.inl ⟨K, by omega, hAltK, hSep.1, hSep.2⟩
        · right
          intro i hi
          by_cases hiK : i ≤ K
          · exact hAltK i hiK
          · have hiEq : i = K + 1 := by omega
            subst hiEq
            have hbK := hAltK K (Nat.le_refl K)
            have hgmK := hGM K
            have hPar : decide ((K + 1) % 2 = 1) = !decide (K % 2 = 1) := by
              by_cases hOdd : K % 2 = 1
              · have hEven : (K + 1) % 2 = 0 := by omega
                simp [hOdd, hEven]
              · have hOdd1 : (K + 1) % 2 = 1 := by omega
                simp [hOdd, hOdd1]
            rw [hPar]
            revert hbK hgmK hSep
            cases b K <;> cases b (K + 1) <;> cases decide (K % 2 = 1) <;> decide

/-- **PROVED (Zero `sorry`)**:
    When `b 0 = false, b 1 = true, b 2 = false, b 3 = true`, the $7 \times 4$ toroidal crystal
    refutation (`alternating_prefix_refuted_by_stage_one`) forces a least `00` separator
    `4 ≤ k0 < M / 2` with `k0 % 2 = 0`, establishing `BranchCSurvives b M k0`. -/
theorem shielded_carrier_branch_c_of_b1_b3
    (b : Nat → Bool) (M : Nat) (_hM : 16 ≤ M)
    (hb0 : b 0 = false) (hb1 : b 1 = true) (_hb2 : b 2 = false) (hb3 : b 3 = true)
    (hGM : GoldenMean b) (hSurv : SubDiagSurvives b M) :
    ∃ k0 : Nat, BranchCSurvives b M k0 := by
  rcases golden_mean_least_zero_separator_or_alternating b hb0 hGM (M / 2) with
    ⟨k0, hk0Lt, hAlt, hz0, hz1⟩ | hAltAll
  · have hk0Ge4 : 4 ≤ k0 := by
      by_cases h4 : 4 ≤ k0
      · exact h4
      · exfalso
        have hCases : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 ∨ k0 = 3 := by omega
        rcases hCases with rfl | rfl | rfl | rfl
        · rw [hb1] at hz1; contradiction
        · rw [hb1] at hz0; contradiction
        · rw [hb3] at hz1; contradiction
        · rw [hb3] at hz0; contradiction
    have hk0Even : k0 % 2 = 0 := by
      have hk0Val := hAlt k0 (Nat.le_refl k0)
      rw [hz0] at hk0Val
      by_cases hEven : k0 % 2 = 0
      · exact hEven
      · have hOdd : k0 % 2 = 1 := by omega
        simp [hOdd] at hk0Val
    have hPrevOne : b (k0 - 1) = true := by
      have hPrev := hAlt (k0 - 1) (by omega)
      have hOdd : (k0 - 1) % 2 = 1 := by omega
      rw [hPrev]
      simp [hOdd]
    refine ⟨k0, hk0Ge4, hk0Even, by omega, ?_, hz0, hz1, hPrevOne, hGM, hSurv⟩
    intro i hi
    exact hAlt i (by omega)
  · exfalso
    exact alternating_prefix_refuted_by_stage_one b M hAltAll hSurv

/-- **PROVED COMBINATOR FOR BRANCH A & B (Zero `sorry` in `b 1 = false` and `b 3 = false` cases)**:
    Classifies any shielded `GoldenMean` carrier (`b 0 = false`) into:
    - Branch A (`b 1 = false`, proved with `0 sorry` via `exists_first_one_of_subDiagSurvives`),
    - Branch B (`b 1 = true ∧ b 3 = false`, proved with `0 sorry` via `hGM 1`), or
    - Branch C (`b 1 = true ∧ b 3 = true`, via `shielded_carrier_branch_c_of_b1_b3`). -/
theorem shielded_carrier_three_way_dichotomy
    (b : Nat → Bool) (M : Nat) (hM : 16 ≤ M)
    (hb0 : b 0 = false) (hGM : GoldenMean b) (hSurv : SubDiagSurvives b M) :
    (∃ n Delta : Nat, BranchACandidateSurvives b n Delta) ∨
    BranchBCandidateSurvives b M ∨
    (∃ k0 : Nat, BranchCSurvives b M k0) := by
  cases hb1 : b 1
  · left
    obtain ⟨n, Delta, hM_eq, hPref, hOne, hNext⟩ :=
      exists_first_one_of_subDiagSurvives b M (by omega) hGM hSurv
    have hn2 : 2 ≤ n := by
      by_cases h2 : 2 ≤ n
      · exact h2
      · exfalso
        have hCases : n = 0 ∨ n = 1 := by omega
        rcases hCases with rfl | rfl
        · rw [hb0] at hOne; contradiction
        · rw [hb1] at hOne; contradiction
    refine ⟨n, Delta, hn2, hPref, hOne, hNext, hGM, ?_⟩
    rw [← hM_eq]
    exact hSurv
  · have hb2 : b 2 = false := by
      have hgm1 := hGM 1
      rw [hb1] at hgm1
      simpa using hgm1
    cases hb3 : b 3
    · right
      left
      exact ⟨by omega, hb0, hb1, hb2, hb3, hGM, hSurv⟩
    · right
      right
      exact shielded_carrier_branch_c_of_b1_b3 b M hM hb0 hb1 hb2 hb3 hGM hSurv

theorem period_two_center_dichotomy
    (h_p2 : ∃ T0 : Nat, ∀ t : Nat, T0 ≤ t → center (t + 2) = center t) :
    (∃ (b : Nat → Bool) (n Delta : Nat), BranchACandidateSurvives b n Delta) ∨
    (∃ (b : Nat → Bool) (M : Nat), BranchBCandidateSurvives b M) ∨
    (∃ (b : Nat → Bool) (M k0 : Nat), BranchCSurvives b M k0) := by
  obtain ⟨M, hM, hAlt⟩ := period_two_aligned_onset h_p2
  have hGM := right_col_carrier_golden_mean M hAlt
  have hSurv := right_col_carrier_subdiag_survives M hAlt
  have hShield := bit0_shielding_preserves_survival (rightColCarrier M) M hM hGM hSurv
  rcases shielded_carrier_three_way_dichotomy
      (zeroFirst 1 (rightColCarrier M)) M hM hShield.1 hShield.2.1 hShield.2.2 with
    ⟨n, Delta, hA⟩ | hB | ⟨k0, hC⟩
  · exact Or.inl ⟨zeroFirst 1 (rightColCarrier M), n, Delta, hA⟩
  · exact Or.inr (Or.inl ⟨zeroFirst 1 (rightColCarrier M), M, hB⟩)
  · exact Or.inr (Or.inr ⟨zeroFirst 1 (rightColCarrier M), M, k0, hC⟩)

theorem center_not_eventually_period_two :
    ¬ (∃ T0 : Nat, ∀ t : Nat, T0 ≤ t → center (t + 2) = center t) := by
  intro h_p2
  rcases period_two_center_dichotomy h_p2 with
    ⟨b, n, Delta, hA⟩ | ⟨b, M, hB⟩ | ⟨b, M, k0, hC⟩
  · exact branch_a_all_delta_exclusion b n Delta hA
  · exact branch_b_exclusion b M hB
  · exact branch_c_bare_separator_exclusion b M k0 hC

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
