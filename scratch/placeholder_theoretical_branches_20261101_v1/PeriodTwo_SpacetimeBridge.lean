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

theorem branch_b_zeroFirst_two_preserves_subdiag
    (b : Nat → Bool) (M : Nat)
    (hB : BranchBCandidateSurvives b M) :
    SubDiagSurvives (zeroFirst 2 b) M := by
  sorry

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

theorem period_two_aligned_onset
    (h_p2 : ∃ T0 : Nat, ∀ t : Nat, T0 ≤ t → center (t + 2) = center t) :
    ∃ M : Nat, 16 ≤ M ∧ ∀ u : Nat, cell (M + u) 0 = decide (u % 2 = 0) := by
  sorry

theorem right_col_carrier_golden_mean
    (M : Nat) (hAlt : ∀ u : Nat, cell (M + u) 0 = decide (u % 2 = 0)) :
    GoldenMean (rightColCarrier M) := by
  sorry

theorem reconLeft_eq_spacetime_cell
    (M : Nat) (hAlt : ∀ u : Nat, cell (M + u) 0 = decide (u % 2 = 0))
    (d r : Nat) :
    reconLeft (rightColCarrier M) d r = cell (M + r) (-(d : Int)) := by
  sorry

theorem right_col_carrier_subdiag_j1_pinning
    (M : Nat) (hAlt : ∀ u : Nat, cell (M + u) 0 = decide (u % 2 = 0))
    (s : Nat) :
    reconLeft (rightColCarrier M) (M + s) (s + 1) = true := by
  sorry

/-- **PROVED COMBINATOR (Zero `sorry` in assembly)**:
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

theorem bit0_shielding_preserves_subdiag
    (a : Nat → Bool) (M : Nat) (hM : 16 ≤ M)
    (hGM : GoldenMean a) (hSurv : SubDiagSurvives a M) :
    SubDiagSurvives (zeroFirst 1 a) M := by
  sorry

/-- **PROVED COMBINATOR (Zero `sorry` in assembly)**:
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

theorem shielded_carrier_branch_c_of_b1_b3
    (b : Nat → Bool) (M : Nat) (hM : 16 ≤ M)
    (hb0 : b 0 = false) (hb1 : b 1 = true) (hb2 : b 2 = false) (hb3 : b 3 = true)
    (hGM : GoldenMean b) (hSurv : SubDiagSurvives b M) :
    ∃ k0 : Nat, BranchCSurvives b M k0 := by
  sorry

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
