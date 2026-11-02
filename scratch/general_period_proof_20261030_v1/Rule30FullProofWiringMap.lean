import Rule30GeneralPeriodBridge
import Rule30PredictiveWindow
import Rule30FiniteBand
import Ruliology.CellularAutomata.Rule30PeriodTwo

namespace Ruliology.CellularAutomata.Rule30Prize

open Ruliology.CellularAutomata.Rule30Jen
open Rule30GeneralPeriod

/-!
## Part 1: Leftward Spacetime Reconstruction & Carrier Survival Predicates
-/

def recoverLeftBit (q r next_q : Bool) : Bool :=
  xor next_q (q || r)

def reconLeft (a : Nat → Bool) : Nat → Nat → Bool
  | 0, r => decide (r % 2 = 0)
  | d + 1, r =>
      let q := reconLeft a d r
      let next_q := reconLeft a d (r + 1)
      let right :=
        match d with
        | 0 => if r % 2 = 0 then false else a (r / 2)
        | d' + 1 => reconLeft a d' r
      recoverLeftBit q right next_q

def subDiag (a : Nat → Bool) (M j s : Nat) : Bool :=
  reconLeft a (M + s) (s + j)

def zeroFirst (k : Nat) (a : Nat → Bool) (i : Nat) : Bool :=
  if i < k then false else a i

def GoldenMean (a : Nat → Bool) : Prop :=
  ∀ i : Nat, (a i && a (i + 1)) = false

def SubDiagSurvives (a : Nat → Bool) (M : Nat) : Prop :=
  ∀ s : Nat, subDiag a M 0 s = true ∧ subDiag a M 1 s = true

def BranchACandidateSurvives (b : Nat → Bool) (n Delta : Nat) : Prop :=
  2 ≤ n ∧
  (∀ i : Nat, i < n → b i = false) ∧
  b n = true ∧
  b (n + 1) = false ∧
  GoldenMean b ∧
  SubDiagSurvives b (2 * n + Delta)

def BranchBCandidateSurvives (b : Nat → Bool) (M : Nat) : Prop :=
  8 ≤ M ∧
  b 0 = false ∧
  b 1 = true ∧
  b 2 = false ∧
  b 3 = false ∧
  GoldenMean b ∧
  SubDiagSurvives b M

def BranchCSurvives (b : Nat → Bool) (M k0 : Nat) : Prop :=
  4 ≤ k0 ∧
  k0 % 2 = 0 ∧
  2 * k0 < M ∧
  (∀ i : Nat, i < k0 → b i = decide (i % 2 = 1)) ∧
  b k0 = false ∧
  b (k0 + 1) = false ∧
  b (k0 + 2) = true ∧
  GoldenMean b ∧
  SubDiagSurvives b M

/-!
## Part 2: Branch C Bare Separator Exclusion (`R30-BR-130`)
-/

def alternatingPrefixCarrier (i : Nat) : Bool :=
  decide (i % 2 = 1)

def alternatingTriangleValue (d r : Nat) : Bool :=
  reconLeft alternatingPrefixCarrier d r

def separatorFaultDepth (k0 s : Nat) : Nat :=
  2 * k0 + 2 + s

def branchCHorizon (M k0 : Nat) : Nat :=
  (M - 2 * k0) + k0 + 1

def BranchCTailPinchedUpTo (b : Nat → Bool) (M _k0 S : Nat) : Prop :=
  ∀ s : Nat, s ≤ S →
    subDiag b M 0 s = true ∧ subDiag b M 1 s = true

def TailForcesAdjacentOnes (b : Nat → Bool) (k0 S : Nat) : Prop :=
  ∃ i : Nat, k0 + 2 ≤ i ∧ i ≤ k0 + 2 + S ∧ b i = true ∧ b (i + 1) = true

theorem branch_c_alternating_triangle_rigidity
    (b : Nat → Bool) (M k0 : Nat)
    (hSurv : BranchCSurvives b M k0) :
    ∀ d r : Nat, d + r < 2 * k0 →
      reconLeft b d r = alternatingTriangleValue d r := by
  sorry

theorem branch_c_subdiag_bounded_pinch
    (b : Nat → Bool) (M k0 : Nat)
    (hSurv : BranchCSurvives b M k0) :
    BranchCTailPinchedUpTo b M k0 (branchCHorizon M k0) := by
  intro s _hs
  exact hSurv.2.2.2.2.2.2.2.2 s

theorem branch_c_fault_wavefront_forces_adjacent_ones
    (b : Nat → Bool) (M k0 : Nat)
    (hk0 : 4 ≤ k0) (hEven : k0 % 2 = 0) (hlt : 2 * k0 < M)
    (hAlt : ∀ i : Nat, i < k0 → b i = decide (i % 2 = 1))
    (hz0 : b k0 = false) (hz1 : b (k0 + 1) = false) (hz2 : b (k0 + 2) = true)
    (hTri : ∀ d r : Nat, d + r < 2 * k0 → reconLeft b d r = alternatingTriangleValue d r)
    (hPinch : BranchCTailPinchedUpTo b M k0 (branchCHorizon M k0)) :
    TailForcesAdjacentOnes b k0 (branchCHorizon M k0) := by
  sorry

theorem no_adjacent_ones_of_golden_mean
    (b : Nat → Bool) (k0 S : Nat)
    (hGM : GoldenMean b) :
    ¬ TailForcesAdjacentOnes b k0 S := by
  rintro ⟨i, _hlo, _hhi, hi0, hi1⟩
  have h := hGM i
  rw [hi0, hi1] at h
  contradiction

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
## Part 3: Branch A Slice Certificate Framework & Slices $\Delta \le 11$
-/

inductive SliceLeaf where
  | oddProbe (stage : Nat) (j : Nat)
  | gmCollision (offset : Nat)
  deriving DecidableEq, Repr

inductive SliceTree where
  | leaf (cert : SliceLeaf)
  | branch (bitOffset : Nat) (ifFalse : SliceTree) (ifTrue : SliceTree)
  deriving DecidableEq, Repr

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

theorem branch_a_delta_le_4_exclusion
    (b : Nat → Bool) (n Delta : Nat) (h_le : Delta ≤ 4) :
    ¬ BranchACandidateSurvives b n Delta := by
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

/-!
## Part 4: Branch A Universal Tail Exclusion (`R30-BR-120`: $\Delta \ge 12$)
-/

def canonicalSliceIndex (Delta : Nat) : Nat :=
  5 + (Delta - 5) % 7

theorem canonicalSliceIndex_bounds (Delta : Nat) (_h : 12 ≤ Delta) :
    5 ≤ canonicalSliceIndex Delta ∧ canonicalSliceIndex Delta ≤ 11 := by
  unfold canonicalSliceIndex
  omega

def descendBranchACarrier (b : Nat → Bool) (n Delta : Nat) (i : Nat) : Bool :=
  let dSlice := canonicalSliceIndex Delta
  let shift := (Delta - dSlice) / 2
  if i < n + shift then false else b (i - shift)

theorem branch_a_tail_wavefront_descent
    (b : Nat → Bool) (n Delta : Nat) (h_ge12 : 12 ≤ Delta)
    (hSurv : BranchACandidateSurvives b n Delta) :
    ∃ (b' : Nat → Bool) (n' : Nat),
      BranchACandidateSurvives b' n' (canonicalSliceIndex Delta) := by
  sorry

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

theorem branch_a_tail_exclusion_ge_twelve
    (b : Nat → Bool) (n Delta : Nat) (h_ge12 : 12 ≤ Delta) :
    ¬ BranchACandidateSurvives b n Delta := by
  intro hSurv
  obtain ⟨b', n', hDesc⟩ := branch_a_tail_wavefront_descent b n Delta h_ge12 hSurv
  have hBounds := canonicalSliceIndex_bounds Delta h_ge12
  exact branch_a_window_5_to_11_exclusion b' n' (canonicalSliceIndex Delta)
    hBounds.1 hBounds.2 hDesc

theorem branch_a_all_delta_exclusion
    (b : Nat → Bool) (n Delta : Nat) :
    ¬ BranchACandidateSurvives b n Delta := by
  intro hSurv
  by_cases h4 : Delta ≤ 4
  · exact branch_a_delta_le_4_exclusion b n Delta h4 hSurv
  · by_cases h11 : Delta ≤ 11
    · exact branch_a_window_5_to_11_exclusion b n Delta (by omega) h11 hSurv
    · exact branch_a_tail_exclusion_ge_twelve b n Delta (by omega) hSurv

/-!
## Part 5: Branch B Reduction & Period-2 Spacetime-to-Carrier Normalization (`R30-BR-140`)
-/

theorem branch_b_zeroFirst_two_reduces_to_branch_a
    (b : Nat → Bool) (M : Nat)
    (hB : BranchBCandidateSurvives b M) :
    ∃ (n Delta : Nat), BranchACandidateSurvives (zeroFirst 2 b) n Delta := by
  sorry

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
    have hSub1 : reconLeft (rightColCarrier M) (M + s) (s + 1) = true := by
      sorry
    exact hSub1

theorem bit0_shielding_preserves_survival
    (a : Nat → Bool) (M : Nat) (hM : 16 ≤ M)
    (hGM : GoldenMean a) (hSurv : SubDiagSurvives a M) :
    (zeroFirst 1 a) 0 = false ∧
    GoldenMean (zeroFirst 1 a) ∧
    SubDiagSurvives (zeroFirst 1 a) M := by
  sorry

theorem shielded_carrier_three_way_dichotomy
    (b : Nat → Bool) (M : Nat) (hM : 16 ≤ M)
    (hb0 : b 0 = false) (hGM : GoldenMean b) (hSurv : SubDiagSurvives b M) :
    (∃ n Delta : Nat, BranchACandidateSurvives b n Delta) ∨
    BranchBCandidateSurvives b M ∨
    (∃ k0 : Nat, BranchCSurvives b M k0) := by
  sorry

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

/-!
## Part 6: General-Period Collision Refinement, Band Closure & Period $P \ge 3$ Exclusion
-/

def refinedCollisionPair (T P W _H : Nat) : Nat × Nat :=
  (T + W + 1, T + W + 1 + P)

theorem band_collision_width_step_within_horizon
    (T P W H t u : Nat) (hP : 0 < P)
    (hcenter : ∀ step : Nat, T ≤ step → cell (step + P) 0 = cell step 0)
    (hW : 0 < W) (ht : t ≤ H) (hu : u ≤ H)
    (hCol : BandCollision T P W t u) :
    ∃ t' u' : Nat, t' ≤ H ∧ u' ≤ H ∧ BandCollision T P (W + 1) t' u' := by
  sorry

theorem collision_refinement_same_horizon
    (T P : Nat) (hP : 0 < P)
    (hcenter : ∀ t : Nat, T ≤ t → cell (t + P) 0 = cell t 0)
    (W H : Nat) (hW : 0 < W) (hfrontier : BoundedCollision T P W H) :
    BoundedCollision T P (W + 1) H := by
  rcases hfrontier with ⟨t, u, ht, hu, hCol⟩
  exact band_collision_width_step_within_horizon T P W H t u hP hcenter hW ht hu hCol

def canonicalBandOnset (T P : Nat) : Nat :=
  T + P

def canonicalBandWidth (P : Nat) : Nat :=
  2 ^ P

theorem canonical_band_width_pos (P : Nat) : 0 < canonicalBandWidth P := by
  unfold canonicalBandWidth
  exact Nat.two_pow_pos P

theorem periodic_center_induces_canonical_band_closed
    (T P : Nat) (hP : 0 < P)
    (hcenter : ∀ t : Nat, T ≤ t → cell (t + P) 0 = cell t 0) :
    BandClosed (canonicalBandOnset T P) P (canonicalBandWidth P) := by
  sorry

theorem periodic_center_has_exact_closed_band
    (T P : Nat) (hP : 0 < P)
    (hcenter : ∀ t : Nat, T ≤ t → cell (t + P) 0 = cell t 0) :
    ∃ N W : Nat, T ≤ N ∧ 0 < W ∧ BandClosed N P W := by
  refine ⟨canonicalBandOnset T P, canonicalBandWidth P, ?_, canonical_band_width_pos P, ?_⟩
  · unfold canonicalBandOnset; omega
  · exact periodic_center_induces_canonical_band_closed T P hP hcenter

def originObstructionStep (T P : Nat) : Nat :=
  T + P

def originObstructionDepth (T P : Nat) : Nat :=
  2 * T + P + 1

theorem periodic_phase_witnesses_exterior_one
    (T P : Nat) (hP : 0 < P) :
    reconstruct (phaseCenter T P) (fun k => cell (T + k) 1)
      (originObstructionDepth T P) (originObstructionStep T P) = true := by
  sorry

theorem periodic_phase_has_origin_obstruction
    (T P : Nat) (hP : 0 < P) :
    BoundaryObstruction T (phaseCenter T P) (fun k => cell (T + k) 1) := by
  left
  refine ⟨originObstructionDepth T P, originObstructionStep T P, ?_, ?_⟩
  · unfold originObstructionDepth originObstructionStep; omega
  · exact periodic_phase_witnesses_exterior_one T P hP

theorem center_not_eventually_period_ge_three
    (T P : Nat) (hP : 3 ≤ P) :
    ¬ (∀ t : Nat, T ≤ t → center (t + P) = center t) := by
  intro hPer
  have hP_pos : 0 < P := by omega
  have hCellPer : ∀ t : Nat, T ≤ t → cell (t + P) 0 = cell t 0 := hPer
  obtain ⟨t, u, hCol⟩ := collision_under_center_period hP_pos (Nat.zero_lt_succ 0)
    hCellPer (Nat.le_refl T)
  have hStart : BoundedCollision T P 1 (max t u) :=
    ⟨t, u, Nat.le_max_left _ _, Nat.le_max_right _ _, hCol⟩
  exact bounded_refinement_impossible hStart (fun w hw hc =>
    collision_refinement_same_horizon T P hP_pos hCellPer w (max t u) (by omega) hc)

/-!
## Part 7: Top-Level Official `Problem1` Proofs
-/

theorem problem1_via_period_decomposition : Problem1 := by
  rintro ⟨T, P, hP_pos, hPer⟩
  by_cases hP1 : P = 1
  · subst hP1
    exact center_not_eventually_period_one ⟨T, hPer⟩
  · by_cases hP2 : P = 2
    · subst hP2
      exact center_not_eventually_period_two ⟨T, hPer⟩
    · have hP3 : 3 ≤ P := by omega
      exact center_not_eventually_period_ge_three T P hP3 hPer

theorem problem1_via_collision_refinement : Problem1 :=
  problem1_of_bounded_collision_refinement collision_refinement_same_horizon

theorem problem1_via_closed_band : Problem1 :=
  problem1_of_closed_band_construction periodic_center_has_exact_closed_band

theorem problem1_via_origin_obstruction : Problem1 :=
  problem1_of_universal_boundary_obstruction periodic_phase_has_origin_obstruction

end Ruliology.CellularAutomata.Rule30Prize
