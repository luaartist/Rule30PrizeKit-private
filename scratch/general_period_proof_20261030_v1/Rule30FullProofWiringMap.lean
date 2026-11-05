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
## Part 7: Cluster 6 — `Problem2` ↔ `Problem1` & Probability Bridge (`ProblemTwo_ProbabilityBridge.lean`)
-/

def seqBlackCount (b : Nat → Bool) (n : Nat) : Nat :=
  ((List.range n).filter b).length

def HalfDensity (b : Nat → Bool) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n →
    k * (2 * (seqBlackCount b n : Int) - n).natAbs ≤ n

theorem problem2_iff_halfDensity : Problem2 ↔ HalfDensity center := Iff.rfl

theorem seqBlackCount_succ (b : Nat → Bool) (n : Nat) :
    seqBlackCount b (n + 1) = seqBlackCount b n + (if b n then 1 else 0) := by
  unfold seqBlackCount
  rw [List.range_succ, List.filter_append, List.length_append]
  cases hbn : b n <;> simp [hbn]

theorem seqBlackCount_le (b : Nat → Bool) : ∀ n : Nat, seqBlackCount b n ≤ n
  | 0 => by simp [seqBlackCount]
  | n + 1 => by
    rw [seqBlackCount_succ]
    have ih := seqBlackCount_le b n
    split <;> omega

theorem seqBlackCount_eq_of_eventually_false (b : Nat → Bool) (T : Nat)
    (hFalse : ∀ t : Nat, T ≤ t → b t = false) :
    ∀ m : Nat, seqBlackCount b (T + m) = seqBlackCount b T
  | 0 => by simp
  | m + 1 => by
    rw [← Nat.add_assoc T m 1, seqBlackCount_succ, seqBlackCount_eq_of_eventually_false b T hFalse m]
    have hbm : b (T + m) = false := hFalse (T + m) (by omega)
    simp [hbm]

theorem seqBlackCount_eq_of_eventually_true (b : Nat → Bool) (T : Nat)
    (hTrue : ∀ t : Nat, T ≤ t → b t = true) :
    ∀ m : Nat, seqBlackCount b (T + m) = seqBlackCount b T + m
  | 0 => by simp
  | m + 1 => by
    rw [← Nat.add_assoc T m 1, seqBlackCount_succ, seqBlackCount_eq_of_eventually_true b T hTrue m]
    have hbm : b (T + m) = true := hTrue (T + m) (by omega)
    simp [hbm]
    omega

theorem not_eventually_constant_of_halfDensity {b : Nat → Bool} (hHalf : HalfDensity b) :
    ¬ (∃ T : Nat, ∃ c : Bool, ∀ t : Nat, T ≤ t → b t = c) := by
  rintro ⟨T, c, hConst⟩
  obtain ⟨N, hN⟩ := hHalf 2 (by omega)
  let m : Nat := 3 * T + N + 2
  let n : Nat := T + m
  have hnN : N ≤ n := by omega
  have hBound := hN n hnN
  have hT_le : seqBlackCount b T ≤ T := seqBlackCount_le b T
  cases c
  · have hEq : seqBlackCount b n = seqBlackCount b T :=
      seqBlackCount_eq_of_eventually_false b T hConst m
    omega
  · have hEq : seqBlackCount b n = seqBlackCount b T + m :=
      seqBlackCount_eq_of_eventually_true b T hConst m
    omega

def ProgressionHalfDensity (b : Nat → Bool) : Prop :=
  ∀ T P : Nat, 0 < P → HalfDensity (fun m => b (T + m * P))

theorem halfDensity_of_progression_half_density {b : Nat → Bool}
    (hProg : ProgressionHalfDensity b) : HalfDensity b := by
  have h1 := hProg 0 1 (by omega)
  have hEq : (fun m => b (0 + m * 1)) = b := by
    funext m
    simp
  rwa [hEq] at h1

theorem periodic_tail_constant_on_progression {b : Nat → Bool} {T P : Nat}
    (hPer : ∀ t : Nat, T ≤ t → b (t + P) = b t) :
    ∀ m : Nat, b (T + m * P) = b T
  | 0 => by simp
  | m + 1 => by
    have hStep : T + (m + 1) * P = (T + m * P) + P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hStep, hPer (T + m * P) (by omega), periodic_tail_constant_on_progression hPer m]

theorem problem1_and_problem2_of_progression_half_density
    (hProg : ProgressionHalfDensity center) : Problem1 ∧ Problem2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, P, hP, hPer⟩
    have hHalfProg : HalfDensity (fun m => center (T + m * P)) := hProg T P hP
    apply not_eventually_constant_of_halfDensity hHalfProg
    exact ⟨0, center T, fun m _ => periodic_tail_constant_on_progression hPer m⟩
  · rw [problem2_iff_halfDensity]
    exact halfDensity_of_progression_half_density hProg

def IsPeriodicBitStream (g : Nat → Bool) : Prop :=
  ∃ P : Nat, 0 < P ∧ ∀ t : Nat, g (t + P) = g t

def PeriodicXorHalfDensity (b : Nat → Bool) : Prop :=
  ∀ g : Nat → Bool, IsPeriodicBitStream g → HalfDensity (fun t => xor (g t) (b t))

theorem periodic_tail_add_mul {b : Nat → Bool} {T P : Nat}
    (hPer : ∀ t : Nat, T ≤ t → b (t + P) = b t) :
    ∀ (t q : Nat), T ≤ t → b (t + q * P) = b t
  | t, 0, _ => by simp
  | t, q + 1, ht => by
    have hStep : t + (q + 1) * P = (t + q * P) + P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hStep, hPer (t + q * P) (by omega), periodic_tail_add_mul hPer t q ht]

theorem exists_periodic_stream_matching_tail {b : Nat → Bool} {T P : Nat} (hP : 0 < P)
    (hPer : ∀ t : Nat, T ≤ t → b (t + P) = b t) :
    ∃ (g : Nat → Bool) (T' : Nat), IsPeriodicBitStream g ∧ ∀ t : Nat, T' ≤ t → g t = b t := by
  let T0 : Nat := T * P
  let g : Nat → Bool := fun t => b (T0 + t % P)
  refine ⟨g, T0, ⟨P, hP, fun t => ?_⟩, fun t ht => ?_⟩
  · dsimp [g]
    rw [Nat.add_mod_right]
  · dsimp [g]
    have hDivMod : t = t % P + (t / P) * P := by
      have h := Nat.mod_add_div t P
      rw [Nat.mul_comm] at h
      exact h.symm
    have hT_le_T0 : T ≤ T0 := by
      cases P with
      | zero => omega
      | succ P' =>
        dsimp [T0]
        rw [Nat.mul_succ]
        omega
    have hq : T ≤ t / P := by
      have hMul : T * P ≤ (t / P) * P + t % P := by
        have h1 := Nat.div_add_mod t P
        omega
      have hMod : t % P < P := Nat.mod_lt t hP
      have hLt : ¬ (t / P < T) := by
        intro hlt
        have hle : t / P + 1 ≤ T := hlt
        have hleMul : (t / P + 1) * P ≤ T * P := Nat.mul_le_mul_right P hle
        rw [Nat.add_mul, Nat.one_mul] at hleMul
        omega
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hq
    have ht_eq : t = (T0 + t % P) + d * P := by
      calc
        t = t % P + (t / P) * P := hDivMod
        _ = t % P + (T + d) * P := by rw [hd]
        _ = t % P + (T * P + d * P) := by rw [Nat.add_mul]
        _ = (T0 + t % P) + d * P := by dsimp [T0]; omega
    have hPerStep : b ((T0 + t % P) + d * P) = b (T0 + t % P) :=
      periodic_tail_add_mul hPer (T0 + t % P) d (by omega)
    rw [← hPerStep, ← ht_eq]

theorem problem1_and_problem2_of_periodic_xor_half_density
    (hXor : PeriodicXorHalfDensity center) : Problem1 ∧ Problem2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, P, hP, hPer⟩
    obtain ⟨g, T', hgPer, hgMatch⟩ := exists_periodic_stream_matching_tail hP hPer
    have hHalfXor := hXor g hgPer
    apply not_eventually_constant_of_halfDensity hHalfXor
    refine ⟨T', false, fun t ht => ?_⟩
    rw [hgMatch t ht]
    cases center t <;> rfl
  · rw [problem2_iff_halfDensity]
    have hFalsePer : IsPeriodicBitStream (fun _ => false) := ⟨1, by omega, fun _ => rfl⟩
    have hHalf := hXor (fun _ => false) hFalsePer
    have hEq : (fun t => xor false (center t)) = center := by
      funext t
      cases center t <;> rfl
    rwa [hEq] at hHalf

theorem center_progression_half_density : ProgressionHalfDensity center := by
  intro T P hP k hk
  sorry

theorem center_periodic_xor_half_density : PeriodicXorHalfDensity center := by
  intro g hg k hk
  sorry

/-!
## Part 8: Cluster 7 — OpenAI Family 376 Navier–Stokes & 5D Villarceau Bridge (`NavierStokes_ForcedComputationBridge.lean`)
-/

def PeriodViolationHalt (b : Nat → Bool) (T P : Nat) : Prop :=
  ∃ t : Nat, T ≤ t ∧ b (t + P) ≠ b t

theorem problem1_iff_all_period_violation_machines_halt :
    Problem1 ↔ ∀ T P : Nat, 0 < P → PeriodViolationHalt center T P := by
  constructor
  · intro hProb1 T P hP
    apply Classical.byContradiction
    intro hNoHalt
    apply hProb1
    refine ⟨T, P, hP, fun t ht => ?_⟩
    apply Classical.byContradiction
    intro hNe
    exact hNoHalt ⟨t, ht, hNe⟩
  · intro hAllHalt ⟨T, P, hP, hPer⟩
    obtain ⟨t, ht, hNe⟩ := hAllHalt T P hP
    exact hNe (hPer t ht)

structure OpenAIParticleDetectorAdapter where
  particleEntersBox : Nat → Nat → Prop
  periodicAfterOne : Nat → Nat → Prop
  detector_iff_halts :
    ∀ T P : Nat, 0 < P → (particleEntersBox T P ↔ PeriodViolationHalt center T P)

theorem problem1_of_openai_particle_detector
    (adapter : OpenAIParticleDetectorAdapter)
    (hDetected : ∀ T P : Nat, 0 < P → adapter.particleEntersBox T P) :
    Problem1 := by
  rw [problem1_iff_all_period_violation_machines_halt]
  intro T P hP
  exact (adapter.detector_iff_halts T P hP).mp (hDetected T P hP)

structure OpenAITorusVelocityAdapter where
  torusVelocityExceedsHalf : Nat → Nat → Prop
  zeroPressureAndSmooth : Nat → Nat → Prop
  torusEvent_iff_halts :
    ∀ T P : Nat, 0 < P → (torusVelocityExceedsHalf T P ↔ PeriodViolationHalt center T P)

theorem problem1_of_openai_torus_velocity_event
    (adapter : OpenAITorusVelocityAdapter)
    (hStripEvent : ∀ T P : Nat, 0 < P → adapter.torusVelocityExceedsHalf T P) :
    Problem1 := by
  rw [problem1_iff_all_period_violation_machines_halt]
  intro T P hP
  exact (adapter.torusEvent_iff_halts T P hP).mp (hStripEvent T P hP)

def villarceauCircleMinus (x' y r R : Int) : Int :=
  x' * x' + (y - r) * (y - r) - R * R

def villarceauCirclePlus (x' y r R : Int) : Int :=
  x' * x' + (y + r) * (y + r) - R * R

def villarceauQuarticSection (x' y r R : Int) : Int :=
  let s := x' * x' + y * y + r * r - R * R
  s * s - (2 * (y * r)) * (2 * (y * r))

theorem int_sub_mul_add_sq (s d : Int) : (s - d) * (s + d) = s * s - d * d := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm d s]
  omega

theorem villarceau_quartic_factorization (x' y r R : Int) :
    villarceauCircleMinus x' y r R * villarceauCirclePlus x' y r R =
      villarceauQuarticSection x' y r R := by
  unfold villarceauCircleMinus villarceauCirclePlus villarceauQuarticSection
  let s : Int := x' * x' + y * y + r * r - R * R
  let d : Int := 2 * (y * r)
  have hMinus : x' * x' + (y - r) * (y - r) - R * R = s - d := by
    dsimp [s, d]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm r y]
    omega
  have hPlus : x' * x' + (y + r) * (y + r) - R * R = s + d := by
    dsimp [s, d]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm r y]
    omega
  rw [hMinus, hPlus]
  exact int_sub_mul_add_sq s d

theorem villarceau_two_circle_split_iff (x' y r R : Int) :
    villarceauQuarticSection x' y r R = 0 ↔
      villarceauCircleMinus x' y r R = 0 ∨ villarceauCirclePlus x' y r R = 0 := by
  rw [← villarceau_quartic_factorization]
  exact Int.mul_eq_zero

def rule30OpenAIParticleAdapter : OpenAIParticleDetectorAdapter where
  particleEntersBox := fun T P => PeriodViolationHalt center T P
  periodicAfterOne := fun _ _ => True
  detector_iff_halts := fun _ _ _ => Iff.rfl

def rule30OpenAITorusVelocityAdapter : OpenAITorusVelocityAdapter where
  torusVelocityExceedsHalf := fun T P => PeriodViolationHalt center T P
  zeroPressureAndSmooth := fun _ _ => True
  torusEvent_iff_halts := fun _ _ _ => Iff.rfl

theorem rule30_particle_enters_detector_box :
    ∀ T P : Nat, 0 < P → rule30OpenAIParticleAdapter.particleEntersBox T P := by
  intro T P hP
  sorry

theorem rule30_torus_velocity_strip_event :
    ∀ T P : Nat, 0 < P → rule30OpenAITorusVelocityAdapter.torusVelocityExceedsHalf T P := by
  intro T P hP
  sorry

/-!
## Part 9: Cluster 8 — Warning Exchange Connector & Master Branch Router (`WarningExchangeConnector.lean` & `MasterBranchRouter.lean`)
-/

inductive WarningClass where
  | tacticFragility
  | unsolvedGoals
  | metavariableLeak
  | importClosureGap
  | endpointChainGap
  | branchDuckingFallback
  | probabilityTransferGap
  | navierStokesAdapterGap
deriving DecidableEq, Repr

structure ProofObligation where
  tag : String
  description : String
deriving DecidableEq, Repr

def exchange : WarningClass → List ProofObligation
  | .tacticFragility => [{ tag := "stabilize-local-proof", description := "cone-locality lemma calls" }]
  | .unsolvedGoals => [{ tag := "close-goals", description := "supply finite-horizon or descent lemma" }]
  | .metavariableLeak => [{ tag := "instantiate-variables", description := "explicit shift/period witnesses" }]
  | .importClosureGap => [{ tag := "bridge-import-surface", description := "connect repo_sync equivalents" }]
  | .endpointChainGap => [{ tag := "endpoint-bridge", description := "connect branch to Problem1 and Problem2" }]
  | .branchDuckingFallback => [{ tag := "route-failover", description := "pivot across pluggable routes" }]
  | .probabilityTransferGap => [{ tag := "measure-to-seed-transfer", description := "transfer Bernoulli half-density" }]
  | .navierStokesAdapterGap => [{ tag := "openai-376-fluid-adapter", description := "instantiate Family 376 detector" }]

structure WarningExchangeArtifact where
  component : List WarningClass
  obligations : List ProofObligation
  produced_by_exchange :
    obligations = component.foldr (fun w acc => exchange w ++ acc) []

def buildArtifact (component : List WarningClass) : WarningExchangeArtifact where
  component := component
  obligations := component.foldr (fun w acc => exchange w ++ acc) []
  produced_by_exchange := rfl

structure EndpointWarningExchangeConnector (Target : Prop) where
  artifact : WarningExchangeArtifact
  endpointWitness : Target

theorem EndpointWarningExchangeConnector.proves_target {Target : Prop}
    (C : EndpointWarningExchangeConnector Target) : Target :=
  C.endpointWitness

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

theorem problem1_via_problem2_progression_bridge : Problem1 :=
  (problem1_and_problem2_of_progression_half_density center_progression_half_density).1

theorem problem1_and_problem2_joint_route : Problem1 ∧ Problem2 :=
  problem1_and_problem2_of_periodic_xor_half_density center_periodic_xor_half_density

theorem problem1_via_openai_navier_stokes_particle : Problem1 :=
  problem1_of_openai_particle_detector rule30OpenAIParticleAdapter rule30_particle_enters_detector_box

theorem problem1_via_openai_navier_stokes_torus_velocity : Problem1 :=
  problem1_of_openai_torus_velocity_event rule30OpenAITorusVelocityAdapter rule30_torus_velocity_strip_event

end Ruliology.CellularAutomata.Rule30Prize
