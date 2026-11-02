import Rule30FiniteBand
import Rule30PredictiveWindow

namespace Rule30GeneralPeriod.Research

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Rule30GeneralPeriod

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
    (hcenter : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0)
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
    (hcenter : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) :
    BandClosed (canonicalBandOnset T P) P (canonicalBandWidth P) := by
  sorry

theorem periodic_center_has_exact_closed_band
    (T P : Nat) (hP : 0 < P)
    (hcenter : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) :
    ∃ N W, T ≤ N ∧ 0 < W ∧ BandClosed N P W := by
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

theorem problem1_via_collision_refinement : Problem1 :=
  problem1_of_bounded_collision_refinement collision_refinement_same_horizon

theorem problem1_via_closed_band : Problem1 :=
  problem1_of_closed_band_construction periodic_center_has_exact_closed_band

theorem problem1_via_origin_obstruction : Problem1 :=
  problem1_of_universal_boundary_obstruction periodic_phase_has_origin_obstruction

end Rule30GeneralPeriod.Research
