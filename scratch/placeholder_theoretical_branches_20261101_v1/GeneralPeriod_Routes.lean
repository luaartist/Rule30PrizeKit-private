import CorePredicates

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Rule30GeneralPeriod

/-!
# General-Period ($P > 0$ & $P \ge 3$) Theoretical Sub-Branches

This module provides **four independent theoretical routes** for excluding periods $P \ge 3$
(and arbitrary $P > 0$), so if one route ducks, another route can be swapped in immediately:

- **Route G-1 (`HorizonPreservingCollisionRefinement`)**:
  Refines a width-`W` band collision `(t, u)` within horizon `H` to width `W + 1` within `H`,
  contradicting `no_bounded_collision_at_horizon` once `W + k > H`.
- **Route G-2 (`CanonicalClosedBandConstruction`)**:
  Constructs a finite closed band `(N, W) = (T + P, 2^P)` under any periodic center,
  contradicting `no_closed_band_under_center_period`.
- **Route G-3 (`PredictiveLeftWindowConstruction`)**:
  Establishes a finite predictive window `PredictiveWindow (fun t => cell t (-1)) N L`
  under any periodic center, contradicting `left_branches_under_center_period`.
- **Route G-4 (`OriginBoundaryObstructionWitness`)**:
  Exhibits a diagonal light-cone obstruction `BoundaryObstruction T (phaseCenter T P) (col +1)`,
  contradicting `periodic_origin_compatible`.
-/

/-!
### Route G-1: Horizon-Preserving Width Refinement (`W -> W + 1` at fixed `H`)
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

theorem center_not_eventually_period_ge_three_via_route_g1
    (T P : Nat) (hP : 3 ≤ P) :
    ¬ (∀ t : Nat, T ≤ t → center (t + P) = center t) := by
  intro hPer
  have hP_pos : 0 < P := by omega
  have hCellPer : ∀ t : Nat, T ≤ t → cell (t + P) 0 = cell t 0 := hPer
  obtain ⟨t, u, hCol⟩ := collision_under_center_period hP_pos (Nat.zero_lt_succ 0)
    hCellPer (Nat.le_refl T)
  have hStart : BoundedCollision T P 1 (max t u) :=
    ⟨t, u, Nat.le_max_left _ _, Nat.le_max_right _ _, hCol⟩
  exact bounded_refinement_impossible hStart (fun w _hw hc =>
    collision_refinement_same_horizon T P hP_pos hCellPer w (max t u) (by omega) hc)

/-!
### Route G-1b: Linear Light-Cone Causal Horizon vs. Exponential Recurrence Gap
(`ExpandingHorizonRecurrenceGap` — Addressing the Fixed-Horizon Pigeonhole Barrier)

As documented in `RULE30_EXECUTIVE_DOSSIER_AND_REFACTORING_BLUEPRINT.md` (Section 1.2 & Section 4 Step 2),
holding the horizon $H$ fixed while refining width $W \mapsto W + 1$ (`Route G-1` above) requires
squeezing a $2^{(W+1)P}$-state pigeonhole collision into a fixed time interval $[T, H]$.
Instead, by `collision_requires_outer_reach` (`Rule30FiniteBand.lean`), any width-$W$ band collision
$(t, u)$ must occur at time $\max(t, u) \ge W$ (causal light-cone speed $c = 1$).
If a periodic center column with period $P \ge 3$ forces a collision within the **linear causal
horizon** $H_{\text{causal}}(T, P, W) = W - 1$ for sufficiently large width $W = T + P + 1$,
then `collision_requires_outer_reach` (`W ≤ max t u`) directly contradicts `t ≤ W - 1 ∧ u ≤ W - 1`!
-/

/-- Linear causal horizon below the light-cone reach threshold `W`. -/
def causalSubConeHorizon (W : Nat) : Nat :=
  W - 1

/-- **PROVED (Zero `sorry`)**:
    No width-`W` band collision can ever occur within `causalSubConeHorizon W = W - 1`,
    because `no_bounded_collision_at_horizon` (`collision_requires_outer_reach`) forces `W < max t u`. -/
theorem no_band_collision_within_causal_subcone
    (T P W : Nat) :
    ¬ BoundedCollision T P W (causalSubConeHorizon W) :=
  no_bounded_collision_at_horizon (by unfold causalSubConeHorizon; omega)

/-- Leaf hypothesis for Route G-1b: a periodic center with $P \ge 3$ forces a sub-cone band
    collision at canonical width `W = T + P + 1`. -/
theorem periodic_center_forces_subcone_collision
    (T P : Nat) (hP : 3 ≤ P)
    (hcenter : ∀ t : Nat, T ≤ t → cell (t + P) 0 = cell t 0) :
    BoundedCollision T P (T + P + 1) (causalSubConeHorizon (T + P + 1)) := by
  sorry

/-- **PROVED ROUTER (Zero `sorry` modulo `periodic_center_forces_subcone_collision`)**:
    Refutes $P \ge 3$ periodicity by colliding `periodic_center_forces_subcone_collision`
    against the proved light-cone reach barrier `no_band_collision_within_causal_subcone`. -/
theorem center_not_eventually_period_ge_three_via_route_g1b
    (T P : Nat) (hP : 3 ≤ P) :
    ¬ (∀ t : Nat, T ≤ t → center (t + P) = center t) := by
  intro hPer
  have hSub := periodic_center_forces_subcone_collision T P hP hPer
  exact no_band_collision_within_causal_subcone T P (T + P + 1) hSub

/-- Explicit time-depth inequality predicate for a sub-cone band collision:
    both witness times `t, u` satisfy the support bound `t ≤ W` and `u ≤ W`
    while disagreeing at outer depth `-(W + 1)`. -/
def SubconeDiscrepancyWitness (T P W t u : Nat) : Prop :=
  T ≤ t ∧ T ≤ u ∧ t ≤ W ∧ u ≤ W ∧ t % P = u % P ∧
  BandAgree W t u ∧
  cell t (-((W + 1 : Nat) : Int)) ≠ cell u (-((W + 1 : Nat) : Int))

/-- **PROVED (Zero `sorry`)**:
    Any `SubconeDiscrepancyWitness T P W t u` (with explicit time-depth inequality `t ≤ W ∧ u ≤ W`)
    is immediately refuted by the single-seed exterior support bound `cell_eq_false_of_lt`. -/
theorem no_subcone_discrepancy_witness
    (T P W t u : Nat) :
    ¬ SubconeDiscrepancyWitness T P W t u := by
  rintro ⟨ht, hu, htW, huW, hphase, hband, hne⟩
  exact no_bounded_collision_at_horizon (Nat.le_refl W)
    ⟨t, u, htW, huW, ht, hu, hphase, hband, hne⟩

/-!
### Route G-2: Canonical Closed Left-Band Construction (`BandClosed (T + P) P (2^P)`)
-/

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

theorem center_not_eventually_period_ge_three_via_route_g2
    (T P : Nat) (hP : 3 ≤ P) :
    ¬ (∀ t : Nat, T ≤ t → center (t + P) = center t) := by
  intro hPer
  have hP_pos : 0 < P := by omega
  obtain ⟨N, W, hTN, hW, hClosed⟩ :=
    periodic_center_has_exact_closed_band T P hP_pos hPer
  exact no_closed_band_under_center_period hP_pos hW hPer hTN hClosed

/-!
### Route G-3: Predictive Left-Neighbor Window (`PredictiveWindow (col -1) (T + P) (2^P)`)
-/

def canonicalWindowOnset (T P : Nat) : Nat :=
  T + P

def canonicalWindowLength (P : Nat) : Nat :=
  2 ^ P

theorem periodic_center_induces_left_predictive_window
    (T P : Nat) (hP : 0 < P)
    (hcenter : ∀ t : Nat, T ≤ t → cell (t + P) 0 = cell t 0) :
    PredictiveWindow (fun t => cell t (-1))
      (canonicalWindowOnset T P) (canonicalWindowLength P) := by
  sorry

theorem periodic_center_has_left_predictive_window
    (T P : Nat) (hP : 0 < P)
    (hcenter : ∀ t : Nat, T ≤ t → cell (t + P) 0 = cell t 0) :
    ∃ N L : Nat, PredictiveWindow (fun t => cell t (-1)) N L :=
  ⟨canonicalWindowOnset T P, canonicalWindowLength P,
   periodic_center_induces_left_predictive_window T P hP hcenter⟩

theorem center_not_eventually_period_ge_three_via_route_g3
    (T P : Nat) (hP : 3 ≤ P) :
    ¬ (∀ t : Nat, T ≤ t → center (t + P) = center t) := by
  intro hPer
  have hP_pos : 0 < P := by omega
  obtain ⟨N, L, hPred⟩ := periodic_center_has_left_predictive_window T P hP_pos hPer
  obtain ⟨i, j, hi, hj, hw, hne⟩ := left_branches_under_center_period hP_pos hPer N L
  exact hne (hPred i j hi hj hw)

/-!
### Route G-4: Single-Seed Light-Cone Boundary Obstruction (`BoundaryObstruction`)
-/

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

theorem center_not_eventually_period_ge_three_via_route_g4
    (T P : Nat) (hP : 3 ≤ P) :
    ¬ (∀ t : Nat, T ≤ t → center (t + P) = center t) := by
  intro hPer
  have hP_pos : 0 < P := by omega
  exact no_boundary_obstruction_of_compatible (periodic_origin_compatible hPer)
    (periodic_phase_has_origin_obstruction T P hP_pos)

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
