import Rule30GeneralPeriodBridge

/-!
# R30-GP-030: exact inflow obligation for a bounded left-band observer

The local rule determines every successor bit in a finite left band EXCEPT
for the unknown incoming bit at its outer boundary.  A periodic center does
not remove that bit. `BandClosed` states exactly the missing inflow property
on the ACTUAL single-seed orbit, with the boundary phase included.

All results here are proved; the existence of a closed band under a candidate
center period is deliberately not asserted.  The research file owns that gap.
-/

namespace Rule30GeneralPeriod

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

def leftBand (W t : Nat) : List Bool :=
  (List.range W).map (fun d => cell t (-((d + 1 : Nat) : Int)))

def BandAgree (W t u : Nat) : Prop :=
  ∀ d, d < W → cell t (-((d + 1 : Nat) : Int)) =
    cell u (-((d + 1 : Nat) : Int))

theorem leftBand_length (W t : Nat) : (leftBand W t).length = W := by
  simp [leftBand]

theorem bandAgree_of_eq {W t u : Nat} (h : leftBand W t = leftBand W u) :
    BandAgree W t u := by
  intro d hd
  have hget := congrArg (fun xs : List Bool => xs.getD d false) h
  simpa only [leftBand, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hd, Option.map_some, Option.getD_some] using hget

/-- R30-GP-031: identical bands, center and outer inflow imply identical
successor bands. All indices, including the leftmost band cell, are covered. -/
theorem bandAgree_step {W t u : Nat} (hband : BandAgree W t u)
    (hcenter : cell t 0 = cell u 0)
    (houter : cell t (-((W + 1 : Nat) : Int)) = cell u (-((W + 1 : Nat) : Int))) :
    BandAgree W (t + 1) (u + 1) := by
  intro d hd
  have hleft : cell t (-((d + 1 : Nat) : Int) - 1) =
      cell u (-((d + 1 : Nat) : Int) - 1) := by
    have hidx : -((d + 1 : Nat) : Int) - 1 = -((d + 2 : Nat) : Int) := by omega
    rw [hidx]
    by_cases hinner : d + 1 < W
    · exact hband (d + 1) hinner
    · have hlast : d + 1 = W := by omega
      have hlast' : d + 2 = W + 1 := by omega
      simpa only [hlast'] using houter
  have hright : cell t (-((d + 1 : Nat) : Int) + 1) =
      cell u (-((d + 1 : Nat) : Int) + 1) := by
    cases d with
    | zero => exact hcenter
    | succ d =>
        have hidx : -((d + 1 + 1 : Nat) : Int) + 1 = -((d + 1 : Nat) : Int) := by omega
        rw [hidx]
        exact hband d (by omega)
  change rule (cell t (-((d + 1 : Nat) : Int) - 1))
      (cell t (-((d + 1 : Nat) : Int))) (cell t (-((d + 1 : Nat) : Int) + 1)) =
    rule (cell u (-((d + 1 : Nat) : Int) - 1))
      (cell u (-((d + 1 : Nat) : Int))) (cell u (-((d + 1 : Nat) : Int) + 1))
  rw [hleft, hband d hd, hright]

/-- R30-GP-032: right-congruence of the summary (phase, left band) on the
actual orbit. The unknown `-(W+1)` inflow is not silently discarded. -/
def BandClosed (N P W : Nat) : Prop :=
  ∀ t u, N ≤ t → N ≤ u → t % P = u % P → BandAgree W t u →
    cell t (-((W + 1 : Nat) : Int)) = cell u (-((W + 1 : Nat) : Int))

/-- A concrete counterexample to exact phase/band inflow closure. -/
def BandCollision (N P W t u : Nat) : Prop :=
  N ≤ t ∧ N ≤ u ∧ t % P = u % P ∧ BandAgree W t u ∧
    cell t (-((W + 1 : Nat) : Int)) ≠ cell u (-((W + 1 : Nat) : Int))

theorem not_closed_iff_collision (N P W : Nat) :
    ¬ BandClosed N P W ↔ ∃ t u, BandCollision N P W t u := by
  constructor
  · intro hnot
    apply Classical.byContradiction
    intro hnone
    apply hnot
    intro t u ht hu hphase hband
    apply Classical.byContradiction
    intro hne
    exact hnone ⟨t, u, ht, hu, hphase, hband, hne⟩
  · rintro ⟨t, u, ht, hu, hphase, hband, hne⟩ hclosed
    exact hne (hclosed t u ht hu hphase hband)

theorem band_future_agree {T P N W m n : Nat}
    (hcenter : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0)
    (hN : T ≤ N) (hclosed : BandClosed N P W)
    (hband : BandAgree W (N + m * P) (N + n * P)) :
    ∀ k, BandAgree W (N + m * P + k) (N + n * P + k)
  | 0 => by simpa using hband
  | k + 1 => by
      have hprev := band_future_agree hcenter hN hclosed hband k
      have hphase : (N + m * P + k) % P = (N + n * P + k) % P := by
        simp [Nat.add_mod]
      have hc₁ := periodic_mul (f := fun t => cell t 0) (T := T) (P := P)
        hcenter m (N + k) (by omega)
      have hc₂ := periodic_mul (f := fun t => cell t 0) (T := T) (P := P)
        hcenter n (N + k) (by omega)
      have hid₁ : N + k + m * P = N + m * P + k := by omega
      have hid₂ : N + k + n * P = N + n * P + k := by omega
      rw [hid₁] at hc₁
      rw [hid₂] at hc₂
      have hnext := bandAgree_step hprev (hc₁.trans hc₂.symm)
        (hclosed _ _ (by omega) (by omega) hphase hprev)
      simpa only [Nat.add_assoc] using hnext

/-- R30-GP-033: a positive-width closed band under a periodic center
forces actual column -1 to be eventually periodic. -/
theorem left_eventuallyPeriodic_of_closed_band {T P N W : Nat}
    (hP : 0 < P) (hW : 0 < W)
    (hcenter : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0)
    (hN : T ≤ N) (hclosed : BandClosed N P W) :
    EventuallyPeriodic (fun t => cell t (-1)) := by
  obtain ⟨m, n, hmn, _hbound, heq⟩ := pigeonhole W
    (fun m => leftBand W (N + m * P)) (fun _ => leftBand_length _ _)
  have hfuture := band_future_agree hcenter hN hclosed (bandAgree_of_eq heq)
  refine ⟨N + m * P, (n - m) * P, Nat.mul_pos (by omega) hP, fun t ht => ?_⟩
  have h := hfuture (t - (N + m * P)) 0 (by omega)
  have hid₁ : N + m * P + (t - (N + m * P)) = t := by omega
  have hid₂ : N + n * P + (t - (N + m * P)) = t + (n - m) * P := by
    rw [Nat.sub_mul]
    have hmul := Nat.mul_le_mul_right P (Nat.le_of_lt hmn)
    omega
  rw [hid₁, hid₂] at h
  exact h.symm

/-- R30-GP-034: falsification target. If center periodicity held, NO fixed
left-band/phase summary could have exact outer-inflow closure forever. -/
theorem no_closed_band_under_center_period {T P N W : Nat}
    (hP : 0 < P) (hW : 0 < W)
    (hcenter : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (hN : T ≤ N) :
    ¬ BandClosed N P W := by
  intro hclosed
  have hleft := left_eventuallyPeriodic_of_closed_band hP hW hcenter hN hclosed
  have hright : EventuallyPeriodic (fun t => cell t ((-1 : Int) + 1)) :=
    ⟨T, P, hP, hcenter⟩
  exact not_adjacent (-1) hleft hright

/-- R30-GP-036: explicit same-summary/different-inflow witnesses exist
at every finite width under a hypothetical center period. -/
theorem collision_under_center_period {T P N W : Nat}
    (hP : 0 < P) (hW : 0 < W)
    (hcenter : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (hN : T ≤ N) :
    ∃ t u, BandCollision N P W t u :=
  (not_closed_iff_collision N P W).1
    (no_closed_band_under_center_period hP hW hcenter hN)

/-- Collision witnesses cannot occur entirely before the outer inflow enters
the single-seed cone. This is a genuine origin constraint, not a search cap. -/
theorem collision_requires_outer_reach {N P W t u : Nat}
    (h : BandCollision N P W t u) : W < max t u := by
  apply Nat.lt_of_not_ge
  intro hbound
  have ht : t ≤ W := Nat.le_trans (Nat.le_max_left t u) hbound
  have hu : u ≤ W := Nat.le_trans (Nat.le_max_right t u) hbound
  have hfalse₁ := cell_eq_false_of_lt t (-((W + 1 : Nat) : Int)) (by omega)
  have hfalse₂ := cell_eq_false_of_lt u (-((W + 1 : Nat) : Int)) (by omega)
  exact h.2.2.2.2 (hfalse₁.trans hfalse₂.symm)

/-- A bounded collision frontier records both the width and witness horizon. -/
def BoundedCollision (N P W H : Nat) : Prop :=
  ∃ t u, t ≤ H ∧ u ≤ H ∧ BandCollision N P W t u

theorem no_bounded_collision_at_horizon {N P W H : Nat} (hHW : H ≤ W) :
    ¬ BoundedCollision N P W H := by
  rintro ⟨t, u, ht, hu, hcol⟩
  have hreach := collision_requires_outer_reach hcol
  have hmax : max t u ≤ H := Nat.max_le.mpr ⟨ht, hu⟩
  omega

/-- R30-GP-037: a frontier that can always refine its width without increasing
its witness horizon contradicts the single-seed cone. The refinement law is
an explicit hypothesis; it has NOT been established for Rule 30. -/
theorem bounded_refinement_impossible {N P W H : Nat}
    (hstart : BoundedCollision N P W H)
    (hstep : ∀ w, W ≤ w → BoundedCollision N P w H →
      BoundedCollision N P (w + 1) H) : False := by
  have hfrontier : ∀ k, BoundedCollision N P (W + k) H := by
    intro k
    induction k with
    | zero => simpa using hstart
    | succ k ih =>
        simpa only [Nat.add_assoc] using hstep (W + k) (by omega) ih
  exact no_bounded_collision_at_horizon (by omega : H ≤ W + (H + 1))
    (hfrontier (H + 1))

/-- R30-GP-038: a precise all-period proof route using collision refinement.
Unlike a one-hole `Problem1` wrapper, the recurrence bridge, collision
existence, horizon barrier and refinement-to-contradiction chain are proved. -/
theorem problem1_of_bounded_collision_refinement
    (hRefine : ∀ T P : Nat, 0 < P →
      (∀ t, T ≤ t → cell (t + P) 0 = cell t 0) →
      ∀ W H, 0 < W → BoundedCollision T P W H →
        BoundedCollision T P (W + 1) H) : Problem1 := by
  rintro ⟨T, P, hP, hcenter⟩
  obtain ⟨t, u, hcol⟩ := collision_under_center_period hP (Nat.zero_lt_succ 0)
    hcenter (Nat.le_refl T)
  have hstart : BoundedCollision T P 1 (max t u) :=
    ⟨t, u, Nat.le_max_left _ _, Nat.le_max_right _ _, hcol⟩
  exact bounded_refinement_impossible hstart (fun w hw hc =>
    hRefine T P hP hcenter w (max t u) (by omega) hc)

/-- R30-GP-035: sufficient construction obligation for Problem1.
Proving this premise needs an actual invariant; periodic drive alone does
not prove it. No unconditional `problem1` theorem is declared in this file. -/
theorem problem1_of_closed_band_construction
    (hBuild : ∀ T P : Nat, 0 < P →
      (∀ t, T ≤ t → cell (t + P) 0 = cell t 0) →
      ∃ N W, T ≤ N ∧ 0 < W ∧ BandClosed N P W) : Problem1 := by
  rintro ⟨T, P, hP, hcenter⟩
  obtain ⟨N, W, hN, hW, hclosed⟩ := hBuild T P hP hcenter
  exact no_closed_band_under_center_period hP hW hcenter hN hclosed

#print axioms bandAgree_step
#print axioms band_future_agree
#print axioms left_eventuallyPeriodic_of_closed_band
#print axioms no_closed_band_under_center_period
#print axioms problem1_of_closed_band_construction
#print axioms collision_under_center_period
#print axioms collision_requires_outer_reach
#print axioms bounded_refinement_impossible
#print axioms problem1_of_bounded_collision_refinement

end Rule30GeneralPeriod