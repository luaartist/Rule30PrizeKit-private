import Rule30GeneralPeriodBridge

/-!
# R30-GP-020: an exact, falsifiable finite-memory target

An eventually predictive window determines the next bit at EVERY occurrence
after a fixed onset, not merely within a sampled dataset. Its eventual
periodicity is proved with the core kit's finite-list pigeonhole theorem.
For the actual left neighbor, a periodic center therefore forces a branching
counterexample to EVERY proposed finite predictive window.
-/

namespace Rule30GeneralPeriod

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

def SameWindow (s : Nat → Bool) (L i j : Nat) : Prop :=
  ∀ k, k < L → s (i + k) = s (j + k)

/-- R30-GP-021: a uniform next-bit rule, not an empirical classifier. -/
def PredictiveWindow (s : Nat → Bool) (N L : Nat) : Prop :=
  ∀ i j, N ≤ i → N ≤ j → SameWindow s L i j → s (i + L) = s (j + L)

/-- Equal windows continue forever if the uniform next-bit law holds. -/
theorem equal_future_of_predictive {s : Nat → Bool} {N L i j : Nat}
    (hpred : PredictiveWindow s N L) (hi : N ≤ i) (hj : N ≤ j)
    (hw : SameWindow s L i j) : ∀ k, s (i + k) = s (j + k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      by_cases hk : k < L
      · exact hw k hk
      · have hLE : L ≤ k := by omega
        have hnext := hpred (i + (k - L)) (j + (k - L)) (by omega) (by omega)
          (fun a ha => by
            have hab : k - L + a < k := by omega
            simpa [Nat.add_assoc] using ih (k - L + a) hab)
        simpa [Nat.add_assoc, Nat.sub_add_cancel hLE] using hnext

/-- R30-GP-022: uniform predictive memory implies eventual periodicity.
No positive-window assumption is needed; L=0 describes an eventual constant. -/
theorem eventuallyPeriodic_of_predictive_window {s : Nat → Bool} {N L : Nat}
    (hpred : PredictiveWindow s N L) : EventuallyPeriodic s := by
  obtain ⟨m, n, hmn, _hbound, heq⟩ := pigeonhole L
    (fun m => (List.range L).map (fun k => s (N + m + k)))
    (fun _ => by simp)
  have hw : SameWindow s L (N + m) (N + n) := by
    intro k hk
    have h := congrArg (fun xs : List Bool => xs.getD k false) heq
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk, Option.map_some, Option.getD_some] using h
  have hfuture := equal_future_of_predictive hpred (by omega) (by omega) hw
  refine ⟨N + m, n - m, by omega, fun t ht => ?_⟩
  have h := hfuture (t - (N + m))
  have hleft : N + m + (t - (N + m)) = t := by omega
  have hright : N + n + (t - (N + m)) = t + (n - m) := by omega
  rw [hleft, hright] at h
  exact h.symm

/-- R30-GP-023: any nonperiodic sequence eventually branches after every
finite window length. This is an unbounded theorem, not a finite search. -/
theorem branching_of_not_eventuallyPeriodic {s : Nat → Bool}
    (haper : ¬ EventuallyPeriodic s) (N L : Nat) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ SameWindow s L i j ∧ s (i + L) ≠ s (j + L) := by
  apply Classical.byContradiction
  intro hnone
  apply haper
  apply eventuallyPeriodic_of_predictive_window (N := N) (L := L)
  intro i j hi hj hw
  apply Classical.byContradiction
  intro hne
  exact hnone ⟨i, j, hi, hj, hw, hne⟩

/-- R30-GP-024: under a candidate center period, column -1 cannot have ANY
eventually predictive finite window. Existing adjacent-column work is reused. -/
theorem left_branches_under_center_period {T P : Nat} (hP : 0 < P)
    (hcenter : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (N L : Nat) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ SameWindow (fun t => cell t (-1)) L i j ∧
      cell (i + L) (-1) ≠ cell (j + L) (-1) := by
  apply branching_of_not_eventuallyPeriodic (N := N) (L := L)
  intro hleft
  have hright : EventuallyPeriodic (fun t => cell t ((-1 : Int) + 1)) :=
    ⟨T, P, hP, hcenter⟩
  exact not_adjacent (-1) hleft hright

/-- R30-GP-025: proving a predictive window exists for the actual left
neighbor under EVERY candidate period suffices for the official Problem1.
The hypothesis is still OPEN; it is not inferred from a periodic drive. -/
theorem problem1_of_left_predictive_windows
    (hWindow : ∀ T P : Nat, 0 < P →
      (∀ t, T ≤ t → cell (t + P) 0 = cell t 0) →
      ∃ N L, PredictiveWindow (fun t => cell t (-1)) N L) : Problem1 := by
  rintro ⟨T, P, hP, hcenter⟩
  obtain ⟨N, L, hpred⟩ := hWindow T P hP hcenter
  obtain ⟨i, j, hi, hj, hw, hne⟩ := left_branches_under_center_period hP hcenter N L
  exact hne (hpred i j hi hj hw)

#print axioms equal_future_of_predictive
#print axioms eventuallyPeriodic_of_predictive_window
#print axioms left_branches_under_center_period
#print axioms problem1_of_left_predictive_windows

end Rule30GeneralPeriod