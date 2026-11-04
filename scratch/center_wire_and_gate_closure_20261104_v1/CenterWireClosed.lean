import ErrorConnector_Section3_GeneralPeriodAndBlockTree
import TriangleProved

namespace Rule30DiagonalInversion
open Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
open Ruliology.CellularAutomata.Rule30Jen
open Rule30Triangle

/-!
# Workstream 3A: Zero-`sorry` Closure of `CenterWireScratch.lean` via `TriangleProved`

Closes both benchmark `sorry` declarations in `CenterWireScratch.lean` (`true_run_left_triangle`
and `hcenter_forces_left_depth_periodic`) by importing `TriangleProved` (`Rule30Triangle.triangle_depth`,
`Rule30Triangle.neg`, `Rule30Triangle.neg_add_two`), and adds the parametric solvency theorems
`demand_exceeds_reach_of_le_rigidity` and `rigidity_shortfall_of_demand` with **0 `sorryAx`**
and **0 `Classical.choice`**.
-/

theorem center_true_forces_left_two (s : Nat)
    (h0 : cell s 0 = true) (h1 : cell (s + 1) 0 = true) :
    cell s (-2) = cell (s + 2) 0 := by
  have step : cell (s + 1) (-1) =
      xor (cell s (-2)) (cell s (-1) || cell s 0) := rfl
  have l1 : cell (s + 1) (-1) = !(cell (s + 2) 0) :=
    seam_center_true_forces_left (s + 1) h1
  rw [l1, h0] at step
  revert step
  cases cell (s + 2) 0 <;> cases cell s (-2) <;> cases cell s (-1) <;> decide

theorem center_true_forces_left_three (s : Nat)
    (h0 : cell s 0 = true) (h1 : cell (s + 1) 0 = true) (h2 : cell (s + 2) 0 = true) :
    cell s (-3) = !(cell (s + 3) 0) := by
  have step : cell (s + 1) (-2) =
      xor (cell s (-3)) (cell s (-2) || cell s (-1)) := rfl
  have d2 : cell s (-2) = cell (s + 2) 0 := center_true_forces_left_two s h0 h1
  have l1 : cell s (-1) = !(cell (s + 1) 0) := seam_center_true_forces_left s h0
  have d2' : cell (s + 1) (-2) = cell (s + 3) 0 :=
    center_true_forces_left_two (s + 1) h1 h2
  rw [d2', d2, l1] at step
  revert h1 h2 step
  cases cell (s + 3) 0 <;> cases cell s (-3) <;>
    cases cell (s + 2) 0 <;> cases cell (s + 1) 0 <;> decide

/-- Even parity evaluation of `Rule30Triangle.neg`: `neg (2 * m) true = true`. -/
theorem neg_even_true : ∀ m : Nat, neg (2 * m) true = true
  | 0 => rfl
  | m + 1 => by
      have h : 2 * (m + 1) = (2 * m) + 2 := by omega
      rw [h, neg_add_two]
      exact neg_even_true m

/-- Odd parity evaluation of `Rule30Triangle.neg`: `neg (2 * m + 1) true = false`. -/
theorem neg_odd_true (m : Nat) : neg (2 * m + 1) true = false := by
  have h : 2 * m + 1 = (2 * m) + 1 := rfl
  rw [h, neg_true_succ, neg_even_true m]
  rfl

/-- Explicit parity formula for `neg (j + 1) true`. -/
theorem neg_succ_true_eq_ite (j : Nat) :
    neg (j + 1) true = (if j % 2 = 0 then false else true) := by
  by_cases hj : j % 2 = 0
  · have hodd : j + 1 = 2 * (j / 2) + 1 := by omega
    rw [if_pos hj, hodd, neg_odd_true (j / 2)]
  · have heven : j + 1 = 2 * (j / 2 + 1) := by omega
    rw [if_neg hj, heven, neg_even_true (j / 2 + 1)]

/-- **PROVED (`0 sorryAx`, `0 Classical.choice`, `[propext, Quot.sound]`).**
    A run of `W + 1` trues (`0 <= i <= W`) at `s` determines the whole left triangle of depth `W`,
    with alternating sign. Closed via `Rule30Triangle.triangle_depth`. -/
theorem true_run_left_triangle (s W : Nat)
    (hrun : ∀ j : Nat, j ≤ W → cell (s + j) 0 = true) :
    ∀ j : Nat, j < W →
      cell s (-((j : Int) + 1)) =
        (if j % 2 = 0 then !(cell (s + j + 1) 0) else cell (s + j + 1) 0) := by
  intro j hj
  have htri : cell s (-(((j + 1 : Nat) : Int))) = neg (j + 1) true :=
    triangle_depth (j + 1) s (fun i hi => hrun i (by omega))
  have hint : -((j : Int) + 1) = -(((j + 1 : Nat) : Int)) := by omega
  have hcj : cell (s + j + 1) 0 = true := by
    have h := hrun (j + 1) (by omega)
    simpa [Nat.add_assoc] using h
  rw [hint, htri, neg_succ_true_eq_ite j, hcj]
  by_cases hmod : j % 2 = 0
  · rw [if_pos hmod, if_pos hmod]; rfl
  · rw [if_neg hmod, if_neg hmod]

/-- **PROVED (`0 sorryAx`, `0 Classical.choice`, `[propext, Quot.sound]`).**
    Under `hcenter`, the depth-`j` left column at time `s` equals the depth-`j` left column at
    time `s + P` wherever the run condition holds. -/
theorem hcenter_forces_left_depth_periodic {T P : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (s j W : Nat) (hT : T ≤ s) (hj : j < W)
    (hrun : ∀ i : Nat, i ≤ W → cell (s + i) 0 = true) :
    cell s (-((j : Int) + 1)) = cell (s + P) (-((j : Int) + 1)) := by
  have hrunP : ∀ i : Nat, i ≤ W → cell (s + P + i) 0 = true := by
    intro i hi
    have h1 : s + P + i = (s + i) + P := by omega
    rw [h1, hcenter (s + i) (by omega)]
    exact hrun i hi
  have h_s := true_run_left_triangle s W hrun j hj
  have h_sP := true_run_left_triangle (s + P) W hrunP j hj
  have hshift : cell (s + P + j + 1) 0 = cell (s + j + 1) 0 := by
    have h1 : s + P + j + 1 = (s + j + 1) + P := by omega
    rw [h1]
    exact hcenter (s + j + 1) (by omega)
  rw [h_s, h_sP, hshift]

theorem reach_demand_gap (T P : Nat) (hT : 54 ≤ T) :
    ¬ ((T + P) - 25 ≤ P - 1) := by omega

/-- Parametric solvency impossibility: for any rigidity constant `c <= t0`, the demand
    `(T + P) - c` at `T >= t0` strictly exceeds the maximum possible cyclic true-run reach `P - 1`. -/
theorem demand_exceeds_reach_of_le_rigidity (T P t0 c : Nat)
    (hT : t0 ≤ T) (hc : c ≤ t0) (hP : 1 ≤ P) :
    P - 1 < (T + P) - c := by omega

/-- Parametric shortfall lower bound: the gap between the rigidity demand `(T + P) - c`
    and the true-run reach `P - 1` is at least `t0 - c + 1` (independent of `P`). -/
theorem rigidity_shortfall_of_demand (T P t0 c : Nat)
    (hT : t0 ≤ T) (hc : c ≤ t0) (hP : 1 ≤ P) :
    t0 - c + 1 ≤ ((T + P) - c) - (P - 1) := by omega

theorem center_true_forces_left_four (s : Nat)
    (h0 : cell s 0 = true) (h1 : cell (s + 1) 0 = true)
    (h2 : cell (s + 2) 0 = true) (h3 : cell (s + 3) 0 = true) :
    cell s (-4) = cell (s + 4) 0 := by
  have step : cell (s + 1) (-3) =
      xor (cell s (-4)) (cell s (-3) || cell s (-2)) := rfl
  have d3 : cell s (-3) = !(cell (s + 3) 0) := center_true_forces_left_three s h0 h1 h2
  have d2 : cell s (-2) = cell (s + 2) 0 := center_true_forces_left_two s h0 h1
  have d3' : cell (s + 1) (-3) = !(cell (s + 4) 0) :=
    center_true_forces_left_three (s + 1) h1 h2 h3
  rw [d3', d3, d2] at step
  revert h3 h2 step
  cases cell (s + 4) 0 <;> cases cell s (-4) <;>
    cases cell (s + 3) 0 <;> cases cell (s + 2) 0 <;> decide

theorem center_true_forces_left_five (s : Nat)
    (h0 : cell s 0 = true) (h1 : cell (s + 1) 0 = true)
    (h2 : cell (s + 2) 0 = true) (h3 : cell (s + 3) 0 = true)
    (h4 : cell (s + 4) 0 = true) :
    cell s (-5) = !(cell (s + 5) 0) := by
  have step : cell (s + 1) (-4) =
      xor (cell s (-5)) (cell s (-4) || cell s (-3)) := rfl
  have d4 : cell s (-4) = cell (s + 4) 0 := center_true_forces_left_four s h0 h1 h2 h3
  have d3 : cell s (-3) = !(cell (s + 3) 0) := center_true_forces_left_three s h0 h1 h2
  have d4' : cell (s + 1) (-4) = cell (s + 5) 0 :=
    center_true_forces_left_four (s + 1) h1 h2 h3 h4
  rw [d4', d4, d3] at step
  revert h4 h3 step
  cases cell (s + 5) 0 <;> cases cell s (-5) <;>
    cases cell (s + 4) 0 <;> cases cell (s + 3) 0 <;> decide

theorem hcenter_left_two_periodic {T P : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (s : Nat) (hT : T ≤ s)
    (h0 : cell s 0 = true) (h1 : cell (s + 1) 0 = true) :
    cell s (-2) = cell (s + P) (-2) := by
  have w : cell s (-2) = cell (s + 2) 0 := center_true_forces_left_two s h0 h1
  have h0' : cell (s + P) 0 = true := by rw [hcenter s hT]; exact h0
  have h1' : cell (s + P + 1) 0 = true := by
    rw [show s + P + 1 = s + 1 + P by omega, hcenter (s + 1) (by omega)]; exact h1
  have w' : cell (s + P) (-2) = cell (s + P + 2) 0 :=
    center_true_forces_left_two (s + P) h0' h1'
  have hp2 : cell (s + 2 + P) 0 = cell (s + 2) 0 := hcenter (s + 2) (by omega)
  rw [w, w', show s + P + 2 = s + 2 + P by omega, hp2]

#print axioms center_true_forces_left_two
#print axioms center_true_forces_left_three
#print axioms true_run_left_triangle
#print axioms hcenter_forces_left_depth_periodic
#print axioms reach_demand_gap
#print axioms demand_exceeds_reach_of_le_rigidity
#print axioms rigidity_shortfall_of_demand
#print axioms center_true_forces_left_four
#print axioms center_true_forces_left_five
#print axioms hcenter_left_two_periodic

end Rule30DiagonalInversion

