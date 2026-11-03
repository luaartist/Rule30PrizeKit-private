import ErrorConnector_Section3_GeneralPeriodAndBlockTree

namespace Rule30DiagonalInversion
open Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
open Ruliology.CellularAutomata.Rule30Jen

/-!
## SCRATCH — reaching from the centre column into the left seam

This file does not stay outside. It asks the one question that matters:

    **what does the centre column know about the columns to its left?**

Everything above this file computes *about* the seam from outside it (`BandAgree`, pool
refinement, defect sequences). This file inverts the direction: it takes the centre's own
future values and *computes the left triangle from them*.

The mechanism is the gated inversion of the rule one column out. At column `-1`:

    `cell (s+1) (-1) = xor (cell s (-2)) (cell s (-1) || cell s 0)`

If the centre at `s` is `true`, the OR saturates and the equation becomes `¬`-reflection:

    `cell (s+1) (-1) = !(cell s (-2))`      — column −2 is forced by column −1 one step later
    `cell s (-1)     = !(cell (s+1) 0)`     — and column −1 by the centre one step later  (Seam A)

Composing the two gives a *direct* centre → column −2 wire. That is `two` below.
One more composition gives centre → column −3, that is `three`.
The pattern that emerges is the whole point of this file:

    run of `W` trues at `s`  ⟹  `cell s (-(j+1)) = (¬)^(j mod 2) (cell (s+j+1) 0)`  for `j < W`

i.e. **the entire left triangle of depth `W` is a signed copy of the centre's next `W` values.**
Nothing outside the centre column is needed. That is the connection the pool machinery never made.

Claim status is marked per declaration and re-verified with `#print axioms`.
-/

/-! ### A. Depth 2 — centre → column `-2` (attempted as a real proof) -/

/-- With a run of two trues at `s`, column `-2` at time `s` **is** the centre at `s+2`.
    No seam hypothesis, no band agreement, no pool: the centre column alone. -/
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

/-! ### B. Depth 3 — centre → column `-3` (attempted as a real proof) -/

/-- With a run of three trues at `s`, column `-3` at time `s` is the **negation** of the centre
    at `s+3`. The sign alternates; this is the first place the lattice of signs appears. -/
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

/-! ### C. The general triangle — the induction this file is pointing at (`sorry`) -/

/-- **OPEN (recorded, not proved).** A run of `W` trues at `s` determines the whole left
    triangle of depth `W`, with alternating sign. This is the *exact* induction that the two
    proved cases above start; `two` is `j = 1`, `three` is `j = 2`.

    The `if ... then` is the sign lattice, not a case split on a decision. -/
theorem true_run_left_triangle (s W : Nat)
    (hrun : ∀ j : Nat, j ≤ W → cell (s + j) 0 = true) :
    ∀ j : Nat, j < W →
      cell s (-((j : Int) + 1)) =
        (if j % 2 = 0 then !(cell (s + j + 1) 0) else cell (s + j + 1) 0) := by
  sorry

/-! ### D. What this would give the centre-periodicity target (`sorry`) -/

/-- **OPEN (recorded, not proved).** Under `hcenter`, the depth-`j` left column at time `s` is
    `P`-periodic in `s` wherever the run condition holds — because the right-hand side of the
    triangle is a shift of the periodic centre. This is the *only* statement in the whole arc
    that reaches from `hcenter` into the seam without assuming a second periodic column. -/
theorem hcenter_forces_left_depth_periodic {T P : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (s j W : Nat) (hT : T ≤ s) (hj : j < W)
    (hrun : ∀ i : Nat, i ≤ W → cell (s + i) 0 = true) :
    cell s (-((j : Int) + 1)) = cell (s + P) (-((j : Int) + 1)) := by
  sorry

/-! ### E. The gap, stated so it cannot hide -/

/-- **PROVED (0 axioms).** The reach/demand mismatch, as arithmetic.

    The triangle's reach is the true-run length `W`, and `run_length_le_period_sub_one` (35cy)
    caps that at `P - 1`. The rigidity law `bandAgree_imp_add_twenty_five_lt` needs depth
    `u - 25`. With `u = T + P` and `T ≥ 54` — which the pool forces — the demand exceeds the
    reach by at least `79 - P`. **This inequality is the disease, in one line.** -/
theorem reach_demand_gap (T P : Nat) (hT : 54 ≤ T) :
    ¬ ((T + P) - 25 ≤ P - 1) := by omega

/-! ### B2. Depths 4 and 5 — does the parity pattern continue? -/

/-- Depth 4: run of four trues ⟹ column `-4` at `s` **is** the centre at `s+4` (sign flips back). -/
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

/-- Depth 5: run of five trues ⟹ column `-5` at `s` is the **negation** of the centre at `s+5`. -/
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

/-! ### B3. Does `hcenter` actually reach the seam? Depth 2, conditionally on the run. -/

/-- **The first `hcenter` → seam instance.** Under a `P`-periodic centre, column `-2` at time `s`
    equals column `-2` at time `s+P`, provided the centre is true on the two-step run at both.
    The two-step run at `s+P` comes free from periodicity — that is the whole reason this works. -/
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
#print axioms center_true_forces_left_four
#print axioms center_true_forces_left_five
#print axioms hcenter_left_two_periodic

end Rule30DiagonalInversion
