import ErrorConnector_Section3_GeneralPeriodAndBlockTree

namespace Rule30Triangle
open Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
open Ruliology.CellularAutomata.Rule30Jen

/-!
## The signed left triangle — direct proof by two-level induction on depth

CORRECTION OF RECORD: an earlier note (`TRIANGLE_AUX_FIVE_QUESTIONS.md` Q3, and
`CENTER_WIRE_RESULTS.md` §7) claimed the recursion was not well-founded on depth. **That was wrong.**
`L_step` expresses the *deeper* depth in terms of shallower ones, provided it is solved in the right
direction:

    L (d+2) s = L (d+1) (s+1) ⊕ ( L (d+1) s ∨ L d s )

requiring only depths `d` and `d+1`, at times `s` and `s+1`. Depth is therefore a valid induction
parameter. No exterior-vacuum condition and no boundary termination is used.
-/

/-- `neg n b` negates `b` exactly `n` times. -/
def neg : Nat → Bool → Bool
  | 0, b => b
  | n + 1, b => !(neg n b)

/-- Depth `d` at time `t`: column `-(d)`. -/
def L (d t : Nat) : Bool := cell t (-((d : Int)))

/-- `neg` of `true` alternates: `q_d` is `true` for even `d`, `false` for odd. -/
theorem neg_true_succ (k : Nat) : neg (k + 1) true = !(neg k true) := rfl

/-- Consecutive `q`-values are complements, so their OR is `true`. -/
theorem neg_true_or_prev (k : Nat) : neg (k + 1) true || neg k true = true := by
  rw [neg_true_succ]
  cases h : neg k true
  · rfl
  · rfl

/-- `neg (k+2) b = neg k b`. -/
theorem neg_add_two (k : Nat) (b : Bool) : neg (k + 2) b = neg k b := by
  have h : neg (k + 2) b = Bool.not (Bool.not (neg k b)) := rfl
  rw [h]
  cases neg k b <;> rfl

/-- Scalar closure of the induction step: if `¬b = a ⊕ (¬b ∨ b)` then `a = b`. -/
theorem final_step (a b : Bool) (h : Bool.not b = xor a (Bool.not b || b)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- The step relation, in the direction the induction needs. -/
theorem L_step (k s : Nat) :
    L (k + 1) (s + 1) = xor (L (k + 2) s) (L (k + 1) s || L k s) := by
  show cell (s + 1) (-(((k + 1 : Nat) : Int))) =
      xor (cell s (-(((k + 2 : Nat) : Int))))
           (cell s (-(((k + 1 : Nat) : Int))) || cell s (-((k : Nat) : Int)))
  have h : cell (s + 1) (-(((k + 1 : Nat) : Int))) =
      rule (cell s (-(((k + 1 : Nat) : Int)) - 1))
           (cell s (-(((k + 1 : Nat) : Int))))
           (cell s (-(((k + 1 : Nat) : Int)) + 1)) := rfl
  have e1 : -(((k + 1 : Nat) : Int)) - 1 = -(((k + 2 : Nat) : Int)) := by omega
  have e2 : -(((k + 1 : Nat) : Int)) + 1 = -((k : Nat) : Int) := by omega
  rw [h, e1, e2]
  rfl

/-- Base case `d = 0`: depth `0` is the centre itself. -/
theorem triangle_zero (s : Nat) (h : cell s 0 = true) : L 0 s = neg 0 true := by
  show cell s 0 = true
  exact h

/-- Base case `d = 1`: a true at `s` and at `s+1` forces depth `1` to be `false`. -/
theorem triangle_one (s : Nat) (h0 : cell s 0 = true) (h1 : cell (s + 1) 0 = true) :
    L 1 s = neg 1 true := by
  show cell s (-1) = false
  rw [seam_center_true_forces_left s h0, h1]
  rfl

/-- The uniform statement at depth `d`. -/
def Tri (d : Nat) : Prop :=
  ∀ s : Nat, (∀ i : Nat, i ≤ d → cell (s + i) 0 = true) → L d s = neg d true

/-- **The signed left triangle, uniform in depth.**

    If the centre is true for `d + 1` consecutive steps from `s`, then column `-d` at time `s`
    equals `(!)^d true` — `true` for even `d`, `false` for odd `d`.

    Induction is on depth, carrying two consecutive levels at once, so that the step can use
    depths `d` and `d+1` to reach `d+2`. `L_step` is solved for its *deeper* input. -/
theorem tri_pair : ∀ d : Nat, Tri d ∧ Tri (d + 1) := by
  intro d
  induction d with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro s hrun
        exact triangle_zero s (hrun 0 (by omega))
      · intro s hrun
        exact triangle_one s (hrun 0 (by omega)) (hrun 1 (by omega))
  | succ k ih =>
      refine ⟨ih.2, ?_⟩
      intro s hrun
      -- shallower depths at s and s+1
      have hd : L (k + 1) s = neg (k + 1) true :=
        ih.2 s (fun i hi => hrun i (by omega))
      have hd0 : L k s = neg k true :=
        ih.1 s (fun i hi => hrun i (by omega))
      have hd1 : L (k + 1) (s + 1) = neg (k + 1) true :=
        ih.2 (s + 1) (fun i hi => by
          have hh : cell (s + (i + 1)) 0 = true := hrun (i + 1) (by omega)
          simpa [show s + 1 + i = s + (i + 1) by omega] using hh)
      have hstep := L_step k s
      rw [hd1, hd, hd0] at hstep
      -- hstep : neg (k+1) true = (L (k+2) s ^^ (neg (k+1) true || neg k true))
      have hstep2 : Bool.not (neg k true) =
          xor (L (k + 2) s) (Bool.not (neg k true) || neg k true) := hstep
      have key : L (k + 2) s = neg k true :=
        final_step (L (k + 2) s) (neg k true) hstep2
      show L (k + 2) s = neg (k + 2) true
      rw [neg_add_two k true]
      exact key

/-- **Triangle theorem.** -/
theorem triangle_depth (d : Nat) : Tri d := (tri_pair d).1

/-- The `triangle_aux` statement of the failed attempt, recovered. -/
theorem triangle_aux_recovered (n d : Nat) (_hdn : d ≤ n) (s : Nat)
    (hrun : ∀ i : Nat, i ≤ d → cell (s + i) 0 = true) :
    L d s = neg d true :=
  triangle_depth d s hrun

#print axioms neg_true_succ
#print axioms neg_true_or_prev
#print axioms L_step
#print axioms triangle_zero
#print axioms triangle_one
#print axioms tri_pair
#print axioms triangle_depth
#print axioms triangle_aux_recovered

end Rule30Triangle