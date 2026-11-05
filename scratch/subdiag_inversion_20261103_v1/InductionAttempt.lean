import ErrorConnector_Section3_GeneralPeriodAndBlockTree

namespace Rule30DiagonalInversion
open Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
open Ruliology.CellularAutomata.Rule30Jen

/-!
## Induction attempt for the signed left triangle

Target:  `L d s = neg d (cell (s + d) 0)`  given a run of `d` trues at `s`,
where `L d s = cell s (-(d))` and `neg d` negates `d` times.

Why this form: the closed form is `L_d(s) = (!)^d c(s+d)`, i.e. an alternating sign with
**no parity branch in the statement**. `d=1` is Seam A, `d=5` is `center_true_forces_left_five`.

This file is separate from `CenterWireScratch.lean` so that a failed attempt cannot disturb
the verified results there.
-/

/-! ### Alternating sign, as an explicit recursion (no library dependence) -/

/-- `neg n b` negates `b` exactly `n` times. -/
def neg : Nat → Bool → Bool
  | 0, b => b
  | n + 1, b => !(neg n b)

/-- Consecutive iterates alternate, so their OR is `true`. Stated as a standalone theorem
    precisely so that `cases` inside the proof cannot rewrite the *statement* it is proving
    (which is what silently mangled an earlier inline `have`). -/
theorem neg_succ_or (k : Nat) : neg (k + 1) true || neg k true = true := by
  have hstep : neg (k + 1) true = !(neg k true) := rfl
  rw [hstep]
  cases h : neg k true
  · rfl
  · rfl

-- (An earlier `or_not_not` / `neg_or_succ` pair was **removed**: the claim
--  “`a || b = true → !a || !b = true`” is FALSE when both are true (`!a || !b = false`).
--  The alternation fact is instead proved inline as `hor` below, where it is true.)

/-! ### Depth and the step relation -/

/-- Depth `d` at time `t`: column `-(d)`. -/
def L (d t : Nat) : Bool := cell t (-((d : Int)))

/-- One column out, one step later: depth `k+1` at `s+1` is the xor of depth `k+2` at `s`
    with the OR of depths `k+1` and `k` at `s`. -/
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

/-! ### The induction -/

theorem triangle_aux : ∀ n : Nat, ∀ d : Nat, d ≤ n → ∀ s : Nat,
    (∀ i : Nat, i ≤ d → cell (s + i) 0 = true) → L d s = neg d (cell (s + d) 0)
  | 0, d, hd, s, hrun => by
      have hd0 : d = 0 := by omega
      subst hd0
      show cell s 0 = cell (s + 0) 0
      rfl
  | n + 1, d, hd, s, hrun => by
      match d with
      | 0 =>
          show cell s 0 = cell (s + 0) 0
          rfl
      | 1 =>
          show cell s (-1) = !(cell (s + 1) 0)
          exact seam_center_true_forces_left s (hrun 0 (by omega))
      | k + 2 =>
          have hstep := L_step k s
          have ih1 : L (k + 1) (s + 1) = neg (k + 1) (cell (s + 1 + (k + 1)) 0) :=
            triangle_aux n (k + 1) (by omega) (s + 1)
              (by
                intro i hi
                have hh : cell (s + (i + 1)) 0 = true := hrun (i + 1) (by omega)
                simpa [show s + 1 + i = s + (i + 1) by omega] using hh)
          have ih2 : L (k + 1) s = neg (k + 1) (cell (s + (k + 1)) 0) :=
            triangle_aux n (k + 1) (by omega) s
              (by intro i hi; exact hrun i (by omega))
          have ih3 : L k s = neg k (cell (s + k) 0) :=
            triangle_aux n k (by omega) s
              (by intro i hi; exact hrun i (by omega))
          have hall1 : cell (s + (k + 1)) 0 = true := hrun (k + 1) (by omega)
          have hall2 : cell (s + k) 0 = true := hrun k (by omega)
          rw [ih2, ih3, hall1, hall2] at hstep
          -- hstep : !(neg (k+1) true) = xor (L (k+2) s) (neg (k+1) true || neg k true)
          rw [neg_succ_or k] at hstep
          -- hstep : !(neg (k+1) true) = xor (L (k+2) s) true
          show L (k + 2) s = neg (k + 2) (cell (s + (k + 2)) 0)
          rw [ih1] at hstep
          have hc : cell (s + 1 + (k + 1)) 0 = cell (s + (k + 2)) 0 := by
            rw [show s + 1 + (k + 1) = s + (k + 2) by omega]
          rw [hc] at hstep
          cases hL : L (k + 2) s <;> cases hneg : neg (k + 1) (cell (s + (k + 2)) 0) <;>
            simp_all [neg]

#print axioms neg_or_succ
#print axioms L_step
#print axioms triangle_aux

end Rule30DiagonalInversion
