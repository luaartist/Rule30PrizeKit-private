/-
# The stationary target and the reverse test

Everything before this point produced evidence that recedes: measure `p(n)` further and the offset
changes; check more periods and new islands appear. The goalpost moves because every claim is
measured on a finite prefix while the conjecture is universal.

The stationary target is the one statement that, once proved, cannot be weakened:

    ∀ n ≥ 1, p(n+1) > p(n)

By Morse–Hedlund this is equivalent to non-eventual-periodicity. Unlike "p(n) = 3n" (offset drifts)
or "D(P) ≤ 255" (horizon refutes), the strict inequality is monotone: if it holds at every `n`, no
further measurement weakens it.

The reverse test: `p(n+1) = p(n)` for some `n` would collapse to eventual periodicity and kill the
claim. This file states both directions explicitly so neither can be mistaken for the other.
-/
import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways
open Rule30Jen
open Rule30PeriodTwoCoupled (altCol)

set_option maxRecDepth 1000000

namespace Goalpost

/-! ## Packed recurrence (same as CQ_Bridged) -/

def step (y : Nat) : Nat := 2 * y ^^^ (y ||| y / 2)
def force (r : Bool) (y : Nat) : Nat := 2 * (y / 2) + (if r then 1 else 0)
def B : Nat → Nat
  | 0 => 1
  | t + 1 => force (altCol (t + 1)) (step (B t))

theorem force_testBit_zero (r : Bool) (y : Nat) : (force r y).testBit 0 = r := by
  cases r <;> simp [force, Nat.testBit_zero] <;> omega

theorem force_testBit_succ (r : Bool) (y k : Nat) :
    (force r y).testBit (k + 1) = y.testBit (k + 1) := by
  have e : force r y / 2 = y / 2 := by
    unfold force; cases r <;> simp <;> omega
  have h1 : (force r y).testBit (k + 1) = (force r y / 2).testBit k := Nat.testBit_succ _ k
  have h2 : y.testBit (k + 1) = (y / 2).testBit k := Nat.testBit_succ y k
  rw [h1, h2, e]

theorem step_testBit (y k : Nat) :
    (step y).testBit (k + 1) = rule (y.testBit k) (y.testBit (k + 1)) (y.testBit (k + 2)) := by
  have h1 : (2 * y).testBit (k + 1) = y.testBit k := by
    have e : (2 * y) / 2 = y := by omega
    have h := Nat.testBit_succ (2 * y) k; rw [e] at h; exact h
  have h2 : (y / 2).testBit (k + 1) = y.testBit (k + 2) := (Nat.testBit_succ y (k + 1)).symm
  unfold step rule
  rw [Nat.testBit_xor, Nat.testBit_or, h1, h2]

theorem B_testBit_zero (t : Nat) : (B (t + 1)).testBit 0 = altCol (t + 1) :=
  force_testBit_zero _ _

theorem B_testBit_succ (t p : Nat) :
    (B (t + 1)).testBit (p + 1) = rule ((B t).testBit p) ((B t).testBit (p + 1))
      ((B t).testBit (p + 2)) := by
  have h : (B (t + 1)).testBit (p + 1) = (step (B t)).testBit (p + 1) := force_testBit_succ _ _ _
  rw [h, step_testBit]

theorem B_testBit_of_lt : ∀ t p, t < p → (B t).testBit p = false
  | 0, 0, h => by omega
  | 0, p + 1, _ => by
      show (1 : Nat).testBit (p + 1) = false
      exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
  | t + 1, 0, h => by omega
  | t + 1, p + 1, h => by
      have h1 : t < p := by omega
      have h2 : t < p + 1 := by omega
      have h3 : t < p + 2 := by omega
      rw [B_testBit_succ]
      have h4 := B_testBit_of_lt t p h1
      have h5 := B_testBit_of_lt t (p + 1) h2
      have h6 := B_testBit_of_lt t (p + 2) h3
      rw [h4, h5, h6]
      rfl
def empty : Nat → Bool := fun _ => false

theorem drv_eq_testBit : forall t p, Rule30Ether.drv altCol empty t p = (B t).testBit p
  | 0, 0 => by decide
  | 0, p + 1 => by
      show empty (p+1) = (B 0).testBit (p+1)
      rw [show (B 0) = 1 from rfl]
      show false = (1:Nat).testBit (p+1)
      rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]
  | t+1, 0 => by show altCol (t+1) = (B (t+1)).testBit 0; exact (B_testBit_zero t).symm
  | t+1, p+1 => by
      show rule (Rule30Ether.drv altCol empty t p) (Rule30Ether.drv altCol empty t (p+1)) (Rule30Ether.drv altCol empty t (p+2)) = (B (t+1)).testBit (p+1)
      rw [drv_eq_testBit t p, drv_eq_testBit t (p+1), drv_eq_testBit t (p+2), B_testBit_succ]
def uEmpty (s : Nat) : Bool := Rule30Ether.drv altCol empty (2*s+1) 1
def ub (s : Nat) : Bool := (B (2*s+1)).testBit 1
theorem uEmpty_eq_ub (s : Nat) : uEmpty s = ub s := drv_eq_testBit (2*s+1) 1

/-! ## Factor complexity -/

def trace (S : Nat) : List Bool := (List.range S).map ub
def pCount (w : List Bool) (n : Nat) : Nat :=
  (List.range (w.length - n + 1)).map (fun i => (w.drop i).take n) |>.eraseDups.length

/-! ## THE STATIONARY TARGET -/

/-- If `p(n+1) > p(n)` for every `n ≥ 1`, then by Morse–Hedlund the sequence is not eventually
periodic. This is the ONE statement that, once proved, cannot be weakened by extending the horizon:
the inequality is strict and the quantifier is universal over `n`.

**Blocked because:** proving it requires showing that the driven dynamics manufactures at least one
right-special factor at every length, which needs a mechanism that works uniformly in `n`. The band
structure (critical width 5, shield-muted boundary) shows the mechanism exists locally but does not
give a uniform proof. This is the wall. -/
theorem stationary_target : ∀ n : Nat, 1 ≤ n → pCount (trace 4000) (n + 1) > pCount (trace 4000) n := by
  sorry

/-! ## THE REVERSE TEST -/

/-- **THE REVERSE TEST.** If the factor complexity is eventually constant, the word collapses to
eventual periodicity and the aperiodicity claim dies. This is the only way the claim can be killed,
and it is stated here so the failure mode is named rather than implicit. -/
theorem reverse_test
    (hn : ∃ n₀ k : Nat, 0 < k ∧ ∀ n, n₀ ≤ n → pCount (trace 4000) n = k) :
    ∃ T P : Nat, 0 < P ∧ ∀ s, T ≤ s → uEmpty (s + P) = uEmpty s := by
  sorry

end Goalpost

/-! ## Axiom audit -/
#print axioms Goalpost.stationary_target
#print axioms Goalpost.reverse_test
#print axioms Goalpost.drv_eq_testBit
