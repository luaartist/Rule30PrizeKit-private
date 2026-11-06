/-
# The packed evaluator, proved about the **library's** `drv`/`u`

`UEmpty.lean` re-declared `rule`, `drv`, `altCol`, `u` because the library had not been built. It is
now built (1.8 s), so this file proves the bridge against `Rule30Ether.drv` itself and transports the
finite certificates to `Rule30PeriodTwoSideways.u empty`. Nothing is redefined except the packed
arithmetic.

Axiom audit is at the end of the file.
-/
import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways
open Rule30Jen
open Rule30PeriodTwoCoupled (altCol)

set_option maxRecDepth 1000000

namespace CQBridge

/-! ## The packed recurrence -/

def step (y : Nat) : Nat := 2 * y ^^^ (y ||| y / 2)

def force (r : Bool) (y : Nat) : Nat := 2 * (y / 2) + (if r then 1 else 0)

/-- The driven half as a packed row; bit `0` is the driver. -/
def B : Nat → Nat
  | 0 => 1
  | t + 1 => force (altCol (t + 1)) (step (B t))

theorem step_testBit (y k : Nat) :
    (step y).testBit (k + 1) = rule (y.testBit k) (y.testBit (k + 1))
      (y.testBit (k + 2)) := by
  have h1 : (2 * y).testBit (k + 1) = y.testBit k := by
    have e : (2 * y) / 2 = y := by omega
    have h := Nat.testBit_succ (2 * y) k
    rw [e] at h
    exact h
  have h2 : (y / 2).testBit (k + 1) = y.testBit (k + 2) := (Nat.testBit_succ y (k + 1)).symm
  unfold step
  rw [Nat.testBit_xor, Nat.testBit_or, h1, h2]
  unfold rule
  cases y.testBit k <;> cases y.testBit (k + 1) <;> cases y.testBit (k + 2) <;> rfl

theorem force_testBit_succ (r : Bool) (y k : Nat) :
    (force r y).testBit (k + 1) = y.testBit (k + 1) := by
  have e : force r y / 2 = y / 2 := by
    unfold force
    cases r <;> simp <;> omega
  have h1 : (force r y).testBit (k + 1) = (force r y / 2).testBit k := Nat.testBit_succ _ k
  have h2 : y.testBit (k + 1) = (y / 2).testBit k := Nat.testBit_succ y k
  rw [h1, h2, e]

theorem force_testBit_zero (r : Bool) (y : Nat) : (force r y).testBit 0 = r := by
  cases r <;> simp [force, Nat.testBit_zero] <;> omega

theorem B_testBit_zero (t : Nat) : (B (t + 1)).testBit 0 = altCol (t + 1) :=
  force_testBit_zero _ _

theorem B_testBit_succ (t p : Nat) :
    (B (t + 1)).testBit (p + 1) = rule ((B t).testBit p) ((B t).testBit (p + 1))
      ((B t).testBit (p + 2)) := by
  have h : (B (t + 1)).testBit (p + 1) = (step (B t)).testBit (p + 1) :=
    force_testBit_succ _ _ _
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
      rw [B_testBit_of_lt t p h1, B_testBit_of_lt t (p + 1) h2, B_testBit_of_lt t (p + 2) h3]
      rfl

/-! ## The bridge, against `Rule30Ether.drv` -/

theorem drv_eq_testBit : ∀ t p, Rule30Ether.drv altCol empty t p = (B t).testBit p
  | 0, 0 => by decide
  | 0, p + 1 => by
      show empty (p + 1) = (B 0).testBit (p + 1)
      rw [show (B 0) = 1 from rfl]
      show false = (1 : Nat).testBit (p + 1)
      rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]
  | t + 1, 0 => by
      show altCol (t + 1) = (B (t + 1)).testBit 0
      exact (B_testBit_zero t).symm
  | t + 1, p + 1 => by
      show rule (Rule30Ether.drv altCol empty t p)
          (Rule30Ether.drv altCol empty t (p + 1))
          (Rule30Ether.drv altCol empty t (p + 2)) = (B (t + 1)).testBit (p + 1)
      rw [drv_eq_testBit t p, drv_eq_testBit t (p + 1), drv_eq_testBit t (p + 2),
          B_testBit_succ]

/-- The library's own object, computed by the packed recurrence. -/
theorem u_eq (s : Nat) : u empty s = (B (2 * s + 1)).testBit 1 := drv_eq_testBit (2 * s + 1) 1

def ub (s : Nat) : Bool := (B (2 * s + 1)).testBit 1

theorem u_eq_ub (s : Nat) : u empty s = ub s := u_eq s

/-! ## The finite certificates, now about the library's `u empty` -/

theorem u_146 : u empty 146 = true := by rw [u_eq_ub]; decide
theorem u_151 : u empty 151 = true := by rw [u_eq_ub]; decide
theorem u_153 : u empty 153 = false := by rw [u_eq_ub]; decide
theorem u_154 : u empty 154 = true := by rw [u_eq_ub]; decide
theorem u_157 : u empty 157 = true := by rw [u_eq_ub]; decide

/-- The 154-symbol prefix of the library object equals the packed trace. -/
theorem u_prefix_154 :
    (List.range 154).map (fun s => u empty s) = (List.range 154).map ub := by
  apply List.map_congr_left
  intro s _
  exact u_eq_ub s

/-- Periods `1..64`, checked against the first 401 symbols of the packed trace. -/
def periodCheck (Pmax Smax : Nat) : Bool :=
  (List.range Pmax).all fun i =>
    (List.range (Smax - i)).any fun s => decide (ub s ≠ ub (s + (i + 1)))

theorem periodCheck_true : periodCheck 64 401 = true := by decide

/-- Every period `P ≤ 64` is broken at some `s` with `s + P ≤ 401`, **for `u empty`**. -/
theorem no_small_period_CQ {P : Nat} (hP : 1 ≤ P) (hP64 : P ≤ 64) :
    ∃ s : Nat, s + P ≤ 401 ∧ u empty s ≠ u empty (s + P) := by
  have hw := List.all_eq_true.1 periodCheck_true (P - 1) (List.mem_range.2 (by omega))
  obtain ⟨s, hs, hne⟩ := List.any_eq_true.1 hw
  rw [List.mem_range] at hs
  have e : P - 1 + 1 = P := by omega
  refine ⟨s, by omega, ?_⟩
  rw [u_eq_ub, u_eq_ub, ← e]
  exact of_decide_eq_true hne

/-! ## The frontier with the transient explicit (the quantifier `no_small_period` omits) -/

/-- The last index below `S` at which `ub` breaks period `P`; `0` if there is none. -/
def lastMismatch (P S : Nat) : Nat :=
  (List.range (S - P)).foldl (fun acc s => if ub s != ub (s + P) then s else acc) 0

/-- Checked for every `P ≤ 64`: `lastMismatch P 500` really is a break of period `P`. -/
theorem lastMismatch_check :
    ((List.range 64).all fun i =>
      decide (ub (lastMismatch (i + 1) 500)
        ≠ ub (lastMismatch (i + 1) 500 + (i + 1)))) = true := by
  decide

/-- **No period-`P` tail from any onset `T` at or below the last observed break.** This is the
statement with the transient quantified, which `no_small_period` does not give: there the onset is
implicitly `0`. -/
theorem refutes_transients {P T : Nat} (hP : 1 ≤ P) (hP64 : P ≤ 64)
    (hT : T ≤ lastMismatch P 500) : ¬ ∀ s, T ≤ s → ub s = ub (s + P) := by
  intro h
  have hc := List.all_eq_true.1 lastMismatch_check (P - 1) (List.mem_range.2 (by omega))
  have e : P - 1 + 1 = P := by omega
  rw [e] at hc
  have hne : ub (lastMismatch P 500) ≠ ub (lastMismatch P 500 + P) := of_decide_eq_true hc
  exact hne (h _ hT)

/-- The same, about `u empty`. -/
theorem refutes_transients_CQ {P T : Nat} (hP : 1 ≤ P) (hP64 : P ≤ 64)
    (hT : T ≤ lastMismatch P 500) : ¬ ∀ s, T ≤ s → u empty s = u empty (s + P) := by
  intro h
  refine refutes_transients hP hP64 hT ?_
  intro s hs
  have := h s hs
  rwa [u_eq_ub, u_eq_ub] at this

end CQBridge

/-! ## Axiom audit -/
#print axioms CQBridge.drv_eq_testBit
#print axioms CQBridge.u_eq
#print axioms CQBridge.u_146
#print axioms CQBridge.u_157
#print axioms CQBridge.u_prefix_154
#print axioms CQBridge.periodCheck_true
#print axioms CQBridge.no_small_period_CQ
#print axioms CQBridge.lastMismatch_check
#print axioms CQBridge.refutes_transients
#print axioms CQBridge.refutes_transients_CQ

