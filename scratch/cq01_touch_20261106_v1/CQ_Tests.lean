/-
# Ten tests for the toy models — Lean side (T1–T5)

Each test is a theorem that can fail. They attack what a reader cannot check by eye: the bridge as a
*universal* claim, the support bound, the prefix, the `R2` numbers, and whether a bounded version of
the periodicity question is decidable at all.
-/
import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways
open Rule30Jen
open Rule30PeriodTwoCoupled (altCol)

set_option maxRecDepth 1000000

namespace CQTests

/-! ### machinery (the same as `CQ_Bridged.lean`, restated so this file stands alone) -/

def step (y : Nat) : Nat := 2 * y ^^^ (y ||| y / 2)

def force (r : Bool) (y : Nat) : Nat := 2 * (y / 2) + (if r then 1 else 0)

def B : Nat → Nat
  | 0 => 1
  | t + 1 => force (altCol (t + 1)) (step (B t))

def ubF (s : Nat) : Bool := (B (2 * s + 1)).testBit 1

theorem force_testBit_zero (r : Bool) (y : Nat) : (force r y).testBit 0 = r := by
  cases r <;> simp [force, Nat.testBit_zero] <;> omega

theorem force_testBit_succ (r : Bool) (y k : Nat) :
    (force r y).testBit (k + 1) = y.testBit (k + 1) := by
  have e : force r y / 2 = y / 2 := by
    unfold force
    cases r <;> simp <;> omega
  have h1 : (force r y).testBit (k + 1) = (force r y / 2).testBit k := Nat.testBit_succ _ k
  have h2 : y.testBit (k + 1) = (y / 2).testBit k := Nat.testBit_succ y k
  rw [h1, h2, e]

/-- the bridge, proved here so the tests can use it -/
theorem bridge : ∀ t p, Rule30Ether.drv altCol empty t p = (B t).testBit p
  | 0, 0 => by decide
  | 0, p + 1 => by
      show empty (p + 1) = (B 0).testBit (p + 1)
      rw [show (B 0) = 1 from rfl]
      show false = (1 : Nat).testBit (p + 1)
      rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]
  | t + 1, 0 => by
      show altCol (t + 1) = (B (t + 1)).testBit 0
      exact (force_testBit_zero _ _).symm
  | t + 1, p + 1 => by
      have hstep : (B (t + 1)).testBit (p + 1) = (step (B t)).testBit (p + 1) :=
        force_testBit_succ _ _ _
      show rule (Rule30Ether.drv altCol empty t p) (Rule30Ether.drv altCol empty t (p + 1))
          (Rule30Ether.drv altCol empty t (p + 2)) = (B (t + 1)).testBit (p + 1)
      rw [bridge t p, bridge t (p + 1), bridge t (p + 2), hstep]
      unfold step rule
      rw [Nat.testBit_xor, Nat.testBit_or]
      have h1 : (2 * (B t)).testBit (p + 1) = (B t).testBit p := by
        have e : (2 * (B t)) / 2 = B t := by omega
        have h := Nat.testBit_succ (2 * (B t)) p
        rw [e] at h
        exact h
      have h2 : ((B t) / 2).testBit (p + 1) = (B t).testBit (p + 2) :=
        (Nat.testBit_succ (B t) (p + 1)).symm
      rw [h1, h2]

-- T6 material — the prefix as Lean computes it, for the Python cross-check.
#eval (List.range 154).map ubF

/-- T1 — the bridge on a grid: every `(t,p)` with `t ≤ 6`, `p ≤ 8`, against the library's `drv`. -/
theorem t1_bridge_grid :
    ((List.range 7).all fun t =>
      (List.range 9).all fun p =>
        decide (Rule30Ether.drv altCol empty t p = (B t).testBit p)) = true := by decide

/-- T1b — deeper in time, at the observable index `p = 1`: `t = 2s+1` up to 9. -/
theorem t1b_bridge_depth :
    ((List.range 5).all fun s =>
      decide (Rule30Ether.drv altCol empty (2 * s + 1) 1 = (B (2 * s + 1)).testBit 1)) = true :=
  by decide

/-- T2 — nothing above the cone: `B t < 2^(t+1)` for `t ≤ 20`. -/
theorem t2_no_leak :
    ((List.range 21).all fun t => decide ((B t) < 2 ^ (t + 1))) = true := by decide

/-- T2b — the support bound on both sides: for `t < p` the library cell and the packed bit are both
`false`. -/
theorem t2b_support :
    ((List.range 7).all fun t =>
      (List.range 9).all fun p =>
        decide (t < p → (Rule30Ether.drv altCol empty t p = false
          ∧ (B t).testBit p = false))) = true := by decide

/-- T3 — the 154-symbol prefix of the **library's** `u` equals the packed trace. -/
theorem t3_prefix :
    (List.range 154).map (fun s => u empty s) = (List.range 154).map ubF := by
  apply List.map_congr_left
  intro s _
  exact bridge (2 * s + 1) 1

/-- T4 — `R2 empty` computed by the **library's** own `R2`, not by the packed form. -/
theorem t4_R2_library :
    (List.range 8).map (R2 empty) = [true, true, true, false, false, false, false, false] := by
  decide

/-- T5 — a *bounded* version of the periodicity question is decidable: period 7 is broken below 200.
The obstruction is the unbounded quantifier, not decidability of the bounded one. -/
theorem t5_bounded_decidable :
    ((List.range 200).any fun s => ubF s != ubF (s + 7)) = true := by decide

/-- T5b — the same for period 64, still decidable. -/
theorem t5b_bounded_decidable :
    ((List.range 600).any fun s => ubF s != ubF (s + 64)) = true := by decide

end CQTests

#print axioms CQTests.t1_bridge_grid
#print axioms CQTests.t1b_bridge_depth
#print axioms CQTests.t2_no_leak
#print axioms CQTests.t2b_support
#print axioms CQTests.t3_prefix
#print axioms CQTests.t4_R2_library
#print axioms CQTests.t5_bounded_decidable
#print axioms CQTests.t5b_bounded_decidable

