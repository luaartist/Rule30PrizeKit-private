import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways
open Rule30Jen
open Rule30PeriodTwoCoupled (altCol)

set_option maxRecDepth 1000000

namespace Build

/-! ## Packed recurrence -/

def step (y : Nat) : Nat := 2 * y ^^^ (y ||| y / 2)
def force (r : Bool) (y : Nat) : Nat := 2 * (y / 2) + (if r then 1 else 0)
def B : Nat → Nat
  | 0 => 1
  | t + 1 => force (altCol (t + 1)) (step (B t))

def empty : Nat → Bool := fun _ => false
def uEmpty (s : Nat) : Bool := Rule30Ether.drv altCol empty (2*s+1) 1
def ub (s : Nat) : Bool := (B (2*s+1)).testBit 1

theorem force_testBit_zero (r : Bool) (y : Nat) : (force r y).testBit 0 = r := by
  cases r <;> simp [force, Nat.testBit_zero] <;> omega

theorem force_testBit_succ (r : Bool) (y k : Nat) :
    (force r y).testBit (k + 1) = y.testBit (k + 1) := by
  have e : force r y / 2 = y / 2 := by unfold force; cases r <;> simp <;> omega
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

theorem B_testBit_of_lt : forall t p, t < p -> (B t).testBit p = false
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
      rw [h4, h5, h6]; rfl

theorem drv_eq_testBit : forall t p, Rule30Ether.drv altCol empty t p = (B t).testBit p
  | 0, 0 => by decide
  | 0, p + 1 => by
      show empty (p+1) = (B 0).testBit (p+1)
      rw [show (B 0) = 1 from rfl]
      show false = (1:Nat).testBit (p+1)
      rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]
  | t+1, 0 => by show altCol (t+1) = (B (t+1)).testBit 0; exact (B_testBit_zero t).symm
  | t+1, p+1 => by
      show rule (Rule30Ether.drv altCol empty t p) (Rule30Ether.drv altCol empty t (p+1))
        (Rule30Ether.drv altCol empty t (p+2)) = (B (t+1)).testBit (p+1)
      rw [drv_eq_testBit t p, drv_eq_testBit t (p+1), drv_eq_testBit t (p+2), B_testBit_succ]

theorem uEmpty_eq_ub (s : Nat) : uEmpty s = ub s := drv_eq_testBit (2*s+1) 1
def trace (S : Nat) : List Bool := (List.range S).map ub
def pCount (w : List Bool) (n : Nat) : Nat :=
  (List.range (w.length - n + 1)).map (fun i => (w.drop i).take n) |>.eraseDups.length

/-! ## BUILD 1: the rho-map counting lemma -/

def rho (T P j : Nat) : Nat := if j < T then j else T + (j - T) % P

theorem rho_lt (T P j : Nat) (hP : 0 < P) : rho T P j < T + P := by
  unfold rho; split
  · omega
  · have hm : (j - T) % P < P := Nat.mod_lt _ hP; omega

/-- BUILD 1: the counting lemma. -/
theorem periodic_bounds_factors (T P : Nat) (hP : 0 < P)
    (h : ∀ s, T ≤ s → ub (s + P) = ub s) (S n : Nat) :
    pCount (trace S) n ≤ P + T := by
  sorry

/-! ## BUILD 2: the Diophantine port -/

theorem uEmpty_dioph :
    ∃ D : Nat → Nat → Prop,
      (∀ t p, D t p ↔ Rule30Ether.drv altCol empty t p) := by
  sorry

theorem uEmpty_poly :
    ∃ poly : Nat → Prop,
      ∀ s, uEmpty s = true ↔ poly s := by
  sorry

/-! ## BUILD 3: the certificate tree -/

structure CertLeaf where
  period : Nat
  onset : Nat
  witness : Nat
  hP : period > 0
  hw : witness ≥ onset
  hne : ub witness ≠ ub (witness + period)

inductive CertTree where
  | leaf : CertLeaf → CertTree
  | node : (P : Nat) → (children : List CertTree) → CertTree

theorem certTree_sound (tree : CertTree)
    (hcov : ∀ T P : Nat, 0 < P →
      ∃ leaf_in_tree : CertLeaf, T ≤ leaf_in_tree.onset ∧ P = leaf_in_tree.period) :
    CQ01Empty := by
  sorry

/-! ## BUILD 4: the reverse test -/

theorem reverse_test
    (hn : ∃ n₀ k : Nat, 0 < k ∧ ∀ n, n₀ ≤ n → pCount (trace 4000) n = k) :
    ∃ T P : Nat, 0 < P ∧ ∀ s, T ≤ s → uEmpty (s + P) = uEmpty s := by
  sorry

/-! ## THE STATIONARY TARGET -/

theorem stationary_target : ∀ n : Nat, 1 ≤ n → pCount (trace 4000) (n + 1) > pCount (trace 4000) n := by
  sorry

end Build

#print axioms Build.periodic_bounds_factors
#print axioms Build.uEmpty_dioph
#print axioms Build.certTree_sound
#print axioms Build.reverse_test
#print axioms Build.stationary_target
