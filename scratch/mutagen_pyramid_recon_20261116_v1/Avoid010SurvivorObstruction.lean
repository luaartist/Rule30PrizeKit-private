import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
Avoid010SurvivorObstruction — Lean 4.35.0 formalization of eventual `010`-avoidance
structural obstructions, counterexamples, and the explicit `survivorDriver` / `Psi` /
`CQ01Empty` bridge for Rule 30 sideways reconstruction (`recon`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`,
zero custom `axiom`, and zero `Classical.choice`.
-/

namespace MutagenPyramidRecon

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-- Row `t + 1` exhibits `010` at depths `K + 1, K + 2, K + 3`. -/
def Occurs010AtRow (a : Nat → Bool) (t K : Nat) : Prop :=
  recon a (K + 1) (t + 1) = false ∧
  recon a (K + 2) (t + 1) = true ∧
  recon a (K + 3) (t + 1) = false

/-- Driver `a` avoids `010` on row 1 (`t = 0`) from depth offset `N` onward. -/
def Avoids010From (a : Nat → Bool) (N : Nat) : Prop :=
  ∀ K : Nat, N ≤ K → ¬ Occurs010AtRow a 0 K

/-! ## Helper facts for Theorem 1 (const-true refutation + single-pulse counterexample) -/

/-- Exact closed form for the all-true driver `a := fun _ => true`:
    `recon (fun _ => true) k t = decide (k % 2 = 1)` for all `k, t : Nat`. -/
theorem const_true_recon_eq :
    ∀ k t : Nat, recon (fun _ => true) k t = decide (k % 2 = 1) := by
  have pairEq : ∀ k : Nat,
      (∀ t : Nat, recon (fun _ => true) k t = decide (k % 2 = 1)) ∧
      (∀ t : Nat, recon (fun _ => true) (k + 1) t = decide ((k + 1) % 2 = 1)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k ih =>
      refine ⟨ih.2, fun t => ?_⟩
      rw [recon_two, ih.2 (t + 1), ih.2 t, ih.1 t]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have hk1 : (k + 1) % 2 = 1 := by omega
        have hk2 : (k + 2) % 2 = 0 := by omega
        simp [hk, hk1, hk2]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        have hk2 : (k + 2) % 2 = 1 := by omega
        simp [hk, hk1, hk2]
  exact fun k t => (pairEq k).1 t

/-- The constant-`true` driver does NOT satisfy `Avoids010From`: it hits `010` at every odd `K`. -/
theorem const_true_hits_010 (m : Nat) :
    Occurs010AtRow (fun _ => true) 0 (2 * m + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [const_true_recon_eq]
  · simp [show (2 * m + 1 + 1) % 2 = 0 by omega]
  · simp [show (2 * m + 1 + 2) % 2 = 1 by omega]
  · simp [show (2 * m + 1 + 3) % 2 = 0 by omega]

theorem const_true_not_avoids010 (N : Nat) :
    ¬ Avoids010From (fun _ => true) N := by
  intro h
  exact h (2 * N + 1) (by omega) (const_true_hits_010 N)

/-- If a driver is `false` for all times `t ≥ 2`, then `recon` is `false` at all rows `t ≥ 2`. -/
theorem recon_tail_false_of_driver_ge_two {a : Nat → Bool}
    (ha : ∀ t : Nat, 2 ≤ t → a t = false) :
    ∀ k t : Nat, 2 ≤ t → recon a k t = false := by
  have pairZero : ∀ k : Nat,
      (∀ t : Nat, 2 ≤ t → recon a k t = false) ∧
      (∀ t : Nat, 2 ≤ t → recon a (k + 1) t = false) := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun _ _ => rfl, fun t ht => ha t ht⟩
    | succ k ih =>
      refine ⟨ih.2, fun t ht => ?_⟩
      rw [recon_two, ih.2 (t + 1) (by omega), ih.2 t ht, ih.1 t ht]
      rfl
  exact fun k t ht => (pairZero k).1 t ht

/-- Minimal single-pulse driver `a t := decide (t = 1)`: every row-1 entry `recon a (k + 1) 1`
    is `true`, so row 1 is constant `true` and avoids `010` from `0` while failing to vanish. -/
theorem single_pulse_t1_row1_all_true :
    ∀ k : Nat, recon (fun t => decide (t = 1)) (k + 1) 1 = true := by
  have hge2 : ∀ k t : Nat, 2 ≤ t → recon (fun t => decide (t = 1)) k t = false :=
    recon_tail_false_of_driver_ge_two (fun t ht => decide_eq_false (by omega))
  have pairTrue : ∀ k : Nat,
      recon (fun t => decide (t = 1)) (k + 1) 1 = true ∧
      recon (fun t => decide (t = 1)) (k + 2) 1 = true := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      rw [recon_two, hge2 1 2 (Nat.le_refl 2)]
      rfl
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [recon_two, hge2 (k + 2) 2 (Nat.le_refl 2), ih.2, ih.1]
      rfl
  exact fun k => (pairTrue k).1

theorem single_pulse_t1_avoids010 :
    Avoids010From (fun t => decide (t = 1)) 0 := by
  intro K _ hocc
  have htrue := single_pulse_t1_row1_all_true K
  rw [hocc.1] at htrue
  exact Bool.noConfusion htrue

/-! ## The 5 Requested Theorems -/

/-- **Theorem 1**:
    1. `fun _ => true` does NOT avoid `010` from any `N` (`const_true_not_avoids010`, oscillating
       as `decide (k % 2 = 1)` and hitting `010` at every odd `K`);
    2. The explicit minimal counterexample `a := fun t => decide (t = 1)` satisfies
       `Avoids010From a 0` while `recon a 1 1 = true` (in fact `∀ k, recon a (k + 1) 1 = true`),
       proving `Avoids010From` alone without a row-0 zero tail does NOT force row 1 to vanish. -/
theorem avoids010From_const_true_counterexample :
    (∀ N : Nat, ¬ Avoids010From (fun _ => true) N) ∧
    (∃ a : Nat → Bool, Avoids010From a 0 ∧ recon a 1 1 = true ∧
      ∀ k : Nat, recon a (k + 1) 1 = true) :=
  ⟨const_true_not_avoids010,
   ⟨fun t => decide (t = 1), single_pulse_t1_avoids010, rfl, single_pulse_t1_row1_all_true⟩⟩

/-- **Theorem 2**: Under `Avoids010From a N`, any `01` transition at `K ≥ N` on row 1 forces
    the next cell `recon a (K + 3) 1` to be `true` (forming `011`). -/
theorem avoid010From_forces_double_one (a : Nat → Bool) (N K : Nat)
    (havoid : Avoids010From a N) (hK : N ≤ K)
    (h0 : recon a (K + 1) 1 = false)
    (h1 : recon a (K + 2) 1 = true) :
    recon a (K + 3) 1 = true := by
  cases h2 : recon a (K + 3) 1
  · exact False.elim (havoid K hK ⟨h0, h1, h2⟩)
  · rfl

/-- **Theorem 3**: Three consecutive `false` cells on row `t` at depths `k, k + 1, k + 2`
    force `recon a (k + 1) (t + 1) = false`. -/
theorem zero_row_step_forces_next_row_false (a : Nat → Bool) (k t : Nat)
    (h0 : recon a k t = false)
    (h1 : recon a (k + 1) t = false)
    (h2 : recon a (k + 2) t = false) :
    recon a (k + 1) (t + 1) = false := by
  have hr := recon_two a k t
  rw [h0, h1, h2] at hr
  cases hval : recon a (k + 1) (t + 1)
  · rfl
  · rw [hval] at hr
    cases hr

/-- **Theorem 4**: A row-0 zero tail `∀ k, W ≤ k → recon a k 0 = false` (`1 ≤ W`) propagates
    diagonally outward across all rows `t`: `∀ k, W + t ≤ k → recon a k t = false`. -/
theorem zero_row0_tail_propagates_to_all_rows (a : Nat → Bool) (W : Nat) (hW : 1 ≤ W)
    (hfin : ∀ k : Nat, W ≤ k → recon a k 0 = false) :
    ∀ t k : Nat, W + t ≤ k → recon a k t = false := by
  intro t
  induction t with
  | zero =>
    intro k hk
    exact hfin k (by omega)
  | succ t ih =>
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j : Nat, k = j + 1 := ⟨k - 1, by omega⟩
    exact zero_row_step_forces_next_row_false a j t
      (ih j (by omega))
      (ih (j + 1) (by omega))
      (ih (j + 2) (by omega))

/-- Boolean core of the 3-step `010` forcing identity. -/
private theorem bool_010_forces_black (a b c d e : Bool)
    (h0 : xor c (b || a) = false)
    (h1 : xor d (c || b) = true)
    (h2 : xor e (d || c) = false) :
    e = true := by
  revert h0 h1 h2
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem xor_cancel_right (x y : Bool) : xor (xor x y) y = x := by
  cases x <;> cases y <;> rfl

/-- `Occurs010AtRow a t K` forces row `t` at depth `K + 4` to be black (`true`). -/
theorem occurs010AtRow_forces_black (a : Nat → Bool) (t K : Nat)
    (hocc : Occurs010AtRow a t K) :
    recon a (K + 4) t = true := by
  obtain ⟨h0, h1, h2⟩ := hocc
  have e0 : recon a (K + 1) (t + 1) =
      xor (recon a (K + 2) t) (recon a (K + 1) t || recon a K t) := by
    rw [recon_two a K t, xor_cancel_right]
  have e1 : recon a (K + 2) (t + 1) =
      xor (recon a (K + 3) t) (recon a (K + 2) t || recon a (K + 1) t) := by
    rw [recon_two a (K + 1) t, xor_cancel_right]
  have e2 : recon a (K + 3) (t + 1) =
      xor (recon a (K + 4) t) (recon a (K + 3) t || recon a (K + 2) t) := by
    rw [recon_two a (K + 2) t, xor_cancel_right]
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  exact bool_010_forces_black _ _ _ _ _ h0 h1 h2

/-- **Theorem 5**: A row-0 zero tail `∀ k, W ≤ k → recon a k 0 = false` (`1 ≤ W`) cannot coexist
    with any `010` occurrence at row `t + 1` with `W + t ≤ K + 4` (in particular with unbounded
    `010` at any fixed row `t`). -/
theorem unbounded010_at_any_row_refutes_finSupp (a : Nat → Bool) (W : Nat) (hW : 1 ≤ W)
    (hfin : ∀ k : Nat, W ≤ k → recon a k 0 = false)
    (h010 : ∃ t K : Nat, W + t ≤ K + 4 ∧ Occurs010AtRow a t K) :
    False := by
  obtain ⟨t, K, hbound, hocc⟩ := h010
  have hblack : recon a (K + 4) t = true := occurs010AtRow_forces_black a t K hocc
  have hwhite : recon a (K + 4) t = false :=
    zero_row0_tail_propagates_to_all_rows a W hW hfin t (K + 4) hbound
  rw [hwhite] at hblack
  exact Bool.noConfusion hblack

/-- Fixed-row unbounded `010` corollary of Theorem 5. -/
theorem unbounded010_fixed_row_refutes_finSupp (a : Nat → Bool) (W t : Nat) (hW : 1 ≤ W)
    (hfin : ∀ k : Nat, W ≤ k → recon a k 0 = false)
    (hocc : ∀ N : Nat, ∃ K : Nat, N ≤ K ∧ Occurs010AtRow a t K) :
    False := by
  obtain ⟨K, hK, ho⟩ := hocc (W + t)
  exact unbounded010_at_any_row_refutes_finSupp a W hW hfin ⟨t, K, by omega, ho⟩

/-- **`W = 1` corollary**: when every depth `k ≥ 1` of row 0 is `false`, every cell `recon a k t`
    is `false` for all `k, t : Nat`, and hence `∀ t : Nat, a t = false`. -/
theorem finSupp_W1_forces_driver_false (a : Nat → Bool)
    (hfin : ∀ k : Nat, 1 ≤ k → recon a k 0 = false) :
    ∀ t : Nat, a t = false := by
  have hall : ∀ t k : Nat, recon a k t = false := by
    intro t
    induction t with
    | zero =>
      intro k
      cases k with
      | zero => rfl
      | succ k => exact hfin (k + 1) (by omega)
    | succ t ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k =>
        exact zero_row_step_forces_next_row_false a k t (ih k) (ih (k + 1)) (ih (k + 2))
  intro t
  exact hall t 1

/-! ## Separating Property Theorems (Row-0 `FinSupp` vs Single-Pulse `t = 1` Counterexample) -/

/-- **Separating Property 1**: Exact mod-3 periodicity on row 0 of the single-pulse
    counterexample `a t := decide (t = 1)`: `0, 0, 1, 0, 0, 1, ...`. -/
theorem single_pulse_t1_row0_mod3 (m : Nat) :
    let a : Nat → Bool := fun t => decide (t = 1)
    recon a (3 * m) 0 = false ∧
    recon a (3 * m + 1) 0 = false ∧
    recon a (3 * m + 2) 0 = true := by
  intro a
  have hr1 : ∀ k : Nat, recon a (k + 1) 1 = true := single_pulse_t1_row1_all_true
  induction m with
  | zero =>
    refine ⟨rfl, rfl, ?_⟩
    show recon a 2 0 = true
    rw [recon_two, hr1 0]
    rfl
  | succ m ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    have s0 : recon a (3 * (m + 1)) 0 = false := by
      have hidx : 3 * (m + 1) = (3 * m + 1) + 2 := by omega
      rw [hidx, recon_two, show 3 * m + 1 + 1 = (3 * m + 1) + 1 by omega, hr1 (3 * m + 1),
          ih2, ih1]
      rfl
    have s1 : recon a (3 * (m + 1) + 1) 0 = false := by
      have hidx : 3 * (m + 1) + 1 = (3 * m + 2) + 2 := by omega
      rw [hidx, recon_two, show 3 * m + 2 + 1 = 3 * (m + 1) by omega,
          show 3 * (m + 1) = (3 * m + 2) + 1 by omega, hr1 (3 * m + 2),
          show (3 * m + 2) + 1 = 3 * (m + 1) by omega, s0, ih2]
      rfl
    have s2 : recon a (3 * (m + 1) + 2) 0 = true := by
      have hidx : 3 * (m + 1) + 2 = (3 * (m + 1)) + 2 := by omega
      rw [hidx, recon_two, hr1 (3 * (m + 1)), s1, s0]
      rfl
    exact ⟨s0, s1, s2⟩

/-- **Separating Property 2**: The single-pulse driver `a t := decide (t = 1)` violates row-0
    finite support (`∀ W, ∃ k ≥ W, recon a k 0 = true`). -/
theorem single_pulse_t1_not_finSupp_row0 :
    ∀ W : Nat, ∃ k : Nat, W ≤ k ∧ recon (fun t => decide (t = 1)) k 0 = true := by
  intro W
  exact ⟨3 * W + 2, by omega, (single_pulse_t1_row0_mod3 W).2.2⟩

/-- **Separating Property 3**: Under row-0 finite support `∀ k, W ≤ k → recon a k 0 = false`
    (`1 ≤ W`), the diagonal zero tail gives `∀ t, recon a (W + t + 1) (t + 1) = false` (note
    that fixed-depth `recon a (W + 1) (t + 1) = false` fails in general once the `1,1` edge
    moves outward, e.g. at `W = 2, t = 1`), and refutes any eventually-`true` tail on row 1. -/
theorem finSupp_row0_excludes_eventually_true_row1 (a : Nat → Bool) (W : Nat) (hW : 1 ≤ W)
    (hfin : ∀ k : Nat, W ≤ k → recon a k 0 = false) :
    (∀ t : Nat, recon a (W + t + 1) (t + 1) = false) ∧
    ¬ (∃ K0 : Nat, ∀ k : Nat, K0 ≤ k → recon a k 1 = true) := by
  have hdiag : ∀ t : Nat, recon a (W + t + 1) (t + 1) = false := by
    intro t
    exact zero_row0_tail_propagates_to_all_rows a W hW hfin (t + 1) (W + t + 1) (by omega)
  refine ⟨hdiag, ?_⟩
  rintro ⟨K0, hK0⟩
  let k : Nat := max K0 (W + 1)
  have hfalse : recon a k 1 = false :=
    zero_row0_tail_propagates_to_all_rows a W hW hfin 1 k (by omega)
  have htrue : recon a k 1 = true := hK0 k (Nat.le_max_left K0 (W + 1))
  rw [hfalse] at htrue
  exact Bool.noConfusion htrue

/-- Concrete counterexample showing `recon a (W + 1) (t + 1) = false` at fixed depth `W + 1`
    does NOT hold for all `t` (`W = 2`, `t = 1`, with row 0 = `[0, 1, 0, 0, ...]`, i.e.
    `L k := decide (k = 1)` and `a t := zrow L t 1`, giving `∀ k ≥ 2, recon a k 0 = false`
    yet `recon a (2 + 1) (1 + 1) = true`). -/
theorem finSupp_row0_fixed_W1_counterexample :
    ∃ a : Nat → Bool,
      (∀ k : Nat, 2 ≤ k → recon a k 0 = false) ∧ recon a 3 2 = true := by
  let L : Nat → Bool := fun k => decide (k = 1)
  let a : Nat → Bool := fun t => zrow L t 1
  refine ⟨a, ?_, ?_⟩
  · intro k hk
    rw [← history_eq_recon L k 0]
    rw [zrow_zero_of_pos L (by omega)]
    exact decide_eq_false (by omega)
  · rw [← history_eq_recon L 3 2]
    decide

/-- **Separating Property 4a (Outer Frontier)**: If `1 ≤ W`, `recon a (W - 1) 0 = true` is the
    last black cell on row 0, and `∀ k, W ≤ k → recon a k 0 = false`, then every row `t` has
    `recon a (W - 1 + t) t = true`. -/
theorem frontier_true_of_last_row0_true (a : Nat → Bool) (W : Nat) (hW : 1 ≤ W)
    (hlast : recon a (W - 1) 0 = true)
    (hfin : ∀ k : Nat, W ≤ k → recon a k 0 = false) :
    ∀ t : Nat, recon a (W - 1 + t) t = true := by
  intro t
  induction t with
  | zero => simpa using hlast
  | succ t ih =>
    have hW1 : recon a (W + t) t = false :=
      zero_row0_tail_propagates_to_all_rows a W hW hfin t (W + t) (by omega)
    have hW2 : recon a (W + t + 1) t = false :=
      zero_row0_tail_propagates_to_all_rows a W hW hfin t (W + t + 1) (by omega)
    have hr := recon_two a (W - 1 + t) t
    have hk2 : (W - 1 + t) + 2 = W + t + 1 := by omega
    have hk1 : (W - 1 + t) + 1 = W + t := by omega
    have hknext : W - 1 + (t + 1) = W + t := by omega
    rw [hk2, hk1, hW2, hW1, ih] at hr
    rw [hknext]
    cases hval : recon a (W + t) (t + 1)
    · rw [hval] at hr
      cases hr
    · rfl

/-- **Separating Property 4b (Subfrontier)**: Under the same hypotheses, every row `t + 1` also
    has `recon a (W - 1 + t) (t + 1) = true` (so every row `t + 1` ends with `1, 1, 0, 0, ...`). -/
theorem subfrontier_true_of_last_row0_true (a : Nat → Bool) (W : Nat) (hW : 1 ≤ W)
    (hlast : recon a (W - 1) 0 = true)
    (hfin : ∀ k : Nat, W ≤ k → recon a k 0 = false) :
    ∀ t : Nat, recon a (W - 1 + t) (t + 1) = true := by
  have hW2 : 2 ≤ W := by
    by_cases h1 : W = 1
    · subst h1
      have hf : recon a 0 0 = false := rfl
      rw [hf] at hlast
      exact False.elim (Bool.noConfusion hlast)
    · omega
  intro t
  have hfront := frontier_true_of_last_row0_true a W hW hlast hfin t
  have hzero : recon a (W + t) t = false :=
    zero_row0_tail_propagates_to_all_rows a W hW hfin t (W + t) (by omega)
  have hr := recon_two a (W - 2 + t) t
  have hk2 : (W - 2 + t) + 2 = W + t := by omega
  have hk1 : (W - 2 + t) + 1 = W - 1 + t := by omega
  rw [hk2, hk1, hzero, hfront] at hr
  cases hval : recon a (W - 1 + t) (t + 1)
  · rw [hval] at hr
    cases hr
  · rfl

/-! ## Axiom Audit -/

#print axioms const_true_recon_eq
#print axioms const_true_hits_010
#print axioms const_true_not_avoids010
#print axioms recon_tail_false_of_driver_ge_two
#print axioms single_pulse_t1_row1_all_true
#print axioms single_pulse_t1_avoids010
#print axioms avoids010From_const_true_counterexample
#print axioms avoid010From_forces_double_one
#print axioms zero_row_step_forces_next_row_false
#print axioms zero_row0_tail_propagates_to_all_rows
#print axioms occurs010AtRow_forces_black
#print axioms unbounded010_at_any_row_refutes_finSupp
#print axioms unbounded010_fixed_row_refutes_finSupp
#print axioms finSupp_W1_forces_driver_false
#print axioms single_pulse_t1_row0_mod3
#print axioms single_pulse_t1_not_finSupp_row0
#print axioms finSupp_row0_excludes_eventually_true_row1
#print axioms finSupp_row0_fixed_W1_counterexample
#print axioms frontier_true_of_last_row0_true
#print axioms subfrontier_true_of_last_row0_true

/-! ## Survivor-Specific Connection (`survivorDriver`, `Psi`, `lam_driver_eq_psi`, `CQ01Empty`) -/

/-- Any row-0 finite-support driver (`1 ≤ W`) automatically satisfies `Avoids010From a W`
    because `zero_row0_tail_propagates_to_all_rows` forces `recon a (K + 2) 1 = false` for
    all `K ≥ W`. Hence generic `(∀ k, W ≤ k → recon a k 0 = false) ∧ Avoids010From a N`
    holds for EVERY finite-support configuration (not just the all-zero driver), proving
    that any contradiction with finite support must invoke an additional survivor property. -/
theorem finSupp_row0_implies_avoids010From (a : Nat → Bool) (W : Nat) (hW : 1 ≤ W)
    (hfin : ∀ k : Nat, W ≤ k → recon a k 0 = false) :
    Avoids010From a W := by
  intro K hK hocc
  have hmid : recon a (K + 2) 1 = false :=
    zero_row0_tail_propagates_to_all_rows a W hW hfin 1 (K + 2) (by omega)
  rw [hocc.2.1] at hmid
  exact Bool.noConfusion hmid

/-- The survivor's reconstruction driver: column `1` of `Psi empty`, across time. -/
abbrev survivorDriver : Nat → Bool := fun t => zrow (Psi empty) t 1

/-- Reconstruction from column `1` of `Psi R` recovers `Psi R` at row `0` for all `k ≥ 1`. -/
theorem lam_driver_eq_psi (R : Nat → Bool) :
    ∀ k : Nat, 1 ≤ k → recon (fun t => zrow (Psi R) t 1) k 0 = Psi R k := by
  intro k hk
  have hreal := (realization (fun t => zrow (Psi R) t 1)).2 (Psi R) (fun _ => rfl)
  change lam (fun t => zrow (Psi R) t 1) k = Psi R k
  rw [← hreal]
  exact zrow_zero_of_pos (Psi R) hk

/-- Every even index of `survivorDriver` is `true` (unconditional). -/
theorem survivorDriver_self_even (s : Nat) : survivorDriver (2 * s) = true := by
  show zrow (Psi empty) (2 * s) 1 = true
  rw [Psi_col]
  exact alt_even _ s

/-- Odd indices of `survivorDriver` equal `!(u empty s)`. -/
theorem survivorDriver_odd (s : Nat) : survivorDriver (2 * s + 1) = !(u empty s) := by
  show zrow (Psi empty) (2 * s + 1) 1 = !(u empty s)
  rw [Psi_col]
  exact alt_odd _ s

/-- Unconditional rigidity: `survivorDriver` has no two consecutive `false` cells. -/
theorem survivorDriver_no_two_false (t : Nat) :
    ¬ (survivorDriver t = false ∧ survivorDriver (t + 1) = false) := by
  rintro ⟨h0, h1⟩
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have ht : t = 2 * (t / 2) := by omega
    rw [ht, survivorDriver_self_even] at h0
    exact Bool.noConfusion h0
  · have ht : t + 1 = 2 * ((t + 1) / 2) := by omega
    rw [ht, survivorDriver_self_even] at h1
    exact Bool.noConfusion h1

/-- The `W = 1` (all-zero) finite-support case is unconditionally excluded for `survivorDriver`. -/
theorem survivorDriver_not_finSupp_W1 :
    ¬ (∀ k : Nat, 1 ≤ k → recon survivorDriver k 0 = false) := by
  intro hfin
  have hfalse : survivorDriver 0 = false :=
    finSupp_W1_forces_driver_false survivorDriver hfin 0
  have htrue : survivorDriver 0 = true := survivorDriver_self_even 0
  rw [hfalse] at htrue
  exact Bool.noConfusion htrue

/-- Helper: under `FinSupp (Psi empty)`, convert `FinSupp` cutoff to row-0 `recon` cutoff. -/
private theorem survivor_row0_tail_of_finSupp {W0 : Nat}
    (hW0 : ∀ k : Nat, W0 < k → Psi empty k = false) :
    ∀ k : Nat, W0 + 1 ≤ k → recon survivorDriver k 0 = false := by
  intro k hk
  rw [lam_driver_eq_psi empty k (by omega)]
  exact hW0 k (by omega)

/-- **Additional Hypothesis 1 (`SurvivorMultiRow010Hypothesis`)**:
    For every candidate cutoff `W ≥ 1`, there exists some row `t` and depth `K` in the
    causal cone `W + t ≤ K + 4` exhibiting `010`. -/
def SurvivorMultiRow010Hypothesis : Prop :=
  ∀ W : Nat, 1 ≤ W → ∃ t K : Nat, W + t ≤ K + 4 ∧ Occurs010AtRow survivorDriver t K

theorem cq01Empty_of_survivorMultiRow010 (h : SurvivorMultiRow010Hypothesis) :
    CQ01Empty := by
  unfold CQ01Empty
  rintro ⟨W0, hW0⟩
  have htail := survivor_row0_tail_of_finSupp hW0
  exact unbounded010_at_any_row_refutes_finSupp survivorDriver (W0 + 1) (by omega) htail
    (h (W0 + 1) (by omega))

theorem cq01Empty_of_survivorRow1Unbounded010
    (h : ∀ N : Nat, ∃ K : Nat, N ≤ K ∧ Occurs010AtRow survivorDriver 0 K) :
    CQ01Empty := by
  refine cq01Empty_of_survivorMultiRow010 (fun W _ => ?_)
  obtain ⟨K, hK, hocc⟩ := h W
  exact ⟨0, K, by omega, hocc⟩

/-- **Additional Hypothesis 2 (`SurvivorBeyondFrontierBlackHypothesis`)**:
    For every candidate row-0 cutoff `W ≥ 1`, some cell `(k, t)` at or beyond the moving
    zero frontier `W + t ≤ k` is black (`true`). -/
def SurvivorBeyondFrontierBlackHypothesis : Prop :=
  ∀ W : Nat, 1 ≤ W → ∃ t k : Nat, W + t ≤ k ∧ recon survivorDriver k t = true

theorem cq01Empty_of_survivorBeyondFrontierBlack
    (h : SurvivorBeyondFrontierBlackHypothesis) : CQ01Empty := by
  unfold CQ01Empty
  rintro ⟨W0, hW0⟩
  have htail := survivor_row0_tail_of_finSupp hW0
  obtain ⟨t, k, hle, hblack⟩ := h (W0 + 1) (by omega)
  have hwhite : recon survivorDriver k t = false :=
    zero_row0_tail_propagates_to_all_rows survivorDriver (W0 + 1) (by omega) htail t k hle
  rw [hwhite] at hblack
  exact Bool.noConfusion hblack

/-- Computable witness for the largest index `≤ n` where `f` is `true` (zero `Classical.choice`). -/
private def lastTrueIdx (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => match f (n + 1) with | true => n + 1 | false => lastTrueIdx f n

private theorem lastTrueIdx_le (f : Nat → Bool) (n : Nat) : lastTrueIdx f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold lastTrueIdx
    cases f (n + 1) with
    | false => exact Nat.le_succ_of_le ih
    | true => exact Nat.le_refl (n + 1)

private theorem lastTrueIdx_eq_true (f : Nat → Bool) :
    ∀ n j : Nat, j ≤ n → f j = true → f (lastTrueIdx f n) = true
  | 0, j, hj, hfj => by
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    exact hfj
  | n + 1, j, hj, hfj => by
    unfold lastTrueIdx
    cases htop : f (n + 1) with
    | true => exact htop
    | false =>
      rcases Nat.lt_or_eq_of_le hj with hjlt | rfl
      · exact lastTrueIdx_eq_true f n j (Nat.lt_succ_iff.mp hjlt) hfj
      · rw [htop] at hfj; exact Bool.noConfusion hfj

private theorem lastTrueIdx_tail_false (f : Nat → Bool) :
    ∀ n k : Nat, lastTrueIdx f n < k → k ≤ n → f k = false
  | 0, k, h1, h2 => by omega
  | n + 1, k, h1, h2 => by
    unfold lastTrueIdx at h1
    cases htop : f (n + 1) with
    | true =>
      rw [htop] at h1
      dsimp at h1
      omega
    | false =>
      rw [htop] at h1
      dsimp at h1
      rcases Nat.lt_or_eq_of_le h2 with hklt | rfl
      · exact lastTrueIdx_tail_false f n k h1 (Nat.lt_succ_iff.mp hklt)
      · exact htop

/-- Under finite support of `Psi empty` with tight cutoff `W ≥ 1` (`recon (W - 1) 0 = true` and
    `∀ k ≥ W, Psi empty k = false`), the frontier (`1`) and subfrontier (`1`) propagate along
    every row `t` ahead of the `0, 0, ...` diagonal tail. -/
theorem survivor_finSupp_forces_moving_frontier (W : Nat) (hW : 1 ≤ W)
    (hlast : recon survivorDriver (W - 1) 0 = true)
    (hfin : ∀ k : Nat, W ≤ k → Psi empty k = false) :
    (∀ t : Nat, recon survivorDriver (W - 1 + t) t = true) ∧
    (∀ t : Nat, recon survivorDriver (W - 1 + t) (t + 1) = true) ∧
    (∀ t k : Nat, W + t ≤ k → recon survivorDriver k t = false) := by
  have htail : ∀ k : Nat, W ≤ k → recon survivorDriver k 0 = false := by
    intro k hk
    rw [lam_driver_eq_psi empty k (by omega)]
    exact hfin k hk
  exact ⟨frontier_true_of_last_row0_true survivorDriver W hW hlast htail,
         subfrontier_true_of_last_row0_true survivorDriver W hW hlast htail,
         zero_row0_tail_propagates_to_all_rows survivorDriver W hW htail⟩

/-- **Additional Hypothesis 3 (`SurvivorFrontierBreakHypothesis`)**:
    For every candidate last black cell `W - 1` (`W ≥ 2`) on row 0, some later row `t` breaks the
    `(1, 1, 0, 0, ...)` moving frontier or subfrontier invariant. -/
def SurvivorFrontierBreakHypothesis : Prop :=
  ∀ W : Nat, 2 ≤ W → recon survivorDriver (W - 1) 0 = true →
    ∃ t : Nat, recon survivorDriver (W - 1 + t) t = false ∨
      recon survivorDriver (W - 1 + t) (t + 1) = false

theorem cq01Empty_of_frontierBreak (hbreak : SurvivorFrontierBreakHypothesis) :
    CQ01Empty := by
  unfold CQ01Empty
  rintro ⟨W0, hW0⟩
  have h1 : recon survivorDriver 1 0 = true := survivorDriver_self_even 0
  let f : Nat → Bool := fun k => recon survivorDriver k 0
  let m : Nat := lastTrueIdx f (W0 + 1)
  have hmtrue : f m = true := lastTrueIdx_eq_true f (W0 + 1) 1 (by omega) h1
  have hm_ge_1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · have hf : f 0 = false := rfl
      change f m = true at hmtrue
      rw [h0, hf] at hmtrue
      exact Bool.noConfusion hmtrue
    · exact hpos
  let W : Nat := m + 1
  have hW2 : 2 ≤ W := by omega
  have htail : ∀ k : Nat, W ≤ k → recon survivorDriver k 0 = false := by
    intro k hk
    match Nat.decLe k (W0 + 1) with
    | isTrue hle => exact lastTrueIdx_tail_false f (W0 + 1) k (by omega) hle
    | isFalse hgt =>
      rw [lam_driver_eq_psi empty k (by omega)]
      exact hW0 k (by omega)
  have hfront := frontier_true_of_last_row0_true survivorDriver W (by omega) hmtrue htail
  have hsub := subfrontier_true_of_last_row0_true survivorDriver W (by omega) hmtrue htail
  obtain ⟨t, hfalse⟩ := hbreak W hW2 hmtrue
  rcases hfalse with hft | hst
  · have hft' := hfront t; rw [hft] at hft'; exact Bool.noConfusion hft'
  · have hst' := hsub t; rw [hst] at hst'; exact Bool.noConfusion hst'

#print axioms finSupp_row0_implies_avoids010From
#print axioms lam_driver_eq_psi
#print axioms survivorDriver_self_even
#print axioms survivorDriver_odd
#print axioms survivorDriver_no_two_false
#print axioms survivorDriver_not_finSupp_W1
#print axioms cq01Empty_of_survivorMultiRow010
#print axioms cq01Empty_of_survivorRow1Unbounded010
#print axioms cq01Empty_of_survivorBeyondFrontierBlack
#print axioms survivor_finSupp_forces_moving_frontier
#print axioms cq01Empty_of_frontierBreak

end MutagenPyramidRecon
