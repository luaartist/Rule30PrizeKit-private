import ErrorConnector_Section3_GeneralPeriodAndBlockTree

namespace Rule30SingularGate
open Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
open Ruliology.CellularAutomata.Rule30Jen

/-!
# Workstream 3B: Scalar + Word-Level Gate Algebra & `2^w` Fiber Count (`SingularGateWordLevel.lean`)

Extends `SingularGateTransducers.lean` with:
1. `wordGateSystem` and `wordGateSystem_iff_all_t` (word-level gate system equivalence over `t < P`).
2. `wordGateCompatible` and `wordGateCompatible_iff_all_t` (compatibility condition at black center sites).
3. **Task T4 — Mathlib-Free Word-Level Fiber Count (`countWordSol_eq_two_pow_blackWeight`)**:
   Over any triple of words `L, C, O : List Bool` of equal length, if every black coordinate `C_i = true`
   satisfies the compatibility condition `O_i = !L_i`, then the multiplicative solution count
   `countWordSol L C O` equals `2 ^ (blackWeight C)`!
-/

/-! ### 1. Scalar gate algebra — Mathlib-free -/

theorem gate_eq (L C R : Bool) : rule L C R = xor L (C || R) := by
  cases L <;> cases C <;> cases R <;> rfl

theorem gate_center_true (L R : Bool) : rule L true R = !L := by
  cases L <;> cases R <;> rfl

theorem gate_center_false (L R : Bool) : rule L false R = xor L R := by
  cases L <;> cases R <;> rfl

theorem true_center_gate_law (L R o : Bool) : rule L true R = o ↔ L = !o := by
  cases L <;> cases R <;> cases o <;> decide

def countSol (L C o : Bool) : Nat :=
  (if rule L C false = o then 1 else 0) + (if rule L C true = o then 1 else 0)

theorem countSol_false (L o : Bool) : countSol L false o = 1 := by
  cases L <;> cases o <;> rfl

theorem countSol_true_compat (L o : Bool) (h : o = !L) : countSol L true o = 2 := by
  revert h
  cases L <;> cases o <;> decide

theorem countSol_true_incompat (L o : Bool) (h : o = L) : countSol L true o = 0 := by
  revert h
  cases L <;> cases o <;> decide

/-! ### 2. The autonomous centre recurrence -/

theorem centre_recurrence_via_neighbours (t : Nat) :
    cell (t + 1) 0 = xor (cell t (-1)) (cell t 0 || cell t 1) := by
  have h : cell (t + 1) 0 = rule (cell t (-1)) (cell t 0) (cell t 1) := rfl
  rw [h]
  exact gate_eq _ _ _

theorem centre_recurrence_black (t : Nat) (h : cell t 0 = true) :
    cell (t + 1) 0 = !(cell t (-1)) := by
  rw [centre_recurrence_via_neighbours, h]
  cases cell t (-1) <;> rfl

theorem centre_recurrence_white (t : Nat) (h : cell t 0 = false) :
    cell (t + 1) 0 = xor (cell t (-1)) (cell t 1) := by
  rw [centre_recurrence_via_neighbours, h]
  rfl

theorem gate_law_as_seam_A (t : Nat) (h : cell t 0 = true) :
    cell t (-1) = !(cell (t + 1) 0) :=
  seam_center_true_forces_left t h

/-! ### 3. Word-level gate system and `2^w` fiber count (Task T4, Mathlib-free) -/

/-- Boolean check that `(L t, C t, R t, O t)` satisfies `rule (L t) (C t) (R t) = O t` for all `t < P`. -/
def wordGateSystem (L C R O : Nat → Bool) (P : Nat) : Bool :=
  (List.range P).all (fun t => decide (rule (L t) (C t) (R t) = O t))

/-- Exact equivalence for `wordGateSystem`: holds iff the scalar gate equation holds at every `t < P`. -/
theorem wordGateSystem_iff_all_t (L C R O : Nat → Bool) (P : Nat) :
    wordGateSystem L C R O P = true ↔ ∀ t : Nat, t < P → rule (L t) (C t) (R t) = O t := by
  unfold wordGateSystem
  rw [List.all_eq_true]
  constructor
  · intro h t ht
    have hmem : t ∈ List.range P := List.mem_range.mpr ht
    exact of_decide_eq_true (h t hmem)
  · intro h t hmem
    exact decide_eq_true (h t (List.mem_range.mp hmem))

/-- Boolean check that every black center coordinate `C t = true` (`t < P`) satisfies `O t = !L t`. -/
def wordGateCompatible (L C O : Nat → Bool) (P : Nat) : Bool :=
  (List.range P).all (fun t => !(C t) || decide (O t = !(L t)))

/-- Exact equivalence for `wordGateCompatible`. -/
theorem wordGateCompatible_iff_all_t (L C O : Nat → Bool) (P : Nat) :
    wordGateCompatible L C O P = true ↔ ∀ t : Nat, t < P → C t = true → O t = !(L t) := by
  unfold wordGateCompatible
  rw [List.all_eq_true]
  constructor
  · intro h t ht hCt
    have hmem : t ∈ List.range P := List.mem_range.mpr ht
    have hor := h t hmem
    rw [hCt] at hor
    exact of_decide_eq_true hor
  · intro h t hmem
    have ht : t < P := List.mem_range.mp hmem
    cases hCt : C t
    · rfl
    · have ho := h t ht hCt
      simp [ho]

/-- Hamming weight (number of `true` entries) of a boolean word. -/
def blackWeight : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + blackWeight bs

/-- Word-level right-input solution count across aligned lists `L, C, O : List Bool`. -/
def countWordSol : List Bool → List Bool → List Bool → Nat
  | l :: ls, c :: cs, o :: os => countSol l c o * countWordSol ls cs os
  | _, _, _ => 1

/-- Inductively defined compatibility predicate on aligned boolean lists `L, C, O`. -/
def ListGateCompatible : List Bool → List Bool → List Bool → Prop
  | l :: ls, c :: cs, o :: os => (c = true → o = !l) ∧ ListGateCompatible ls cs os
  | [], [], [] => True
  | _, _, _ => False

/-- **Task T4 — Mathlib-Free Word-Level `2^w` Fiber Theorem (`0 sorryAx`, `0 Classical.choice`)**:
    For any aligned words `L, C, O : List Bool`, if `ListGateCompatible L C O` holds, then the
    number of right-input word solutions `countWordSol L C O` is `2 ^ (blackWeight C)`. -/
theorem countWordSol_eq_two_pow_blackWeight :
    ∀ (L C O : List Bool),
      ListGateCompatible L C O →
      countWordSol L C O = 2 ^ (blackWeight C)
  | [], [], [], _ => rfl
  | l :: ls, c :: cs, o :: os, ⟨hhead, htail⟩ => by
      have ih := countWordSol_eq_two_pow_blackWeight ls cs os htail
      unfold countWordSol blackWeight
      rw [ih]
      cases c
      · rw [countSol_false l o]
        simp [Nat.one_mul]
      · have ho : o = !l := hhead rfl
        rw [countSol_true_compat l o ho]
        simp [Nat.pow_add, Nat.pow_one]
  | [], _ :: _, _, h => False.elim h
  | [], [], _ :: _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
  | _ :: _, _ :: _, [], h => False.elim h

#print axioms gate_eq
#print axioms gate_center_true
#print axioms gate_center_false
#print axioms true_center_gate_law
#print axioms countSol_false
#print axioms countSol_true_compat
#print axioms countSol_true_incompat
#print axioms centre_recurrence_via_neighbours
#print axioms centre_recurrence_black
#print axioms centre_recurrence_white
#print axioms gate_law_as_seam_A
#print axioms wordGateSystem_iff_all_t
#print axioms wordGateCompatible_iff_all_t
#print axioms countWordSol_eq_two_pow_blackWeight

end Rule30SingularGate

