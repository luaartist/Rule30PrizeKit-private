import ErrorConnector_Section3_GeneralPeriodAndBlockTree

namespace Rule30SingularGate
open Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
open Ruliology.CellularAutomata.Rule30Jen

/-!
## Scalar gate algebra, and where the "transducer" layer already lives

REPORTED STATUS OF THE REQUESTED LAYER (`Φ_t^L`, `Φ_t^R`, autonomous centre recurrence):

The transducers are **already in the package**, as `Ruliology.CellularAutomata.Rule30DrivenLeft.L`:

* `L : (Nat → Bool) → (Int → Bool) → Nat → Int → Bool` — the left half driven by an arbitrary
  boundary column `c`, with `L c s t 0 = c t` (`L_col0`). That *is* `Φ^L`.
* `cell_eq_L`: with `c := fun k => cell (T + k) 0` and `s := fun p => cell T p`,
  `L c s k p = cell (T + k) p` for every `p ≤ 0`. That *is* the single-seed equivalence.
* `cell_eq_L_effective`: the same for the effective boundary `c t && c (t+1)` — i.e.
  `Rule30MaskedJen.effective_boundary` restated inside the driven system.
* `barrier_exists`, `barrier_unique`, `no_periodic_column` are the transducers' properties.

So the requested "next layer" is a **re-identification**, not new content. What is *not* in the
package is the autonomous form: the centre column's step written using only its two neighbouring
columns. That is below, proved.

What is also not here: the Finset-based fiber/rank theorem. `import Mathlib` does not resolve in this
package (`lake-manifest.json` requires only `rule30prize`), so `Finset.card_piFinset`,
`Finset.pow_sum`, `Fintype.piFinset` are unavailable. A List-based port would be needed; that is
recorded as an obligation, not done here.
-/

/-! ### 1. Scalar gate algebra — Mathlib-free -/

theorem gate_eq (L C R : Bool) : rule L C R = xor L (C || R) := by
  cases L <;> cases C <;> cases R <;> rfl

/-- Centre black ⟹ the left input is annihilated and the gate becomes pure negation. -/
theorem gate_center_true (L R : Bool) : rule L true R = !L := by
  cases L <;> cases R <;> rfl

/-- Centre white ⟹ the gate is a pure xor of the two outer inputs. -/
theorem gate_center_false (L R : Bool) : rule L false R = xor L R := by
  cases L <;> cases R <;> rfl

/-- **True-centre gate law.** With `C = true`, the right input is annihilated: `rule L true R = o`
    holds exactly when `L = !o`, independently of `R`. -/
theorem true_center_gate_law (L R o : Bool) : rule L true R = o ↔ L = !o := by
  cases L <;> cases R <;> cases o <;> decide

/-- Number of right inputs solving the gate, as a `Nat` (Mathlib-free replacement for a `Finset`
    cardinality over `Bool`). -/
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

/-- **The centre column steps using only its two neighbouring columns.** This is the requested
    identity in local form: `C(t+1) = Φ^L(t) ⊕ (C(t) ∨ Φ^R(t))` with `Φ^L(t) = cell t (-1)` and
    `Φ^R(t) = cell t 1`. -/
theorem centre_recurrence_via_neighbours (t : Nat) :
    cell (t + 1) 0 = xor (cell t (-1)) (cell t 0 || cell t 1) := by
  have h : cell (t + 1) 0 = rule (cell t (-1)) (cell t 0) (cell t 1) := rfl
  rw [h]
  exact gate_eq _ _ _

/-- Gated form, centre **black**: the next centre is the negation of the left column. -/
theorem centre_recurrence_black (t : Nat) (h : cell t 0 = true) :
    cell (t + 1) 0 = !(cell t (-1)) := by
  rw [centre_recurrence_via_neighbours, h]
  cases cell t (-1) <;> rfl

/-- Gated form, centre **white**: the next centre is the xor of the two neighbours. -/
theorem centre_recurrence_white (t : Nat) (h : cell t 0 = false) :
    cell (t + 1) 0 = xor (cell t (-1)) (cell t 1) := by
  rw [centre_recurrence_via_neighbours, h]
  rfl

/-- The gate law at column `0` in the direction actually used: a black centre forces the LEFT
    column one step *earlier* to be the negation of the next centre. This is `§1r` Seam A, and it
    is also `Rule30MaskedJen.left_of_black` at `i = 0`; recorded here so the three are visibly the
    same statement. -/
theorem gate_law_as_seam_A (t : Nat) (h : cell t 0 = true) :
    cell t (-1) = !(cell (t + 1) 0) :=
  seam_center_true_forces_left t h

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

end Rule30SingularGate