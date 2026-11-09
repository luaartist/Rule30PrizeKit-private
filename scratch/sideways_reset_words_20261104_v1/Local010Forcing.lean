import Ruliology.CellularAutomata.Rule30ZeroBoundary

namespace Rule30Local010
open Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
## The local `010` forcing fact — algebraic proof, and its `recon` bridge

Row-1 `0,1,0` at three consecutive depths forces the row-0 cell two steps out to be black.

Two layers:
* `local_010_forces_last` — the Boolean core. Pure `decide`.
* `recon_row1_010_forces` — the same fact stated on `recon` itself, via `recon_two`.

Index correspondence (derived, not assumed). `recon_two` gives, at `t = 0`,

    r(k+2, 0) = r(k+1, 1) ⊕ ( r(k+1, 0) ∨ r(k, 0) )

so with `A = recon a K 0`, `B = recon a (K+1) 0`, `C = recon a (K+2) 0`,
`D = recon a (K+3) 0`, `E = recon a (K+4) 0`:

    recon a (K+1) 1 = C ⊕ (B ∨ A)
    recon a (K+2) 1 = D ⊕ (C ∨ B)
    recon a (K+3) 1 = E ⊕ (D ∨ C)

which is exactly the `c⊕(b∨a)`, `d⊕(c∨b)`, `e⊕(d∨c)` of the audit.
-/

/-! ### Bool algebra -/

theorem xor_xor_cancel (x y : Bool) : xor (xor x y) y = x := by
  cases x <;> cases y <;> rfl

theorem xor_eq_false_iff_eq (x y : Bool) : xor x y = false ↔ x = y := by
  cases x <;> cases y <;> decide

/-- **The local forcing fact.** Row-1 `010` at three consecutive depths forces `e = true`. -/
theorem local_010_forces_last :
    ∀ a b c d e : Bool,
      xor c (b || a) = false →
      xor d (c || b) = true →
      xor e (d || c) = false →
      e = true := by
  decide

/-- The four qualifying row-0 windows out of 32, and that each has `e = true`. -/
theorem local_010_windows :
    (List.filter
      (fun w : List Bool =>
        xor (w.getD 2 false) (w.getD 1 false || w.getD 0 false) = false &&
        xor (w.getD 3 false) (w.getD 2 false || w.getD 1 false) = true &&
        xor (w.getD 4 false) (w.getD 3 false || w.getD 2 false) = false)
      (List.range 32 |>.map (fun n : Nat =>
        [n.testBit 4, n.testBit 3, n.testBit 2, n.testBit 1, n.testBit 0])))
      = [[false, false, false, true, true], [false, true, true, false, true],
         [true, false, true, false, true], [true, true, true, false, true]] := by
  decide

/-- Every qualifying window has its last bit black (the `e = true` column of the audit CSV). -/
theorem local_010_windows_all_black :
    ∀ w ∈ List.filter
      (fun w : List Bool =>
        xor (w.getD 2 false) (w.getD 1 false || w.getD 0 false) = false &&
        xor (w.getD 3 false) (w.getD 2 false || w.getD 1 false) = true &&
        xor (w.getD 4 false) (w.getD 3 false || w.getD 2 false) = false)
      (List.range 32 |>.map (fun n : Nat =>
        [n.testBit 4, n.testBit 3, n.testBit 2, n.testBit 1, n.testBit 0])),
      w.getD 4 false = true := by
  decide

/-! ### The `recon` bridge -/

/-- Row-1 at depth `K+1` in terms of row-0 at `K, K+1, K+2`. -/
theorem recon_row1_eq (a : Nat → Bool) (K : Nat) :
    recon a (K + 1) 1 =
      xor (recon a (K + 2) 0) (recon a (K + 1) 0 || recon a K 0) := by
  have h := recon_two a K 0
  rw [show K + 2 = K + 2 by rfl] at h
  -- h : recon a (K+2) 0 = xor (recon a (K+1) 1) (recon a (K+1) 0 || recon a K 0)
  rw [h, xor_xor_cancel]

/-- Row-1 at depth `K+2` in terms of row-0 at `K+1, K+2, K+3`. -/
theorem recon_row1_eq' (a : Nat → Bool) (K : Nat) :
    recon a (K + 2) 1 =
      xor (recon a (K + 3) 0) (recon a (K + 2) 0 || recon a (K + 1) 0) := by
  have h := recon_two a (K + 1) 0
  rw [h, xor_xor_cancel]

/-- Row-1 at depth `K+3` in terms of row-0 at `K+2, K+3, K+4`. -/
theorem recon_row1_eq'' (a : Nat → Bool) (K : Nat) :
    recon a (K + 3) 1 =
      xor (recon a (K + 4) 0) (recon a (K + 3) 0 || recon a (K + 2) 0) := by
  have h := recon_two a (K + 2) 0
  rw [h, xor_xor_cancel]

/-- **The bridge: row-1 `010` on `recon` forces `recon a (K+4) 0 = true`.** -/
theorem recon_row1_010_forces (a : Nat → Bool) (K : Nat)
    (h0 : recon a (K + 1) 1 = false)
    (h1 : recon a (K + 2) 1 = true)
    (h2 : recon a (K + 3) 1 = false) :
    recon a (K + 4) 0 = true := by
  rw [recon_row1_eq] at h0
  rw [recon_row1_eq'] at h1
  rw [recon_row1_eq''] at h2
  exact local_010_forces_last _ _ _ _ _
    h0 h1 h2

/-! ### The conditional consequence: occurrence ⟹ infinite support

This is the second link only. `recon_row1_010_forces` gives the *local* forcing; the lemmas below
give the *occurrence-to-support* step. Neither proves that `010` occurs unboundedly, and neither
touches `CQ01Empty` or the shift from `emptyGate` back to `Psi empty`.
-/

/-- Row 0 has finite support with cutoff `W`. -/
def RowZeroFinite (a : Nat → Bool) (W : Nat) : Prop :=
  ∀ k, W < k → recon a k 0 = false

/-- Row-1 `010` at offset `K` (row-1 indices `K+1, K+2, K+3`). -/
def Occurs010 (a : Nat → Bool) (K : Nat) : Prop :=
  recon a (K + 1) 1 = false ∧ recon a (K + 2) 1 = true ∧ recon a (K + 3) 1 = false

/-- Row-1 `010` occurs arbitrarily deep. **This is the open hypothesis, not a theorem.** -/
def Unbounded010 (a : Nat → Bool) : Prop :=
  ∀ W : Nat, ∃ K : Nat, W ≤ K ∧ Occurs010 a K

/-- **Conditional consequence.** Unbounded row-1 `010` ⟹ row 0 has no finite support. -/
theorem unbounded010_not_rowZeroFinite (a : Nat → Bool)
    (hocc : Unbounded010 a) (W : Nat) : ¬ RowZeroFinite a W := by
  intro hfin
  obtain ⟨K, hKW, h010⟩ := hocc W
  obtain ⟨h0, h1, h2⟩ := h010
  have hblack : recon a (K + 4) 0 = true :=
    recon_row1_010_forces a K h0 h1 h2
  have hwhite : recon a (K + 4) 0 = false := hfin (K + 4) (by omega)
  rw [hwhite] at hblack
  exact Bool.noConfusion hblack

/-- Contrapositive, in the form a closure argument consumes: finite support rules out unbounded
    `010`. -/
theorem rowZeroFinite_no_unbounded010 (a : Nat → Bool) (W : Nat)
    (hfin : RowZeroFinite a W) : ¬ Unbounded010 a :=
  fun hocc => unbounded010_not_rowZeroFinite a hocc W hfin

#print axioms xor_xor_cancel
#print axioms local_010_forces_last
#print axioms local_010_windows
#print axioms local_010_windows_all_black
#print axioms recon_row1_eq
#print axioms recon_row1_eq'
#print axioms recon_row1_eq''
#print axioms recon_row1_010_forces
#print axioms unbounded010_not_rowZeroFinite
#print axioms rowZeroFinite_no_unbounded010

end Rule30Local010