import Ruliology.CellularAutomata.Rule30GateTrap

/-!
# Strategy tests for the 010 / survivor routes (scratch, Nov 5 2026)

Part A reproduces the core of the supplied `Local010Forcing.lean` from the source printed in
`notes/recon-row1-010-source-and-occurrence-bridge.md`, so it can be kernel-checked here.
Parts B to G are new tests:
* B: a single black row-1 cell already forces a black row-0 cell (weaker witness than 010).
* C: for general drivers, neither unbounded black row-1 cells nor infinite row-0 support gives
  unbounded 010 (one explicit driver `a3` refutes both converses).
* D: the support transfer to `Psi empty` is definitional for the driver `aPsi`.
* E: the transfer for the gate driver `boundary emptyGate` (time shift 293 + light cone).
* F: the row-1-white dichotomy step.
* G: `CQ01Empty <-> UnboundedRow1Black aPsi \/ EventuallyAllBlack aPsi`.

Checked with `lake env lean` against Rule30PrizeKit c42f6e5, Lean 4.35.0 (Linux). Scratch only:
not registered in any lakefile.
-/

namespace StrategyTests

open Ruliology.CellularAutomata
open Rule30ZeroBoundary

/-! ## A. Reproduction of the supplied local core -/

theorem xor_xor_cancel (x y : Bool) : xor (xor x y) y = x := by
  cases x <;> cases y <;> rfl

theorem recon_row1_eq (a : Nat → Bool) (K : Nat) :
    recon a (K + 1) 1 =
      xor (recon a (K + 2) 0) (recon a (K + 1) 0 || recon a K 0) := by
  have h := recon_two a K 0
  rw [h, xor_xor_cancel]

theorem recon_row1_eq' (a : Nat → Bool) (K : Nat) :
    recon a (K + 2) 1 =
      xor (recon a (K + 3) 0) (recon a (K + 2) 0 || recon a (K + 1) 0) := by
  have h := recon_two a (K + 1) 0
  rw [h, xor_xor_cancel]

theorem recon_row1_eq'' (a : Nat → Bool) (K : Nat) :
    recon a (K + 3) 1 =
      xor (recon a (K + 4) 0) (recon a (K + 3) 0 || recon a (K + 2) 0) := by
  have h := recon_two a (K + 2) 0
  rw [h, xor_xor_cancel]

theorem local_010_forces_last :
    ∀ a b c d e : Bool,
      xor c (b || a) = false →
      xor d (c || b) = true →
      xor e (d || c) = false →
      e = true := by
  decide

theorem recon_row1_010_forces (a : Nat → Bool) (K : Nat)
    (h0 : recon a (K + 1) 1 = false)
    (h1 : recon a (K + 2) 1 = true)
    (h2 : recon a (K + 3) 1 = false) :
    recon a (K + 4) 0 = true := by
  rw [recon_row1_eq] at h0
  rw [recon_row1_eq'] at h1
  rw [recon_row1_eq''] at h2
  exact local_010_forces_last _ _ _ _ _ h0 h1 h2

def RowZeroFinite (a : Nat → Bool) (W : Nat) : Prop :=
  ∀ k, W < k → recon a k 0 = false

def Occurs010 (a : Nat → Bool) (K : Nat) : Prop :=
  recon a (K + 1) 1 = false ∧ recon a (K + 2) 1 = true ∧ recon a (K + 3) 1 = false

def Unbounded010 (a : Nat → Bool) : Prop :=
  ∀ W : Nat, ∃ K : Nat, W ≤ K ∧ Occurs010 a K

theorem unbounded010_not_rowZeroFinite (a : Nat → Bool)
    (hocc : Unbounded010 a) (W : Nat) : ¬ RowZeroFinite a W := by
  intro hfin
  obtain ⟨K, hKW, h010⟩ := hocc W
  obtain ⟨h0, h1, h2⟩ := h010
  have hblack : recon a (K + 4) 0 = true := recon_row1_010_forces a K h0 h1 h2
  have hwhite : recon a (K + 4) 0 = false := hfin (K + 4) (by omega)
  rw [hwhite] at hblack
  exact Bool.noConfusion hblack

theorem rowZeroFinite_no_unbounded010 (a : Nat → Bool) (W : Nat)
    (hfin : RowZeroFinite a W) : ¬ Unbounded010 a :=
  fun hocc => unbounded010_not_rowZeroFinite a hocc W hfin

/-! ## B. The weakest local witness: one black row-1 cell -/

theorem local_black_forces :
    ∀ x y z : Bool, xor z (y || x) = true → (x = true ∨ y = true ∨ z = true) := by
  decide

/-- A black row-1 cell at depth `j + 1` forces a black row-0 cell at depth `j`, `j + 1` or `j + 2`. -/
theorem recon_row1_black_forces (a : Nat → Bool) (j : Nat) (h : recon a (j + 1) 1 = true) :
    recon a j 0 = true ∨ recon a (j + 1) 0 = true ∨ recon a (j + 2) 0 = true := by
  rw [recon_row1_eq] at h
  exact local_black_forces _ _ _ h

def UnboundedRow1Black (a : Nat → Bool) : Prop :=
  ∀ W : Nat, ∃ j : Nat, W ≤ j ∧ recon a (j + 1) 1 = true

theorem unboundedRow1Black_not_rowZeroFinite (a : Nat → Bool)
    (h : UnboundedRow1Black a) (W : Nat) : ¬ RowZeroFinite a W := by
  intro hfin
  obtain ⟨j, hj, hb⟩ := h (W + 1)
  rcases recon_row1_black_forces a j hb with h1 | h1 | h1
  · rw [hfin j (by omega)] at h1; exact Bool.noConfusion h1
  · rw [hfin (j + 1) (by omega)] at h1; exact Bool.noConfusion h1
  · rw [hfin (j + 2) (by omega)] at h1; exact Bool.noConfusion h1

/-- Route 1's hypothesis is a strengthening of the black-cell hypothesis. -/
theorem unbounded010_unboundedRow1Black (a : Nat → Bool) (h : Unbounded010 a) :
    UnboundedRow1Black a := by
  intro W
  obtain ⟨K, hK, _, h1, _⟩ := h W
  exact ⟨K + 1, by omega, h1⟩

/-! ## C. The strengthening is strict for general drivers -/

/-- The start `1 0 0 1 0 0 …` at depths `≥ 1`. -/
def L3 (k : Nat) : Bool := k % 3 = 1

theorem L3_row1 (k : Nat) (hk : 2 ≤ k) : zrow L3 1 k = true := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  show (if m + 2 = 0 then false else
      xor (zrow L3 0 (m + 2 + 1)) (zrow L3 0 (m + 2) || zrow L3 0 (m + 2 - 1))) = true
  rw [show m + 2 - 1 = m + 1 by omega]
  have z1 : m + 2 + 1 ≠ 0 := by omega
  have z2 : m + 2 ≠ 0 := by omega
  have z3 : m + 1 ≠ 0 := by omega
  simp only [zrow, L3, z1, z2, z3, if_false]
  have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have e1 : (m + 2 + 1) % 3 = 0 := by omega
    have e2 : (m + 2) % 3 = 2 := by omega
    have e3 : (m + 1) % 3 = 1 := by omega
    simp [e1, e2, e3]
  · have e1 : (m + 2 + 1) % 3 = 1 := by omega
    have e2 : (m + 2) % 3 = 0 := by omega
    have e3 : (m + 1) % 3 = 2 := by omega
    simp [e1, e2, e3]
  · have e1 : (m + 2 + 1) % 3 = 2 := by omega
    have e2 : (m + 2) % 3 = 1 := by omega
    have e3 : (m + 1) % 3 = 0 := by omega
    simp [e1, e2, e3]

/-- The driver that realizes `L3`: its own column `-1`. -/
def a3 (t : Nat) : Bool := zrow L3 t 1

theorem a3_row1 (k : Nat) : recon a3 k 1 = zrow L3 1 k :=
  (history_eq_recon L3 k 1).symm

theorem a3_unboundedRow1Black : UnboundedRow1Black a3 := by
  intro W
  refine ⟨W + 1, by omega, ?_⟩
  rw [a3_row1]; exact L3_row1 _ (by omega)

theorem a3_not_unbounded010 : ¬ Unbounded010 a3 := by
  intro h
  obtain ⟨K, _, h0, _, _⟩ := h 1
  rw [a3_row1, L3_row1 _ (by omega)] at h0
  exact Bool.noConfusion h0

/-- So `UnboundedRow1Black` does not imply `Unbounded010` in general. -/
theorem row1Black_not_imp_010 : ¬ ∀ a : Nat → Bool, UnboundedRow1Black a → Unbounded010 a :=
  fun h => a3_not_unbounded010 (h a3 a3_unboundedRow1Black)

/-- `a3` has infinite row-0 support (row 0 is `1 0 0 1 0 0 …`) but no 010 on row 1 past depth 0:
the converse "infinite support → Unbounded010" fails for general drivers. -/
theorem a3_infinite_support (W : Nat) : ¬ RowZeroFinite a3 W := by
  intro h
  have e : recon a3 (3 * W + 1) 0 = zrow L3 0 (3 * W + 1) := (history_eq_recon L3 _ 0).symm
  have hz : zrow L3 0 (3 * W + 1) = true := by
    show (if 3 * W + 1 = 0 then false else L3 (3 * W + 1)) = true
    have h1 : 3 * W + 1 ≠ 0 := by omega
    have h2 : (3 * W + 1) % 3 = 1 := by omega
    simp [h1, L3, h2]
  rw [h (3 * W + 1) (by omega)] at e
  rw [hz] at e
  exact Bool.noConfusion e

theorem infSupport_not_imp_010 :
    ¬ ∀ a : Nat → Bool, (∀ W, ¬ RowZeroFinite a W) → Unbounded010 a :=
  fun h => a3_not_unbounded010 (h a3 a3_infinite_support)

/-! ## D. Support transfer to `Psi empty` is definitional -/

/-- The driver of `Psi empty`: column `-1` of its run. -/
def aPsi : Nat → Bool :=
  alt (fun s => !Rule30PeriodTwoSideways.u Rule30PeriodTwoSideways.empty s)

theorem finSupp_Psi_empty_iff :
    FinSupp (Rule30PeriodTwoSideways.Psi Rule30PeriodTwoSideways.empty) ↔
      ∃ W, RowZeroFinite aPsi W :=
  Iff.rfl

/-- `CQ01Empty` is exactly `∀ W, ¬ RowZeroFinite aPsi W`. -/
theorem CQ01Empty_iff_rowZero :
    Rule30PeriodTwoSideways.CQ01Empty ↔ ∀ W, ¬ RowZeroFinite aPsi W := by
  unfold Rule30PeriodTwoSideways.CQ01Empty
  rw [finSupp_Psi_empty_iff]
  exact not_exists

theorem CQ01Empty_of_unbounded010_aPsi (h : Unbounded010 aPsi) :
    Rule30PeriodTwoSideways.CQ01Empty :=
  CQ01Empty_iff_rowZero.2 (unbounded010_not_rowZeroFinite aPsi h)

theorem CQ01Empty_of_row1Black_aPsi (h : UnboundedRow1Black aPsi) :
    Rule30PeriodTwoSideways.CQ01Empty :=
  CQ01Empty_iff_rowZero.2 (unboundedRow1Black_not_rowZeroFinite aPsi h)

/-! ## E. Transfer for the gate driver `boundary emptyGate` -/

theorem recon_shift (a : Nat → Bool) (n : Nat) :
    ∀ k t, recon (fun t => a (n + t)) k t = recon a k (n + t) := by
  have key : ∀ k, (∀ t, recon (fun t => a (n + t)) k t = recon a k (n + t)) ∧
      (∀ t, recon (fun t => a (n + t)) (k + 1) t = recon a (k + 1) (n + t)) := by
    intro k
    induction k with
    | zero => exact ⟨fun t => by simp [recon], fun t => by simp [recon]⟩
    | succ k ih =>
      refine ⟨ih.2, fun t => ?_⟩
      rw [recon_two, recon_two, ih.2 (t + 1), ih.2 t, ih.1 t, Nat.add_assoc]
  exact fun k t => (key k).1 t

theorem boundary_emptyGate_eq (t : Nat) :
    Rule30SpacingRenormalization.boundary Rule30GateTrap.emptyGate t = aPsi (293 + t) := by
  unfold Rule30SpacingRenormalization.boundary Rule30GateTrap.emptyGate aPsi alt
  by_cases h : t % 2 = 0
  · have h' : ¬ (293 + t) % 2 = 0 := by omega
    rw [if_pos h, if_neg h', show (293 + t) / 2 = 146 + t / 2 by omega]
  · have h' : (293 + t) % 2 = 0 := by omega
    rw [if_neg h, if_pos h']

/-- Light cone in `recon` form, from the kit's `zrow_fin`. -/
theorem recon_fin (a : Nat → Bool) (W : Nat) (h : RowZeroFinite a W) :
    ∀ t k, W + t < k → recon a k t = false := by
  intro t k hk
  rw [← zrow_lam]
  exact zrow_fin (L := lam a) h t k hk

theorem CQ01Empty_of_unbounded010_gate
    (h : Unbounded010 (Rule30SpacingRenormalization.boundary Rule30GateTrap.emptyGate)) :
    Rule30PeriodTwoSideways.CQ01Empty := by
  refine CQ01Empty_iff_rowZero.2 (fun W hW => ?_)
  apply unbounded010_not_rowZeroFinite _ h (W + 293)
  intro k hk
  have e : Rule30SpacingRenormalization.boundary Rule30GateTrap.emptyGate =
      fun t => aPsi (293 + t) := funext boundary_emptyGate_eq
  rw [e, recon_shift aPsi 293 k 0]
  exact recon_fin aPsi W hW (293 + 0) k (by omega)

/-! ## F. Row 1 white from some depth: row 0 is monotone there -/

theorem row1_white_step (a : Nat → Bool) (j : Nat) (hw : recon a (j + 1) 1 = false)
    (hb : recon a (j + 1) 0 = true) : recon a (j + 2) 0 = true := by
  rw [recon_row1_eq, hb] at hw
  revert hw; cases recon a (j + 2) 0 <;> simp

theorem row1_white_black_forever (a : Nat → Bool) (W : Nat)
    (hw : ∀ j, W ≤ j → recon a (j + 1) 1 = false) (j : Nat) (hj : W ≤ j)
    (hb : recon a (j + 1) 0 = true) : ∀ i, recon a (j + 1 + i) 0 = true := by
  intro i
  induction i with
  | zero => simpa using hb
  | succ i ih =>
    have := row1_white_step a (j + i) (hw (j + i) (by omega)) (by simpa [Nat.add_right_comm] using ih)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-! ## G. The row-1 route is CQ01Empty up to one alternative: a black tail -/

def EventuallyAllBlack (a : Nat → Bool) : Prop := ∃ W, ∀ k, W < k → recon a k 0 = true

theorem CQ01Empty_iff_row1Black_or_blackTail :
    Rule30PeriodTwoSideways.CQ01Empty ↔ UnboundedRow1Black aPsi ∨ EventuallyAllBlack aPsi := by
  constructor
  · intro hE
    by_cases hB : UnboundedRow1Black aPsi
    · exact Or.inl hB
    · right
      have hW : ∃ W, ∀ j, W ≤ j → recon aPsi (j + 1) 1 = false := by
        apply Classical.byContradiction
        intro hn
        apply hB
        intro W
        apply Classical.byContradiction
        intro hj
        apply hn
        refine ⟨W, fun j hjW => ?_⟩
        cases hc : recon aPsi (j + 1) 1 with
        | false => rfl
        | true => exact absurd ⟨j, hjW, hc⟩ hj
      obtain ⟨W, hw⟩ := hW
      have hnf := (CQ01Empty_iff_rowZero.1 hE) (W + 1)
      have hk : ∃ k, W + 1 < k ∧ recon aPsi k 0 = true := by
        apply Classical.byContradiction
        intro hn
        apply hnf
        intro k hk
        cases hc : recon aPsi k 0 with
        | false => rfl
        | true => exact absurd ⟨k, hk, hc⟩ hn
      obtain ⟨k, hk, hb⟩ := hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨j, fun m hm => ?_⟩
      have := row1_white_black_forever aPsi W hw j (by omega) hb (m - (j + 1))
      rwa [show j + 1 + (m - (j + 1)) = m by omega] at this
  · rintro (hB | ⟨W, hW⟩)
    · exact CQ01Empty_of_row1Black_aPsi hB
    · refine CQ01Empty_iff_rowZero.2 (fun W0 h0 => ?_)
      have h1 := hW (W + W0 + 1) (by omega)
      rw [h0 (W + W0 + 1) (by omega)] at h1
      exact Bool.noConfusion h1

end StrategyTests

#print axioms StrategyTests.recon_row1_010_forces
#print axioms StrategyTests.unbounded010_not_rowZeroFinite
#print axioms StrategyTests.unboundedRow1Black_not_rowZeroFinite
#print axioms StrategyTests.row1Black_not_imp_010
#print axioms StrategyTests.a3_infinite_support
#print axioms StrategyTests.infSupport_not_imp_010
#print axioms StrategyTests.finSupp_Psi_empty_iff
#print axioms StrategyTests.CQ01Empty_iff_rowZero
#print axioms StrategyTests.CQ01Empty_of_unbounded010_aPsi
#print axioms StrategyTests.CQ01Empty_of_row1Black_aPsi
#print axioms StrategyTests.CQ01Empty_of_unbounded010_gate
#print axioms StrategyTests.row1_white_black_forever
#print axioms StrategyTests.CQ01Empty_iff_row1Black_or_blackTail
