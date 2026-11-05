import ErrorConnector_Section3_GeneralPeriodAndBlockTree

/-!
## Candidate: the exact bridge between `010` in the effective driver and a centre-column pattern

The repository's effective driver (`Rule30DrivenLeft.cell_eq_L_effective`, line 254) is

    a t = center (T + t) && center (T + t + 1)        -- AND, not NAND

`bridge_check.py` found, on the single-seed centre column, that the positions of `010` in this
`a` coincide exactly with the positions of `0110` in the centre column (30 = 30, identical lists).

That correspondence is not an empirical coincidence: it is a four-case Boolean identity, proved
below with no search. It converts the stated target

    (constraints on a) + (eventual avoidance of 010 in a)  =>  False

into a statement about the centre column, which is the object the rest of the project reasons about.

The second theorem records a counterexample direction: with the NEGATED driver
`!(center t && center t+1)`, `010` never occurs at all. So "no 010 in a" is TRUE for NAND and FALSE
for AND; the choice of sign is load-bearing and an earlier script of mine used the wrong one.
-/

namespace Rule30ForestBridge

/-- The effective driver actually used by `cell_eq_L_effective`. -/
def aAnd (c : Nat → Bool) (t : Nat) : Bool := c t && c (t + 1)

/-- The negated driver (what an earlier script of mine assumed). -/
def aNand (c : Nat → Bool) (t : Nat) : Bool := !(c t && c (t + 1))

/-- `Occ a K`: an occurrence of the word `010` in the sequence `a` starting at `K`. -/
def Occ (a : Nat → Bool) (K : Nat) : Prop :=
  a K = false ∧ a (K + 1) = true ∧ a (K + 2) = false

/-- `Occ0110 c K`: the centre column has `0,1,1,0` starting at `K`. -/
def Occ0110 (c : Nat → Bool) (K : Nat) : Prop :=
  c K = false ∧ c (K + 1) = true ∧ c (K + 2) = true ∧ c (K + 3) = false

/-- **The bridge.** `010` in the AND-driver at `K` is exactly `0110` in the centre column at `K`.

    No hypotheses at all — this is a four-case Boolean identity, and it holds for every sequence
    `c`, not only for a Rule 30 centre column. That makes it a genuine re-encoding, and it also
    means the identity itself carries no information about Rule 30. -/
theorem occ_and_iff_occ0110 (c : Nat → Bool) (K : Nat) :
    Occ (aAnd c) K ↔ Occ0110 c K := by
  unfold Occ Occ0110 aAnd
  cases h1 : c K <;> cases h2 : c (K + 1) <;> cases h3 : c (K + 2) <;> cases h4 : c (K + 3) <;>
    simp_all

/-- **Counterexample direction.** With the NEGATED driver, `010` never occurs.
    So any statement of the form "`a` contains no `010`" is true for NAND and false for AND. -/
theorem occ_nand_never (c : Nat → Bool) (K : Nat) : ¬ Occ (aNand c) K := by
  unfold Occ aNand
  cases h1 : c K <;> cases h2 : c (K + 1) <;> cases h3 : c (K + 2) <;> simp_all

/-- Unbounded occurrence in the driver. -/
def Unbounded (a : Nat → Bool) : Prop := ∀ W : Nat, ∃ K : Nat, W ≤ K ∧ Occ a K

/-- Unbounded `0110` in the centre column. -/
def Unbounded0110 (c : Nat → Bool) : Prop := ∀ W : Nat, ∃ K : Nat, W ≤ K ∧ Occ0110 c K

/-- **The target, restated.** Unbounded `010` in the AND-driver is equivalent to unbounded `0110`
    in the centre column. Proved, not assumed: it is the bridge the previous formulation lacked. -/
theorem unbounded_and_iff_unbounded0110 (c : Nat → Bool) :
    Unbounded (aAnd c) ↔ Unbounded0110 c := by
  unfold Unbounded Unbounded0110
  constructor
  · intro h W
    obtain ⟨K, hW, hocc⟩ := h W
    exact ⟨K, hW, (occ_and_iff_occ0110 c K).1 hocc⟩
  · intro h W
    obtain ⟨K, hW, hocc⟩ := h W
    exact ⟨K, hW, (occ_and_iff_occ0110 c K).2 hocc⟩

#print axioms occ_and_iff_occ0110
#print axioms occ_nand_never
#print axioms unbounded_and_iff_unbounded0110

end Rule30ForestBridge