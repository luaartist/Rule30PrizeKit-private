import ErrorConnector_Section3_GeneralPeriodAndBlockTree

namespace Rule30DiagonalInversion
open Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
open Ruliology.CellularAutomata.Rule30Jen

/-!
## The rightward (non-permutive) side — where constraints live

Rule 30 over GF(2) is `a(t+1,c) = a(t,c-1) ⊕ a(t,c) ⊕ a(t,c+1) ⊕ a(t,c)·a(t,c+1)`.

Jacobian w.r.t. the LEFT cell  `a(t,c-1)`:  `1`      — bijective, so every leftward
    elimination has exactly one solution. **That is the ≤1 saturation.**
Jacobian w.r.t. the RIGHT cell `a(t,c+1)`:  `1 ⊕ a(t,c)` — vanishes when `a(t,c) = 1`.

So Rule 30 is left-permutive but **NOT right-permutive**. An earlier note in
`CENTER_WIRE_RESULTS.md` said "left- and right-permutive, symmetrically" — that was **wrong** and is
corrected here. The identity `cell t k = ¬cell (t+1) (k+1)` holds only in the forward direction and
only when `cell t k = true`; it is not an inverse.

Consequence: the rightward direction has *relational* structure — blackness creates constraints and
freedoms instead of determinations. Everything the repository's left-hand methods could produce was
"exactly one"; the rightward side is where `0` or `2` can appear.
-/

/-- **The rightward constraint, direction 1 (a determination).** When the cell to the right of the
    centre is white, the next value of the centre column is a function of the current one. -/
theorem right_white_determines (t : Nat) (hc : cell t 1 = false) :
    cell (t + 1) 1 = xor (cell t 0) (cell t 2) := by
  have step : cell (t + 1) 1 = rule (cell t 0) (cell t 1) (cell t 2) := rfl
  rw [step, hc]
  rfl

/-- **The rightward constraint, direction 2 (a rigid relation).** When the cell to the right of the
    centre is black, the next value of the centre column is **pinned to the negation of the centre
    cell**, and `cell t 2` becomes irrelevant. This is the non-permutivity: information in column 2
    is annihilated, and a relation between columns 0 and 1 is imposed instead. -/
theorem right_black_forces_next (t : Nat) (hc : cell t 1 = true) :
    cell (t + 1) 1 = !(cell t 0) := by
  have step : cell (t + 1) 1 = rule (cell t 0) (cell t 1) (cell t 2) := rfl
  rw [step, hc]
  rfl

/-- Independence of column 2 at a black cell: the value of `cell t 2` cannot be recovered from
    `cell (t+1) 1` and `cell t 0`, because both possible values of `cell t 2` give the same result.
    Stated as: the rightward map is 2-to-1 there. -/
theorem right_black_annihilates (t : Nat) (hc : cell t 1 = true) :
    rule (cell t 0) (cell t 1) false = rule (cell t 0) (cell t 1) true := by
  rw [hc]
  cases cell t 0 <;> rfl

/-- **A black cell in column 1 forces the centre column to alternate-negate one step later.**
    Under `hcenter` this is a relation entirely between the periodic driver and column 1. -/
theorem right_black_run_step {T P t : Nat}
    (hcenter : ∀ s, T ≤ s → cell (s + P) 0 = cell s 0)
    (hT : T ≤ t) (hc : cell t 1 = true) :
    cell (t + 1) 1 = !(cell (t + P) 0) := by
  rw [right_black_forces_next t hc, hcenter t hT]

#print axioms right_white_determines
#print axioms right_black_forces_next
#print axioms right_black_annihilates
#print axioms right_black_run_step

end Rule30DiagonalInversion