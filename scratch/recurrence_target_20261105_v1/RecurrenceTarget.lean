import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
## The frozen recurrence obligation, named, with the V3 interface ready to accept it

Driver and coordinate, fixed exactly as specified:

    survivorDriver t  := zrow (Psi empty) t 1
    r k               := recon survivorDriver k 1

Frozen target:

    RecurrenceObligation := ∃ W0, ∀ W ≥ W0, ∃ K ≥ W,
                             (r (K+1), r (K+2), r (K+3)) = (false, true, false)

`cq01Empty_of_recurrence` is the V3 wrapper applied to it: it accepts
`RecurrenceObligation` and returns `CQ01Empty`. Nothing here proves
`RecurrenceObligation`; the file exists so the occurrence hypothesis has a
name, a fixed coordinate, and a compiled consumer.

Structural lemmas about `survivorDriver` that follow from the repository
(not from the forest):

    alt_even f s : alt f (2*s) = true          Rule30PeriodTwoSideways:69
    Psi_col R t  : zrow (Psi R) t 1 = alt (fun s => ! u R s) t     :291

so `survivorDriver (2*s) = true` **for every right half**, hence for `empty`.
That is a proved, driver-specific rigidity: the even indices of the driver are
forced, independent of `u empty`.
-/

namespace Rule30RecurrenceTarget

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-- The survivor's reconstruction driver: column `1` of `Psi empty`, across time. -/
abbrev survivorDriver : Nat → Bool := fun t => zrow (Psi empty) t 1

/-- **Proved rigidity (from `alt_even` + `Psi_col`).** Every even index of the driver is `true`,
    for any right half. No hypothesis on `u` is used. -/
theorem survivorDriver_even (R : Nat → Bool) (s : Nat) :
    zrow (Psi R) (2 * s) 1 = true := by
  rw [Psi_col]
  exact alt_even _ s

/-- The same statement for the survivor driver of `empty`. -/
theorem survivorDriver_self_even (s : Nat) : survivorDriver (2 * s) = true :=
  survivorDriver_even empty s

/-- **Depth 2 in closed form.** `recon d 2 t = xor (d (t+1)) (d t)`, straight from the
    definition with `recon d 0 t = false`. -/
theorem recon_two_eq (d : Nat → Bool) (t : Nat) :
    recon d 2 t = xor (d (t + 1)) (d t) := by
  show xor (recon d 1 (t + 1)) (recon d 1 t || recon d 0 t) = xor (d (t + 1)) (d t)
  have h1 : recon d 1 (t + 1) = d (t + 1) := rfl
  have h2 : recon d 1 t = d t := rfl
  have h0 : recon d 0 t = false := rfl
  rw [h1, h2, h0]
  cases d t <;> rfl

/-- **Consequence at even time.** Where the driver is `true`, depth `2` is the negation of the
    next driver value. Combined with `survivorDriver_self_even` this fixes `r` at depth 2 on
    every even time. -/
theorem recon_two_even (d : Nat → Bool) (s : Nat) (h : d (2 * s) = true) :
    recon d 2 (2 * s) = !(d (2 * s + 1)) := by
  rw [recon_two_eq, h]
  cases d (2 * s + 1) <;> rfl

/-- The frozen obligation, stated against `survivorDriver` only. -/
def RecurrenceObligation : Prop :=
  ∃ W0 : Nat, ∀ W : Nat, W0 ≤ W →
    ∃ K : Nat, W ≤ K ∧
      recon survivorDriver (K + 1) 1 = false ∧
      recon survivorDriver (K + 2) 1 = true ∧
      recon survivorDriver (K + 3) 1 = false

/-- Transfer: eventual witnesses at or beyond every cutoff refute `CQ01Empty`, given the
    `010`-forcing lemma. This is the audit's Link C with the cutoff made explicit. -/
theorem cq01Empty_of_recurrence_transfer
    (hforces : ∀ (a : Nat → Bool) (K : Nat),
      recon a (K + 1) 1 = false → recon a (K + 2) 1 = true →
      recon a (K + 3) 1 = false → recon a (K + 4) 0 = true)
    (W0 : Nat)
    (hocc : ∀ W : Nat, W0 ≤ W →
      ∃ K : Nat, W ≤ K ∧
        recon survivorDriver (K + 1) 1 = false ∧
        recon survivorDriver (K + 2) 1 = true ∧
        recon survivorDriver (K + 3) 1 = false) : CQ01Empty := by
  unfold CQ01Empty
  intro hfin
  obtain ⟨W, hW⟩ := hfin
  obtain ⟨K, _, h0, h1, h2⟩ := hocc (max W W0) (Nat.le_max_right W W0)
  have hblack : recon survivorDriver (K + 4) 0 = true := hforces _ K h0 h1 h2
  have hwhite : recon survivorDriver (K + 4) 0 = false := by
    show lam survivorDriver (K + 4) = false
    have hreal := (realization survivorDriver).2 (Psi empty) (fun t => rfl)
    have hlam : lam survivorDriver (K + 4) = Psi empty (K + 4) := by
      rw [← hreal]
      exact zrow_zero_of_pos (Psi empty) (by omega)
    rw [hlam]
    exact hW (K + 4) (by omega)
  rw [hwhite] at hblack
  exact Bool.noConfusion hblack

/-- **The V3 interface.** Accepts the frozen obligation, returns `CQ01Empty`.
    The occurrence hypothesis has a name and a fixed coordinate; nothing here proves it. -/
theorem cq01Empty_of_recurrence
    (hforces : ∀ (a : Nat → Bool) (K : Nat),
      recon a (K + 1) 1 = false → recon a (K + 2) 1 = true →
      recon a (K + 3) 1 = false → recon a (K + 4) 0 = true)
    (h : RecurrenceObligation) : CQ01Empty := by
  obtain ⟨W0, hW⟩ := h
  exact cq01Empty_of_recurrence_transfer hforces W0 hW

#print axioms survivorDriver_self_even
#print axioms recon_two_eq

#print axioms survivorDriver_self_even
#print axioms recon_two_eq
#print axioms recon_two_even
#print axioms cq01Empty_of_recurrence_transfer
#print axioms cq01Empty_of_recurrence

end Rule30RecurrenceTarget
