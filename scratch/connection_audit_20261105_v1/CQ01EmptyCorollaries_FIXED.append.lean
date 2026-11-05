/-!
## Append to `ConnectionLinks.lean`. Two repairs to `CQ01EmptyCorollaries.append.lean`.

The supplied supplement does not compile, and its failure mode is worse than a build
error: `boolean_forcing_closed` fails at `simp_all` (max recursion depth), which puts the
whole file in error-recovery, and every one of the six declarations then reports

    depends on axioms: [sorryAx]

so the five corollaries would *look* green in a summary while proving nothing. Both defects
are repaired below and the repair is verified by `lake env lean` (exit 0, no `sorryAx`).

REPAIR 1  `boolean_forcing_closed`: `cases ... <;> cases ... <;> simp_all` diverges.
          Replaced by explicit rewriting. Note the Boolean content is different from what
          the supplement's header implies: with `c = xor false (b || a)` we have
          `c = b || a` (NOT the negation), then `d = ¬(c || b) = ¬c` since `b ≤ c`, and
          `e = d || c = ¬c || c = true`. Confirmed by the proof, not assumed.

REPAIR 2  `cq01Empty_of_no_avoiding_tail`: `by_contra` is not available in this toolchain
          (core Lean 4, no Mathlib). Replaced by an explicit case split on `Classical.em`,
          which is also more informative than `by_contra` because it shows exactly where
          classicality is used.

Everything else in the supplement is kept as supplied: `recon_row1_010_forces_closed` with
its `rfl` unfoldings (these DO elaborate — `K + 2` with a numeral reduces), and V1–V4.
-/

namespace Rule30ConnectionAudit

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-- Boolean core. `c = b || a`, `d = ¬(c || b) = ¬c`, `e = d || c = true`. -/
private theorem boolean_forcing_closed (a b c d e : Bool)
    (h0 : c = xor false (b || a))
    (h1 : d = xor true (c || b))
    (h2 : e = xor false (d || c)) : e = true := by
  rw [h0] at h1
  rw [h1] at h2
  rw [h0] at h2
  rw [h2]
  cases a <;> cases b <;> rfl

/-- Re-derives the forcing fact inside this compilation unit, so no out-of-path scratch
    import is needed. `rfl` unfoldings of `recon` at `K + 2`, `K + 3`, `K + 4` elaborate. -/
theorem recon_row1_010_forces_closed (a : Nat → Bool) (K : Nat)
    (h0 : recon a (K + 1) 1 = false)
    (h1 : recon a (K + 2) 1 = true)
    (h2 : recon a (K + 3) 1 = false) :
    recon a (K + 4) 0 = true := by
  have hr0 : recon a (K + 2) 0 =
      xor (recon a (K + 1) 1) (recon a (K + 1) 0 || recon a K 0) := by rfl
  have hr1 : recon a (K + 3) 0 =
      xor (recon a (K + 2) 1) (recon a (K + 2) 0 || recon a (K + 1) 0) := by rfl
  have hr2 : recon a (K + 4) 0 =
      xor (recon a (K + 3) 1) (recon a (K + 3) 0 || recon a (K + 2) 0) := by rfl
  rw [h0] at hr0
  rw [h1] at hr1
  rw [h2] at hr2
  exact boolean_forcing_closed _ _ _ _ _ hr0 hr1 hr2

/-- The survivor's reconstruction driver: column `1` of `Psi empty`, read across time. -/
abbrev survivorDriver : Nat → Bool :=
  fun t => zrow (Psi empty) t 1

/-- **V1.** No `hforces` argument remains. Only the occurrence hypothesis. -/
theorem cq01Empty_of_unbounded010_closed
    (hocc : Unbounded010 survivorDriver) : CQ01Empty := by
  exact cq01Empty_of_unbounded_driver recon_row1_010_forces_closed hocc

/-- **V2.** Strict-cutoff occurrence hypothesis. -/
theorem cq01Empty_of_strict_occurrence
    (hocc : ∀ W : Nat, ∃ K : Nat, W < K ∧ Occurs010 survivorDriver K) : CQ01Empty := by
  apply cq01Empty_of_unbounded010_closed
  intro W
  obtain ⟨K, hK, ho⟩ := hocc W
  exact ⟨K, Nat.le_of_lt hK, ho⟩

/-- **V3.** Occurrences required only after a specified initial cutoff. -/
theorem cq01Empty_of_eventual_occurrence (W0 : Nat)
    (hocc : ∀ W : Nat, W0 ≤ W → ∃ K : Nat, W ≤ K ∧ Occurs010 survivorDriver K) :
    CQ01Empty := by
  apply cq01Empty_of_unbounded010_closed
  intro W
  obtain ⟨K, hK, ho⟩ := hocc (max W W0) (Nat.le_max_right W W0)
  exact ⟨K, Nat.le_trans (Nat.le_max_left W W0) hK, ho⟩

/-- **V4.** Cutoff-dependent search horizon; `F` need not be bounded. -/
theorem cq01Empty_of_search_horizon (F : Nat → Nat)
    (hocc : ∀ W : Nat, ∃ K : Nat,
      W ≤ K ∧ K ≤ F W ∧ Occurs010 survivorDriver K) : CQ01Empty := by
  apply cq01Empty_of_unbounded010_closed
  intro W
  obtain ⟨K, hK, _hF, ho⟩ := hocc W
  exact ⟨K, hK, ho⟩

/-- **V5.** No eventually avoiding tail. Repaired: explicit `Classical.em` split replaces
    the unavailable `by_contra`. -/
theorem cq01Empty_of_no_avoiding_tail
    (havoid : ¬ ∃ W : Nat, ∀ K : Nat, W ≤ K → ¬ Occurs010 survivorDriver K) :
    CQ01Empty := by
  apply cq01Empty_of_unbounded010_closed
  intro W
  cases Classical.em (∃ K : Nat, W ≤ K ∧ Occurs010 survivorDriver K) with
  | inl h => exact h
  | inr h =>
      exact absurd ⟨W, fun K hK ho => h ⟨K, hK, ho⟩⟩ havoid

#print axioms recon_row1_010_forces_closed
#print axioms cq01Empty_of_unbounded010_closed
#print axioms cq01Empty_of_strict_occurrence
#print axioms cq01Empty_of_eventual_occurrence
#print axioms cq01Empty_of_search_horizon
#print axioms cq01Empty_of_no_avoiding_tail

end Rule30ConnectionAudit