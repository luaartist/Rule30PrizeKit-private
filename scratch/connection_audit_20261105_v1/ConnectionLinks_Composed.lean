import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
## Connection audit: does the AND-bridge reach `CQ01Empty`?

This file proves the links that DO hold, and isolates the one that does not.

Objects, quoted from source with provenance:

    FinSupp L        := ∃ W, ∀ k, W < k → L k = false            Rule30ZeroBoundary:168
    recon a 0 t      = false                                     Rule30ZeroBoundary:507
    recon a 1 t      = a t
    recon a (k+2) t  = xor (recon a (k+1) (t+1)) (recon a (k+1) t || recon a k t)
    lam a k          := recon a k 0                              Rule30ZeroBoundary:517
    zrow_zero_of_pos : 1 ≤ k → zrow L 0 k = L k                  Rule30ZeroBoundary:74
    realization a    : (∀ t, zrow (lam a) t 1 = a t) ∧
                       ∀ L, (∀ t, zrow L t 1 = a t) → zrow L 0 = lam a   Rule30ZeroBoundary:551
    u R s            := drv altCol R (2*s+1) 1                   ...Sideways:280
    Psi R            := Theta (fun s => ! u R s)                 ...Sideways:283
    empty            := fun _ => false                           ...Sideways:459
    CQ01Empty        := ¬ FinSupp (Psi empty)                    ...Sideways:463

The original occurrence predicate (my scratch, Local010Forcing:120):

    Occurs010 a K  := recon a (K+1) 1 = false ∧ recon a (K+2) 1 = true
                      ∧ recon a (K+3) 1 = false

**Note the coordinate**: `Occurs010` varies DEPTH at fixed TIME 1. It is *not* a predicate on
the sequence `a`; it is a predicate on the reconstruction of `a`. This is the distinction the
earlier report blurred.
-/

namespace Rule30ConnectionAudit

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-- Row 0 has finite support with cutoff `W` (same definition as `Local010Forcing:116`). -/
def RowZeroFinite (a : Nat → Bool) (W : Nat) : Prop :=
  ∀ k, W < k → recon a k 0 = false

/-- Row-1 `010` at offset `K` — depths `K+1, K+2, K+3` at **fixed time 1**
    (same definition as `Local010Forcing:120`). -/
def Occurs010 (a : Nat → Bool) (K : Nat) : Prop :=
  recon a (K + 1) 1 = false ∧ recon a (K + 2) 1 = true ∧ recon a (K + 3) 1 = false

/-- Row-1 `010` occurs arbitrarily deep (same definition as `Local010Forcing:124`). -/
def Unbounded010 (a : Nat → Bool) : Prop :=
  ∀ W : Nat, ∃ K : Nat, W ≤ K ∧ Occurs010 a K

/-! ### Link A — the reconstruction driver of the survivor IS the survivor

This is the identification the previous report assumed and did not prove. It uses
`realization` (every start realizing column `-1` equals `lam`) and `zrow_zero_of_pos`
(time 0 is the start, away from depth 0).

It is proved for *any* right half `R`, in particular `R = empty`. -/

/-- **Link A.** The `lam`-start reconstructed from the survivor's own column `-1` is the survivor
    itself, at every depth `≥ 1`. Since `FinSupp` only quantifies over large `k`, depth 0 is
    irrelevant and is not needed. -/
theorem lam_driver_eq_psi (R : Nat → Bool) :
    ∀ k, 1 ≤ k → lam (fun t => zrow (Psi R) t 1) k = Psi R k := by
  intro k hk
  have hreal := (realization (fun t => zrow (Psi R) t 1)).2 (Psi R) (fun t => rfl)
  rw [← hreal]
  exact zrow_zero_of_pos (Psi R) hk

/-! ### Link B — `RowZeroFinite` is exactly `FinSupp` of `lam`

`lam a k = recon a k 0` definitionally, so this is a re-association, not new mathematics. -/

theorem finSupp_lam_iff (a : Nat → Bool) :
    FinSupp (lam a) ↔ ∃ W, RowZeroFinite a W := by
  constructor
  · rintro ⟨W, hW⟩
    exact ⟨W, fun k hk => hW k hk⟩
  · rintro ⟨W, hW⟩
    exact ⟨W, fun k hk => hW k hk⟩

/-! ### Link C — the conditional chain to `CQ01Empty`

The `010`-forcing lemma (`recon a (K+1) 1 = false → recon a (K+2) 1 = true →
recon a (K+3) 1 = false → recon a (K+4) 0 = true`) is proved at
`scratch/sideways_reset_words_20261104_v1/Local010Forcing.lean:89` as `recon_row1_010_forces`.
That file lives in `scratch/` on no lake path, so it cannot be imported here; it is therefore
carried as an explicit named hypothesis rather than restated or assumed. It is **not** an open
obligation — it is a proved theorem that is merely out of import scope.

`Link C` shows: given that lemma, `Unbounded010` of the survivor's own driver refutes
`RowZeroFinite`, hence (via Link B and Link A) refutes `FinSupp (Psi empty)` = `CQ01Empty`. -/

/-- **Link C.** If the survivor's own reconstruction driver has unbounded row-1 `010`, and the
    `010`-forcing lemma holds (proved at `Local010Forcing:89`, out of import scope), then
    `CQ01Empty`. Nothing here assumes the conclusion: the occurrence hypothesis is about the
    *driver*, the conclusion is about `FinSupp (Psi empty)`, and Links A and B are the bridge. -/
theorem cq01Empty_of_unbounded_driver
    (hforces : ∀ (a : Nat → Bool) (K : Nat),
      recon a (K + 1) 1 = false → recon a (K + 2) 1 = true →
      recon a (K + 3) 1 = false → recon a (K + 4) 0 = true)
    (hocc : Unbounded010 (fun t => zrow (Psi empty) t 1)) :
    CQ01Empty := by
  unfold CQ01Empty
  intro hfin
  obtain ⟨W, hW⟩ := hfin
  -- W-th cutoff gives a witness K >= W
  obtain ⟨K, hKW, h0, h1, h2⟩ := hocc W
  -- the forcing lemma contradicts finiteness of row 0
  have hblack : recon (fun t => zrow (Psi empty) t 1) (K + 4) 0 = true :=
    hforces _ K h0 h1 h2
  have hwhite : recon (fun t => zrow (Psi empty) t 1) (K + 4) 0 = false := by
    show lam (fun t => zrow (Psi empty) t 1) (K + 4) = false
    rw [lam_driver_eq_psi empty (K + 4) (by omega)]
    exact hW (K + 4) (by omega)
  rw [hwhite] at hblack
  exact Bool.noConfusion hblack

end Rule30ConnectionAudit
#print axioms Rule30ConnectionAudit.lam_driver_eq_psi
#print axioms Rule30ConnectionAudit.finSupp_lam_iff
#print axioms Rule30ConnectionAudit.cq01Empty_of_unbounded_driver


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