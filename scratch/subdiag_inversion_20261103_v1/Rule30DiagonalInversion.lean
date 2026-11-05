/-
Rule30DiagonalInversion — abstract diagonal-coordinate inversions for Rule 30.

Nothing in this file mentions `cell`. Everything is stated for an arbitrary
`D : Int → Nat → Bool` satisfying the exact diagonal recurrence
  `D k (t+1) = D (k-2) t ⊕ (D (k-1) t ∨ D k t)`,
which the bridge file discharges for the real diagram.

No imports: `omega`, `decide`, `cases` are all in scope in this toolchain.

Status of each phase is recorded in `README.md`. Phase 5 is speculative.
-/

namespace Rule30DiagonalInversion

/-- An abstract diagram equipped with the exact Rule 30 diagonal recurrence. -/
structure DiagonalRule30 (D : Int → Nat → Bool) : Prop where
  step_eq : ∀ (k : Int) (t : Nat),
    D k (t + 1) = xor (D (k - 2) t) (D (k - 1) t || D k t)

/-- Vertical periodicity defect of the column at offset `x` from the centre.
    `x = 0` is the centre column, `x = -1` is column `-1`. -/
def defect (D : Int → Nat → Bool) (P : Nat) (x : Int) (t : Nat) : Bool :=
  xor (D ((t : Int) + (P : Int) + x) (t + P)) (D ((t : Int) + x) t)

/-- Abstract fixed-sub-diagonal periodicity, mirroring the module's `SubdiagPeriodic`. -/
def DiagPeriodic (D : Int → Nat → Bool) (k : Int) (M t0 : Nat) : Prop :=
  ∀ t : Nat, t0 ≤ t → D k (t + M) = D k t

variable {D : Int → Nat → Bool}

/-! ### Bool helpers -/

theorem xor_eq_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

/-! ### Phase 1 — the five gated inversions -/

/-- 1. Unconditional inversion for the lower sub-diagonal `D (k-2) t`. -/
theorem diag_invert_lower (h : DiagonalRule30 D) (k : Int) (t : Nat) :
    D (k - 2) t = xor (D k (t + 1)) (D (k - 1) t || D k t) := by
  have hs := h.step_eq k t
  revert hs
  cases D k (t + 1) <;> cases D (k - 2) t <;> cases D (k - 1) t <;> cases D k t <;> decide

/-- 2. Transparent gate: when `D k t = false` the middle sub-diagonal inverts uniquely. -/
theorem diag_invert_mid_of_false (h : DiagonalRule30 D) (k : Int) (t : Nat)
    (hk : D k t = false) :
    D (k - 1) t = xor (D k (t + 1)) (D (k - 2) t) := by
  have hs := h.step_eq k t
  rw [hk] at hs
  revert hs
  cases D k (t + 1) <;> cases D (k - 2) t <;> cases D (k - 1) t <;> decide

/-- 3. Clamped gate: when `D k t = true` the middle term drops out entirely. -/
theorem diag_clamp_lower_of_true (h : DiagonalRule30 D) (k : Int) (t : Nat)
    (hk : D k t = true) :
    D (k - 2) t = !(D k (t + 1)) := by
  have hs := h.step_eq k t
  rw [hk] at hs
  revert hs
  cases D k (t + 1) <;> cases D (k - 2) t <;> cases D (k - 1) t <;> decide

/-- 4. Synchronizing reset: when `D (k-1) t = true` the state `D k t` is erased. -/
theorem diag_reset_of_mid_true (h : DiagonalRule30 D) (k : Int) (t : Nat)
    (hmid : D (k - 1) t = true) :
    D k (t + 1) = !(D (k - 2) t) := by
  have hs := h.step_eq k t
  rw [hmid] at hs
  revert hs
  cases D k (t + 1) <;> cases D (k - 2) t <;> cases D k t <;> decide

/-- 5. Affine parity toggle: when `D (k-1) t = false`, `D k` evolves by pure XOR. -/
theorem diag_toggle_of_mid_false (h : DiagonalRule30 D) (k : Int) (t : Nat)
    (hmid : D (k - 1) t = false) :
    D k (t + 1) = xor (D k t) (D (k - 2) t) := by
  have hs := h.step_eq k t
  rw [hmid] at hs
  revert hs
  cases D k (t + 1) <;> cases D (k - 2) t <;> cases D k t <;> decide

/-! ### Phase 2 — the defect recurrence -/

/-- Column `c` eventually periodic with period `P` from `T`, restated as its defect vanishing. -/
theorem colPeriodic_iff_defect_zero (D : Int → Nat → Bool) (c : Int) (P T : Nat) :
    (∀ t : Nat, T ≤ t → D ((t : Int) + (P : Int) + c) (t + P) = D ((t : Int) + c) t) ↔
      (∀ t : Nat, T ≤ t → defect D P c t = false) := by
  constructor
  · intro h t ht
    show xor (D ((t : Int) + (P : Int) + c) (t + P)) (D ((t : Int) + c) t) = false
    rw [xor_eq_false_iff]
    exact h t ht
  · intro h t ht
    have hh : xor (D ((t : Int) + (P : Int) + c) (t + P)) (D ((t : Int) + c) t) = false := h t ht
    rw [xor_eq_false_iff] at hh
    exact hh

/-! ### Phase 4 — cross-diagonal locking -/

/-- Bridge B, bare form. A Boolean tautology; content-free on its own. -/
theorem center_period_iff_cross_diag_eq_fixed_diag (D : Int → Nat → Bool) (P t : Nat) :
    (D ((t : Int) + (P : Int)) (t + P) = D (t : Int) t) ↔
      (xor (D ((t : Int) + (P : Int)) (t + P)) (D (t : Int) (t + P)) =
       xor (D (t : Int) (t + P)) (D (t : Int) t)) := by
  constructor
  · intro h
    rw [h]
    cases D (t : Int) t <;> cases D (t : Int) (t + P) <;> decide
  · intro h
    revert h
    cases D ((t : Int) + (P : Int)) (t + P) <;>
      cases D (t : Int) (t + P) <;> cases D (t : Int) t <;> decide

/-- The usable form: `P` is a period of sub-diagonal `t`, so the fixed-diagonal shift vanishes. -/
theorem cross_diag_locking_of_diagPeriodic (D : Int → Nat → Bool) (P t Tt : Nat)
    (hM : DiagPeriodic D (t : Int) P Tt) (ht : Tt ≤ t) :
    (D ((t : Int) + (P : Int)) (t + P) = D (t : Int) (t + P)) ↔
      D ((t : Int) + (P : Int)) (t + P) = D (t : Int) t := by
  have hshift : D (t : Int) (t + P) = D (t : Int) t := hM t ht
  constructor
  · intro h1
    rwa [hshift] at h1
  · intro h2
    rwa [hshift]

/-! ### The architecture's solvency condition, with the rigidity constant as a parameter

Let `c` be the rigidity constant: the module's `bandAgree_imp_add_twenty_five_lt` is the case
`c = 25` of "`BandAgree W t u` forces `u > W + c`". To refute a periodic centre we must produce two
pool elements that agree at some width `W`, i.e. `W ≥ u − c`.

Only one mechanism *produces* agreement from the centre: the signed left triangle, whose reach is a
true-run length. `run_length_le_period_sub_one` caps that at `P − 1`.

Take the cheapest possible demand: the smallest pool element above `t0`. Its distance from `t0` is
`g ≥ P`. Then demand is `t0 + g − c` against reach `P − 1`, and this is impossible to satisfy as soon
as `c ≤ t0`. -/

theorem demand_exceeds_reach_of_le_rigidity {t0 P c g : Nat}
    (hP : 0 < P) (hg : P ≤ g) (hct : c ≤ t0) :
    ¬ (t0 + g - c ≤ P - 1) := by
  omega

/-- The shortfall, exactly: demand minus reach is at least `t0 − c + 1`. **`P` and `K` do not
    appear.** The pool's two parameters cancel: growing `K` raises `U` and the demand together,
    and growing `P` raises the reach and the demand together. -/
theorem rigidity_shortfall_of_demand (t0 P c g : Nat)
    (hP : 0 < P) (hg : P ≤ g) (hct : c ≤ t0) :
    P - 1 + (t0 - c + 1) ≤ t0 + g - c := by
  omega

#print axioms demand_exceeds_reach_of_le_rigidity
#print axioms rigidity_shortfall_of_demand
#print axioms diag_invert_lower
#print axioms diag_invert_mid_of_false
#print axioms diag_clamp_lower_of_true
#print axioms diag_reset_of_mid_true
#print axioms diag_toggle_of_mid_false
#print axioms center_period_iff_cross_diag_eq_fixed_diag
#print axioms cross_diag_locking_of_diagPeriodic

end Rule30DiagonalInversion
