/-!
Rule30DiagonalInversion — abstract diagonal-coordinate inversions for Rule 30.

Standalone Lean 4.35.0 module with no imports, containing Phases 1–4 + 5a:
- Phase 1: 5 gated diagonal inversions (`diag_invert_lower`, `diag_invert_mid_of_false`,
  `diag_clamp_lower_of_true`, `diag_reset_of_mid_true`, `diag_toggle_of_mid_false`)
- Phase 2: `colPeriodic_iff_defect_zero`, `defect_col_neg2_step`
- Phase 3: `defect_step_general`, `defect_zero_induction`, `defect_left_boundary_true`,
  `two_column_aperiodicity`
- Phase 4: `center_period_iff_cross_diag_eq_fixed_diag`, `cross_diag_locking_of_diagPeriodic`
- Phase 5a: `clamp_gate_annihilates`

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`, zero `Classical.choice`.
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

/-- Abstract fixed-sub-diagonal periodicity. -/
def DiagPeriodic (D : Int → Nat → Bool) (k : Int) (M t0 : Nat) : Prop :=
  ∀ t : Nat, t0 ≤ t → D k (t + M) = D k t

variable {D : Int → Nat → Bool}

/-! ### Bool helpers -/

theorem xor_eq_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem defect_step_bool (a1 a0 b1 b0 c : Bool) :
    xor (xor a1 (b1 || c)) (xor a0 (b0 || c)) =
      xor (xor a1 a0) (xor b1 b0 && !c) := by
  cases a1 <;> cases a0 <;> cases b1 <;> cases b0 <;> cases c <;> rfl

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
    exact (xor_eq_false_iff _ _).2 (h t ht)
  · intro h t ht
    exact (xor_eq_false_iff _ _).1 (h t ht)

/-! ### Phase 3 — defect propagation and the boundary contradiction -/

/-- General-`m` defect recurrence with explicit vanishing inner defect `hinner`. -/
theorem defect_step_general (h : DiagonalRule30 D) (P m t : Nat)
    (hcenter : D ((t : Int) + (P : Int)) (t + P) = D (t : Int) t)
    (hinner : defect D P (-((m : Int) - 1)) t = false) :
    defect D P (-((m : Int) + 1)) t =
      xor (defect D P (-(m : Int)) (t + 1))
          (defect D P (-(m : Int)) t && !(D ((t : Int) - (m : Int) + 1) t)) := by
  let _ := hcenter
  have hcEq :
      D ((t : Int) + (P : Int) - (m : Int) + 1) (t + P) =
        D ((t : Int) - (m : Int) + 1) t := by
    have hi : xor (D ((t : Int) + (P : Int) + (-((m : Int) - 1))) (t + P))
                  (D ((t : Int) + (-((m : Int) - 1))) t) = false := hinner
    have hk1 : (t : Int) + (P : Int) + (-((m : Int) - 1)) =
        (t : Int) + (P : Int) - (m : Int) + 1 := by omega
    have hk0 : (t : Int) + (-((m : Int) - 1)) = (t : Int) - (m : Int) + 1 := by omega
    rw [hk1, hk0] at hi
    exact (xor_eq_false_iff _ _).1 hi
  have hl1 := diag_invert_lower h ((t : Int) + (P : Int) - (m : Int) + 1) (t + P)
  have hl0 := diag_invert_lower h ((t : Int) - (m : Int) + 1) t
  have idxL1 : (t : Int) + (P : Int) + (-((m : Int) + 1)) =
      ((t : Int) + (P : Int) - (m : Int) + 1) - 2 := by omega
  have idxL0 : (t : Int) + (-((m : Int) + 1)) =
      ((t : Int) - (m : Int) + 1) - 2 := by omega
  have idxR1k : ((t + 1 : Nat) : Int) + (P : Int) + (-(m : Int)) =
      (t : Int) + (P : Int) - (m : Int) + 1 := by omega
  have idxR1t : (t + 1) + P = t + P + 1 := by omega
  have idxR0k : ((t + 1 : Nat) : Int) + (-(m : Int)) = (t : Int) - (m : Int) + 1 := by omega
  have idxM1 : (t : Int) + (P : Int) + (-(m : Int)) =
      ((t : Int) + (P : Int) - (m : Int) + 1) - 1 := by omega
  have idxM0 : (t : Int) + (-(m : Int)) = ((t : Int) - (m : Int) + 1) - 1 := by omega
  unfold defect
  rw [idxL1, idxL0, hl1, hl0, hcEq, idxR1k, idxR1t, idxR0k, idxM1, idxM0]
  exact defect_step_bool _ _ _ _ _

/-- Column `-2` defect step (`m = 1` specialization of `defect_step_general`). -/
theorem defect_col_neg2_step (h : DiagonalRule30 D) (P t : Nat)
    (hcenter : D ((t : Int) + (P : Int)) (t + P) = D (t : Int) t) :
    defect D P (-2) t =
      xor (defect D P (-1) (t + 1)) (defect D P (-1) t && !(D (t : Int) t)) := by
  have hinner : defect D P (-((1 : Nat) - 1 : Int)) t = false := by
    unfold defect
    have hz1 : (t : Int) + (P : Int) + (-(((1 : Nat) : Int) - 1)) = (t : Int) + (P : Int) := by
      omega
    have hz0 : (t : Int) + (-(((1 : Nat) : Int) - 1)) = (t : Int) := by omega
    rw [hz1, hz0]
    exact (xor_eq_false_iff _ _).2 hcenter
  have hs := defect_step_general h P 1 t hcenter hinner
  have h2 : (-(((1 : Nat) : Int) + 1)) = (-2 : Int) := by omega
  have h1 : (-((1 : Nat) : Int)) = (-1 : Int) := by omega
  have h0 : (t : Int) - ((1 : Nat) : Int) + 1 = (t : Int) := by omega
  rw [h2, h1, h0] at hs
  exact hs

/-- Induction to the left boundary; the inner defect is supplied by the induction hypothesis. -/
theorem defect_zero_induction (h : DiagonalRule30 D) (P T0 : Nat)
    (hcenter : ∀ t : Nat, T0 ≤ t → D ((t : Int) + (P : Int)) (t + P) = D (t : Int) t)
    (hleft : ∀ t : Nat, T0 ≤ t → t ≤ 2 * T0 + P → defect D P (-1) t = false) :
    ∀ m : Nat, m ≤ T0 + P → defect D P (-(m : Int)) T0 = false := by
  have pairInv : ∀ m : Nat,
      (∀ t : Nat, T0 ≤ t → t + m ≤ 2 * T0 + P → defect D P (-(m : Int)) t = false) ∧
      (∀ t : Nat, T0 ≤ t → t + (m + 1) ≤ 2 * T0 + P →
        defect D P (-((m + 1 : Nat) : Int)) t = false) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun t ht _ => ?_, fun t ht hle => ?_⟩
      · unfold defect
        simp only [Int.natCast_zero, Int.neg_zero, Int.add_zero]
        exact (xor_eq_false_iff _ _).2 (hcenter t ht)
      · have h1 : -((0 + 1 : Nat) : Int) = (-1 : Int) := by omega
        rw [h1]
        exact hleft t ht (by omega)
    | succ m ih =>
      refine ⟨ih.2, fun t ht hle => ?_⟩
      have hinner : defect D P (-(((m + 1 : Nat) : Int) - 1)) t = false := by
        have hidx : -(((m + 1 : Nat) : Int) - 1) = -(m : Int) := by omega
        rw [hidx]
        exact ih.1 t ht (by omega)
      have hs := defect_step_general h P (m + 1) t (hcenter t ht) hinner
      have hm2 : -((m + 1 + 1 : Nat) : Int) = -(((m + 1 : Nat) : Int) + 1) := by omega
      have ha1 : defect D P (-((m + 1 : Nat) : Int)) (t + 1) = false :=
        ih.2 (t + 1) (by omega) (by omega)
      have ha0 : defect D P (-((m + 1 : Nat) : Int)) t = false :=
        ih.2 t ht (by omega)
      rw [hm2, hs, ha1, ha0]
      rfl
  intro m hm
  exact (pairInv m).1 T0 (Nat.le_refl T0) (by omega)

/-- The boundary collides: `D 0 (T0+P)` is the left cone edge (true), `D (-P) T0` is
    outside the cone (false). -/
theorem defect_left_boundary_true (P T0 : Nat)
    (hedge : D 0 (T0 + P) = true) (hout : D (-(P : Int)) T0 = false) :
    defect D P (-((T0 + P : Nat) : Int)) T0 = true := by
  unfold defect
  have hL : (T0 : Int) + (P : Int) + (-((T0 + P : Nat) : Int)) = 0 := by omega
  have hR : (T0 : Int) + (-((T0 + P : Nat) : Int)) = -(P : Int) := by omega
  rw [hL, hR, hedge, hout]
  rfl

private theorem defect_mul_zero (D : Int → Nat → Bool) (M T0 : Nat) (x : Int)
    (hdef : ∀ t : Nat, T0 ≤ t → defect D M x t = false) :
    ∀ k t : Nat, T0 ≤ t → defect D (k * M) x t = false := by
  intro k
  induction k with
  | zero =>
    intro t _
    unfold defect
    have hz1 : (t : Int) + ((0 * M : Nat) : Int) + x = (t : Int) + x := by simp
    have hz2 : t + 0 * M = t := by simp
    rw [hz1, hz2]
    exact (xor_eq_false_iff _ _).2 rfl
  | succ k ih =>
    intro t ht
    have hstep := (xor_eq_false_iff _ _).1 (hdef (t + k * M) (by omega))
    have hprev := (xor_eq_false_iff _ _).1 (ih t ht)
    unfold defect
    have hidx : (t : Int) + (((k + 1) * M : Nat) : Int) + x =
        ((t + k * M : Nat) : Int) + (M : Int) + x := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have htidx : t + (k + 1) * M = (t + k * M) + M := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hprev_idx : ((t + k * M : Nat) : Int) + x = (t : Int) + ((k * M : Nat) : Int) + x := by
      omega
    rw [hidx, htidx, hstep, hprev_idx, hprev]
    exact (xor_eq_false_iff _ _).2 rfl

/-- Elementary two-column aperiodicity: centre eventually periodic AND column `-1` eventually
    periodic is impossible. Uses common period `L = (T0 + 1) * P * Q` so `T0 < L` holds
    unconditionally. -/
theorem two_column_aperiodicity (h : DiagonalRule30 D) {P Q T0 : Nat}
    (hP : 0 < P) (hQ : 0 < Q)
    (hcentre : ∀ t : Nat, T0 ≤ t → defect D P 0 t = false)
    (hleft : ∀ t : Nat, T0 ≤ t → defect D Q (-1) t = false)
    (hedge : ∀ m : Nat, D 0 m = true)
    (hout : ∀ (c : Int) (t : Nat), c < -(t : Int) → D c t = false) :
    False := by
  let L : Nat := (T0 + 1) * P * Q
  have hPQ : 1 ≤ P * Q := Nat.mul_pos hP hQ
  have hTL : T0 < L := by
    have hmul : T0 + 1 ≤ (T0 + 1) * (P * Q) := Nat.le_mul_of_pos_right (T0 + 1) hPQ
    have hAssoc : (T0 + 1) * (P * Q) = L := (Nat.mul_assoc (T0 + 1) P Q).symm
    omega
  have hL_centre : ∀ t : Nat, T0 ≤ t → D ((t : Int) + (L : Int)) (t + L) = D (t : Int) t := by
    intro t ht
    have hmul : L = ((T0 + 1) * Q) * P := by
      show (T0 + 1) * P * Q = (T0 + 1) * Q * P
      rw [Nat.mul_assoc, Nat.mul_comm P Q, ← Nat.mul_assoc]
    have hd := defect_mul_zero D P T0 0 hcentre ((T0 + 1) * Q) t ht
    rw [← hmul] at hd
    unfold defect at hd
    have h1 : (t : Int) + (L : Int) + 0 = (t : Int) + (L : Int) := by omega
    have h2 : (t : Int) + 0 = (t : Int) := by omega
    rw [h1, h2] at hd
    exact (xor_eq_false_iff _ _).1 hd
  have hL_left : ∀ t : Nat, T0 ≤ t → t ≤ 2 * T0 + L → defect D L (-1) t = false := by
    intro t ht _
    have hmul : L = ((T0 + 1) * P) * Q := rfl
    have hd := defect_mul_zero D Q T0 (-1) hleft ((T0 + 1) * P) t ht
    rwa [← hmul] at hd
  have hZero : defect D L (-((T0 + L : Nat) : Int)) T0 = false :=
    defect_zero_induction h L T0 hL_centre hL_left (T0 + L) (Nat.le_refl (T0 + L))
  have hTrue : defect D L (-((T0 + L : Nat) : Int)) T0 = true :=
    defect_left_boundary_true L T0 (hedge (T0 + L)) (hout (-(L : Int)) T0 (by omega))
  rw [hZero] at hTrue
  exact Bool.noConfusion hTrue

/-! ### Phase 4 — cross-diagonal locking -/

/-- Bridge B, bare form. A Boolean tautology. -/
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

/-- Usable form: `P` is a period of sub-diagonal `t`, so the fixed-diagonal shift vanishes. -/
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

/-! ### Phase 5a — clamping gate -/

/-- 5a. At a time the centre is true, the column-`-1` defect is annihilated outright,
    so the `-2` defect equals the next `-1` defect. -/
theorem clamp_gate_annihilates (h : DiagonalRule30 D) (P t : Nat)
    (hcenter : D ((t : Int) + (P : Int)) (t + P) = D (t : Int) t)
    (hct : D (t : Int) t = true) :
    defect D P (-2) t = defect D P (-1) (t + 1) := by
  rw [defect_col_neg2_step h P t hcenter, hct]
  cases defect D P (-1) (t + 1) <;> cases defect D P (-1) t <;> rfl

/-! ### Axiom audit -/

#print axioms diag_invert_lower
#print axioms diag_invert_mid_of_false
#print axioms diag_clamp_lower_of_true
#print axioms diag_reset_of_mid_true
#print axioms diag_toggle_of_mid_false
#print axioms colPeriodic_iff_defect_zero
#print axioms defect_col_neg2_step
#print axioms defect_step_general
#print axioms defect_zero_induction
#print axioms defect_left_boundary_true
#print axioms two_column_aperiodicity
#print axioms center_period_iff_cross_diag_eq_fixed_diag
#print axioms cross_diag_locking_of_diagPeriodic
#print axioms clamp_gate_annihilates

end Rule30DiagonalInversion
