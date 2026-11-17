import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
PackedReconWindowProbe — Lean 4.35.0 formalization accompanying `packed_recon_probe.wls`.

Proves (with zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`,
and zero `Classical.choice`):
1. Exact equivalence between the packed bitwise temporal step
   `packedStepBV wPrev wCurr = (wCurr >>> 1) ^^^ (wCurr ||| wPrev)` on `BitVec N`
   and the scalar reconstruction `Rule30ZeroBoundary.recon` (and generalized 2-column `recon2`
   matching `Rule30Jen.cell`), plus the OR-clamping-gate law.
2. The exact `010` clamp-forcing lemma at row 1 (and arbitrary row `t + 1`) for `recon`,
   `packedReconBV`, and `recon2`, plus the Rule 30 row-1 `010` impossibility corollary
   matching Wolfram's `row1_010_count_actual_rule30 = 0`.
3. Concrete finite-window `windowWeight` bounds (length upper bound, append additivity,
   cone-edge lower bounds `≥ 1` / `≥ 2`, and kernel refutation of time-invariance at `k = 1`)
   and `k = P` slack-horizon pair bounds (`U - 25 - P` forcing `u = U` and exact early-collapse
   verification for `(54, 3, 4)` + 14-config arithmetic check matching Wolfram).
-/

namespace MutagenPyramidRecon

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30ZeroBoundary

/-! ## 1. Packed Bitwise Temporal Step & Scalar `recon` / `cell` Equivalence -/

/-- Packed temporal-column inverse step matching Wolfram:
    `W_{k+2} = BitXor[BitShiftRight[W_{k+1}, 1], BitOr[W_{k+1}, W_k]]`. -/
def packedStepBV {N : Nat} (wPrev wCurr : BitVec N) : BitVec N :=
  (wCurr >>> 1) ^^^ (wCurr ||| wPrev)

/-- Single-step bitwise equivalence on `BitVec N` at every bit `t`. -/
theorem packedStepBV_getLsbD {N : Nat} (wPrev wCurr : BitVec N) (t : Nat) :
    (packedStepBV wPrev wCurr).getLsbD t =
      xor (wCurr.getLsbD (t + 1)) (wCurr.getLsbD t || wPrev.getLsbD t) := by
  unfold packedStepBV
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, Nat.add_comm 1 t]

/-- OR-clamping-gate law: whenever `(wCurr ||| wPrev)` has bit `t` equal to `true`,
    `packedStepBV` simply inverts `wCurr` at `t + 1`. -/
theorem packedStepBV_clamp_of_or {N : Nat} (wPrev wCurr : BitVec N) (t : Nat)
    (hor : (wCurr.getLsbD t || wPrev.getLsbD t) = true) :
    (packedStepBV wPrev wCurr).getLsbD t = !(wCurr.getLsbD (t + 1)) := by
  rw [packedStepBV_getLsbD, hor]
  cases wCurr.getLsbD (t + 1) <;> rfl

/-- Transparent toggle law: when both `wCurr` and `wPrev` are `false` at `t`,
    `packedStepBV` copies `wCurr` at `t + 1`. -/
theorem packedStepBV_toggle_of_nor {N : Nat} (wPrev wCurr : BitVec N) (t : Nat)
    (hCurr : wCurr.getLsbD t = false) (hPrev : wPrev.getLsbD t = false) :
    (packedStepBV wPrev wCurr).getLsbD t = wCurr.getLsbD (t + 1) := by
  rw [packedStepBV_getLsbD, hCurr, hPrev]
  cases wCurr.getLsbD (t + 1) <;> rfl

/-- Iterated packed ZBL reconstruction (`W_0 = 0`, `W_1 = aVec`). -/
def packedReconBV {N : Nat} (aVec : BitVec N) : Nat → BitVec N
  | 0 => 0#N
  | 1 => aVec
  | k + 2 => packedStepBV (packedReconBV aVec k) (packedReconBV aVec (k + 1))

/-- Unconditional equivalence between `packedReconBV` on `BitVec N` and `Rule30ZeroBoundary.recon`. -/
theorem packedReconBV_eq_recon {N : Nat} (aVec : BitVec N) :
    ∀ k t : Nat, (packedReconBV aVec k).getLsbD t = recon (fun i => aVec.getLsbD i) k t := by
  have pairEq : ∀ k : Nat,
      (∀ t : Nat, (packedReconBV aVec k).getLsbD t = recon (fun i => aVec.getLsbD i) k t) ∧
      (∀ t : Nat, (packedReconBV aVec (k + 1)).getLsbD t =
        recon (fun i => aVec.getLsbD i) (k + 1) t) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun t => ?_, fun t => ?_⟩
      · simp [packedReconBV, recon]
      · simp [packedReconBV, recon]
    | succ k ih =>
      refine ⟨ih.2, fun t => ?_⟩
      show (packedStepBV (packedReconBV aVec k) (packedReconBV aVec (k + 1))).getLsbD t =
        recon (fun i => aVec.getLsbD i) (k + 2) t
      rw [packedStepBV_getLsbD, recon_two, ih.2 (t + 1), ih.2 t, ih.1 t]
  exact fun k t => (pairEq k).1 t

/-- Agreement on `[0, N)` between `aVec : BitVec N` and an infinite driver `a : Nat → Bool`
    transfers to all in-horizon bits `t + k < N`. -/
theorem packedReconBV_agree_prefix {N : Nat} (aVec : BitVec N) (a : Nat → Bool)
    (hagree : ∀ i : Nat, i < N → aVec.getLsbD i = a i) :
    ∀ k t : Nat, t + k < N → (packedReconBV aVec k).getLsbD t = recon a k t := by
  intro k t hbound
  rw [packedReconBV_eq_recon]
  exact recon_local k t (fun j hj => hagree (t + j) (by omega))

/-- Generalized 2-column temporal-column inverse recurrence (covers both ZBL `c0 = 0` and
    exact Rule 30 where `c0 = col 0`, `c1 = col (-1)`). -/
def recon2 (c0 c1 : Nat → Bool) : Nat → Nat → Bool
  | 0, t => c0 t
  | 1, t => c1 t
  | k + 2, t => xor (recon2 c0 c1 (k + 1) (t + 1)) (recon2 c0 c1 (k + 1) t || recon2 c0 c1 k t)

theorem recon2_two (c0 c1 : Nat → Bool) (k t : Nat) :
    recon2 c0 c1 (k + 2) t =
      xor (recon2 c0 c1 (k + 1) (t + 1)) (recon2 c0 c1 (k + 1) t || recon2 c0 c1 k t) := by
  rw [recon2]

theorem recon2_zero_eq_recon (a : Nat → Bool) :
    ∀ k t : Nat, recon2 (fun _ => false) a k t = recon a k t := by
  have pairEq : ∀ k : Nat,
      (∀ t : Nat, recon2 (fun _ => false) a k t = recon a k t) ∧
      (∀ t : Nat, recon2 (fun _ => false) a (k + 1) t = recon a (k + 1) t) := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k ih =>
      refine ⟨ih.2, fun t => ?_⟩
      rw [recon2_two, recon_two, ih.2 (t + 1), ih.2 t, ih.1 t]
  exact fun k t => (pairEq k).1 t

theorem recon2_local {c0 c1 c0' c1' : Nat → Bool} :
    ∀ k t : Nat,
      (∀ i : Nat, t ≤ i → i ≤ t + k → c0 i = c0' i ∧ c1 i = c1' i) →
      recon2 c0 c1 k t = recon2 c0' c1' k t := by
  have pairEq : ∀ k : Nat,
      (∀ t : Nat,
        (∀ i : Nat, t ≤ i → i ≤ t + k → c0 i = c0' i ∧ c1 i = c1' i) →
        recon2 c0 c1 k t = recon2 c0' c1' k t) ∧
      (∀ t : Nat,
        (∀ i : Nat, t ≤ i → i ≤ t + (k + 1) → c0 i = c0' i ∧ c1 i = c1' i) →
        recon2 c0 c1 (k + 1) t = recon2 c0' c1' (k + 1) t) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun t h => (h t (Nat.le_refl t) (by omega)).1,
              fun t h => (h t (Nat.le_refl t) (by omega)).2⟩
    | succ k ih =>
      refine ⟨ih.2, fun t h => ?_⟩
      rw [recon2_two, recon2_two,
        ih.2 (t + 1) (fun i hi1 hi2 => h i (by omega) (by omega)),
        ih.2 t (fun i hi1 hi2 => h i hi1 (by omega)),
        ih.1 t (fun i hi1 hi2 => h i hi1 (by omega))]
  exact fun k t h => (pairEq k).1 t h

/-- Exact Rule 30 columns `cell t (-k)` equal `recon2 (col 0) (col (-1)) k t`. -/
theorem cell_neg_eq_recon2 :
    ∀ k t : Nat, cell t (-(k : Int)) = recon2 (fun s => cell s 0) (fun s => cell s (-1)) k t := by
  have pairEq : ∀ k : Nat,
      (∀ t : Nat, cell t (-(k : Int)) =
        recon2 (fun s => cell s 0) (fun s => cell s (-1)) k t) ∧
      (∀ t : Nat, cell t (-((k + 1 : Nat) : Int)) =
        recon2 (fun s => cell s 0) (fun s => cell s (-1)) (k + 1) t) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun t => ?_, fun t => rfl⟩
      have hz : -(0 : Nat) = (0 : Int) := rfl
      rw [hz]; rfl
    | succ k ih =>
      refine ⟨ih.2, fun t => ?_⟩
      have hl := cell_left t (-((k + 1 : Nat) : Int))
      have hidx2 : -((k + 1 : Nat) : Int) - 1 = -((k + 2 : Nat) : Int) := by omega
      have hidx0 : -((k + 1 : Nat) : Int) + 1 = -(k : Int) := by omega
      rw [hidx2, hidx0] at hl
      rw [hl, recon2_two, ih.2 (t + 1), ih.2 t, ih.1 t]
  exact fun k t => (pairEq k).1 t

/-- Generalized 2-column packed reconstruction on `BitVec N`. -/
def packedRecon2BV {N : Nat} (w0 w1 : BitVec N) : Nat → BitVec N
  | 0 => w0
  | 1 => w1
  | k + 2 => packedStepBV (packedRecon2BV w0 w1 k) (packedRecon2BV w0 w1 (k + 1))

theorem packedRecon2BV_eq_recon2 {N : Nat} (w0 w1 : BitVec N) :
    ∀ k t : Nat,
      (packedRecon2BV w0 w1 k).getLsbD t =
        recon2 (fun i => w0.getLsbD i) (fun i => w1.getLsbD i) k t := by
  have pairEq : ∀ k : Nat,
      (∀ t : Nat, (packedRecon2BV w0 w1 k).getLsbD t =
        recon2 (fun i => w0.getLsbD i) (fun i => w1.getLsbD i) k t) ∧
      (∀ t : Nat, (packedRecon2BV w0 w1 (k + 1)).getLsbD t =
        recon2 (fun i => w0.getLsbD i) (fun i => w1.getLsbD i) (k + 1) t) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k ih =>
      refine ⟨ih.2, fun t => ?_⟩
      show (packedStepBV (packedRecon2BV w0 w1 k) (packedRecon2BV w0 w1 (k + 1))).getLsbD t =
        recon2 (fun i => w0.getLsbD i) (fun i => w1.getLsbD i) (k + 2) t
      rw [packedStepBV_getLsbD, recon2_two, ih.2 (t + 1), ih.2 t, ih.1 t]
  exact fun k t => (pairEq k).1 t

/-- When `w0, w1 : BitVec N` pack `0..N-1` of columns `c0, c1`, `packedRecon2BV` matches `recon2`
    on every bit `t` with `t + k < N`. -/
theorem packedRecon2BV_agree_prefix {N : Nat} (w0 w1 : BitVec N) (c0 c1 : Nat → Bool)
    (h0 : ∀ i : Nat, i < N → w0.getLsbD i = c0 i)
    (h1 : ∀ i : Nat, i < N → w1.getLsbD i = c1 i) :
    ∀ k t : Nat, t + k < N → (packedRecon2BV w0 w1 k).getLsbD t = recon2 c0 c1 k t := by
  intro k t hbound
  rw [packedRecon2BV_eq_recon2]
  exact recon2_local k t (fun i hi1 hi2 => ⟨h0 i (by omega), h1 i (by omega)⟩)

/-! ## 2. Exact `010` Clamp-Forcing Lemma at Row 1 (and General Row `t + 1`) -/

/-- Pure Boolean core of the 3-step `010` clamp-forcing identity. -/
theorem bool_010_clamp_forces (a b c d e : Bool)
    (h0 : xor c (b || a) = false)
    (h1 : xor d (c || b) = true)
    (h2 : xor e (d || c) = false) :
    e = true := by
  revert h0 h1 h2
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem xor_cancel_right (x y : Bool) : xor (xor x y) y = x := by
  cases x <;> cases y <;> rfl

/-- General row `t + 1` `010` forcing for `recon`: `(0, 1, 0)` at depths `k+1, k+2, k+3`
    forces `recon a (k + 4) t = true`. -/
theorem recon_row_succ_010_forces (a : Nat → Bool) (k t : Nat)
    (h0 : recon a (k + 1) (t + 1) = false)
    (h1 : recon a (k + 2) (t + 1) = true)
    (h2 : recon a (k + 3) (t + 1) = false) :
    recon a (k + 4) t = true := by
  have e0 : recon a (k + 1) (t + 1) =
      xor (recon a (k + 2) t) (recon a (k + 1) t || recon a k t) := by
    rw [recon_two a k t, xor_cancel_right]
  have e1 : recon a (k + 2) (t + 1) =
      xor (recon a (k + 3) t) (recon a (k + 2) t || recon a (k + 1) t) := by
    rw [recon_two a (k + 1) t, xor_cancel_right]
  have e2 : recon a (k + 3) (t + 1) =
      xor (recon a (k + 4) t) (recon a (k + 3) t || recon a (k + 2) t) := by
    rw [recon_two a (k + 2) t, xor_cancel_right]
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  exact bool_010_clamp_forces _ _ _ _ _ h0 h1 h2

/-- Exact `010` clamp-forcing lemma at row 1 (`t = 0` forced black at depth `k + 4`). -/
theorem recon_row1_010_forces (a : Nat → Bool) (k : Nat)
    (h0 : recon a (k + 1) 1 = false)
    (h1 : recon a (k + 2) 1 = true)
    (h2 : recon a (k + 3) 1 = false) :
    recon a (k + 4) 0 = true :=
  recon_row_succ_010_forces a k 0 h0 h1 h2

/-- Packed `BitVec N` version of the row-1 `010` forcing lemma. -/
theorem packedReconBV_row1_010_forces {N : Nat} (aVec : BitVec N) (k : Nat)
    (h0 : (packedReconBV aVec (k + 1)).getLsbD 1 = false)
    (h1 : (packedReconBV aVec (k + 2)).getLsbD 1 = true)
    (h2 : (packedReconBV aVec (k + 3)).getLsbD 1 = false) :
    (packedReconBV aVec (k + 4)).getLsbD 0 = true := by
  rw [packedReconBV_eq_recon] at h0 h1 h2 ⊢
  exact recon_row1_010_forces (fun i => aVec.getLsbD i) k h0 h1 h2

/-- Generalized 2-column `recon2` row `t + 1` `010` forcing lemma. -/
theorem recon2_row_succ_010_forces (c0 c1 : Nat → Bool) (k t : Nat)
    (h0 : recon2 c0 c1 (k + 1) (t + 1) = false)
    (h1 : recon2 c0 c1 (k + 2) (t + 1) = true)
    (h2 : recon2 c0 c1 (k + 3) (t + 1) = false) :
    recon2 c0 c1 (k + 4) t = true := by
  have e0 : recon2 c0 c1 (k + 1) (t + 1) =
      xor (recon2 c0 c1 (k + 2) t) (recon2 c0 c1 (k + 1) t || recon2 c0 c1 k t) := by
    rw [recon2_two c0 c1 k t, xor_cancel_right]
  have e1 : recon2 c0 c1 (k + 2) (t + 1) =
      xor (recon2 c0 c1 (k + 3) t) (recon2 c0 c1 (k + 2) t || recon2 c0 c1 (k + 1) t) := by
    rw [recon2_two c0 c1 (k + 1) t, xor_cancel_right]
  have e2 : recon2 c0 c1 (k + 3) (t + 1) =
      xor (recon2 c0 c1 (k + 4) t) (recon2 c0 c1 (k + 3) t || recon2 c0 c1 (k + 2) t) := by
    rw [recon2_two c0 c1 (k + 2) t, xor_cancel_right]
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  exact bool_010_clamp_forces _ _ _ _ _ h0 h1 h2

/-- Corollary explaining Wolfram `row1_010_count_actual_rule30 = 0`:
    because row 0 of Rule 30 is white at `-(k + 4)`, row 1 can never contain `010` at
    `-(k+1), -(k+2), -(k+3)`. -/
theorem rule30_row1_no_010 (k : Nat) :
    ¬ (cell 1 (-((k + 1 : Nat) : Int)) = false ∧
       cell 1 (-((k + 2 : Nat) : Int)) = true ∧
       cell 1 (-((k + 3 : Nat) : Int)) = false) := by
  rintro ⟨h0, h1, h2⟩
  rw [cell_neg_eq_recon2] at h0 h1 h2
  have hblack := recon2_row_succ_010_forces (fun s => cell s 0) (fun s => cell s (-1)) k 0 h0 h1 h2
  rw [← cell_neg_eq_recon2] at hblack
  have hwhite : cell 0 (-((k + 4 : Nat) : Int)) = false :=
    cell_eq_false_of_lt 0 (-((k + 4 : Nat) : Int)) (by omega)
  rw [hwhite] at hblack
  exact Bool.noConfusion hblack

/-! ## 3. Finite-Window `windowWeight` Bounds & Wolfram Witness Checks -/

/-- Hamming weight of a finite Boolean window. -/
def windowWeight : List Bool → Nat
  | [] => 0
  | true :: bs => 1 + windowWeight bs
  | false :: bs => windowWeight bs

/-- Hamming weight of a length-`len` temporal window starting at `t0` in `v : BitVec N`. -/
def bvWindowWeight {N : Nat} (v : BitVec N) (t0 len : Nat) : Nat :=
  windowWeight ((List.range len).map fun j => v.getLsbD (t0 + j))

theorem windowWeight_le_length : ∀ w : List Bool, windowWeight w ≤ w.length
  | [] => Nat.le_refl 0
  | true :: bs => by
      have ih := windowWeight_le_length bs
      simp [windowWeight]
      omega
  | false :: bs => by
      have ih := windowWeight_le_length bs
      simp [windowWeight]
      omega

theorem windowWeight_append : ∀ u v : List Bool,
    windowWeight (u ++ v) = windowWeight u + windowWeight v
  | [], v => by simp [windowWeight]
  | true :: bs, v => by
      have ih := windowWeight_append bs v
      simp [windowWeight, ih]
      omega
  | false :: bs, v => by
      have ih := windowWeight_append bs v
      simp [windowWeight, ih]

theorem bvWindowWeight_le {N : Nat} (v : BitVec N) (t0 len : Nat) :
    bvWindowWeight v t0 len ≤ len := by
  unfold bvWindowWeight
  have h := windowWeight_le_length ((List.range len).map fun j => v.getLsbD (t0 + j))
  rwa [List.length_map, List.length_range] at h

theorem bvWindowWeight_add {N : Nat} (v : BitVec N) (t0 len1 len2 : Nat) :
    bvWindowWeight v t0 (len1 + len2) =
      bvWindowWeight v t0 len1 + bvWindowWeight v (t0 + len1) len2 := by
  unfold bvWindowWeight
  have hsplit : (List.range (len1 + len2)).map (fun j => v.getLsbD (t0 + j)) =
      (List.range len1).map (fun j => v.getLsbD (t0 + j)) ++
      (List.range len2).map (fun j => v.getLsbD ((t0 + len1) + j)) := by
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [Function.comp, Nat.add_assoc]
  rw [hsplit, windowWeight_append]

theorem windowWeight_ge_one_of_true_at : ∀ (w : List Bool) (i : Nat),
    i < w.length → w.getD i false = true → 1 ≤ windowWeight w
  | [], _, hi, _ => by simp at hi
  | true :: _, 0, _, _ => by simp [windowWeight]
  | false :: _, 0, _, ht => by
      have hne : false = true := ht
      exact Bool.noConfusion hne
  | true :: bs, i + 1, hi, ht => by
      simp [windowWeight]
  | false :: bs, i + 1, hi, ht => by
      have ih := windowWeight_ge_one_of_true_at bs i (by simpa using hi) ht
      simp [windowWeight]
      exact ih

theorem windowWeight_ge_two_of_true_pair : ∀ (w : List Bool) (i j : Nat),
    i < j → j < w.length → w.getD i false = true → w.getD j false = true →
    2 ≤ windowWeight w
  | [], _, _, _, hj, _, _ => by simp at hj
  | true :: bs, 0, j + 1, _, hj, _, hjTrue => by
      have htail := windowWeight_ge_one_of_true_at bs j (by simpa using hj) hjTrue
      simp [windowWeight]
      omega
  | false :: _, 0, _ + 1, _, _, hiTrue, _ => by
      have hne : false = true := hiTrue
      exact Bool.noConfusion hne
  | true :: bs, i + 1, j + 1, hij, hj, hiTrue, hjTrue => by
      have ih := windowWeight_ge_two_of_true_pair bs i j (by omega) (by simpa using hj) hiTrue hjTrue
      simp [windowWeight]
      omega
  | false :: bs, i + 1, j + 1, hij, hj, hiTrue, hjTrue => by
      have ih := windowWeight_ge_two_of_true_pair bs i j (by omega) (by simpa using hj) hiTrue hjTrue
      simp [windowWeight]
      exact ih

/-- Outside the right light cone (`p > t`), Rule 30 is white. -/
theorem cell_eq_false_of_gt : ∀ (t : Nat) (p : Int), (t : Int) < p → cell t p = false
  | 0, p, h => by simp [cell]; omega
  | t + 1, p, h => by
      show rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) = false
      rw [cell_eq_false_of_gt t (p - 1) (by omega),
          cell_eq_false_of_gt t p (by omega),
          cell_eq_false_of_gt t (p + 1) (by omega)]
      rfl

/-- Right light-cone edge is always black (`cell t t = true`). -/
theorem cell_right_edge : ∀ t : Nat, cell t (t : Int) = true
  | 0 => rfl
  | t + 1 => by
      show rule (cell t (((t + 1 : Nat) : Int) - 1))
                (cell t ((t + 1 : Nat) : Int))
                (cell t (((t + 1 : Nat) : Int) + 1)) = true
      rw [show (((t + 1 : Nat) : Int) - 1) = (t : Int) by omega,
          cell_right_edge t,
          cell_eq_false_of_gt t ((t + 1 : Nat) : Int) (by omega),
          cell_eq_false_of_gt t (((t + 1 : Nat) : Int) + 1) (by omega)]
      rfl

private theorem list_map_range_getD (n : Nat) (f : Nat → Bool) (i : Nat) (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  simp [List.getD, List.getElem?_map, List.getElem?_range hi]

/-- Symmetric spatial window `[-k, k]` of Rule 30 at time `t`. -/
def spatialWindow (t k : Nat) : List Bool :=
  (List.range (2 * k + 1)).map fun (j : Nat) => cell t ((j : Int) - (k : Int))

theorem spatialWindow_length (t k : Nat) : (spatialWindow t k).length = 2 * k + 1 := by
  simp [spatialWindow]

theorem spatialWindow_weight_le (t k : Nat) : windowWeight (spatialWindow t k) ≤ 2 * k + 1 := by
  have h := windowWeight_le_length (spatialWindow t k)
  rwa [spatialWindow_length] at h

/-- At `t = k` (`k ≥ 1`), both cone edges `cell k (-k)` and `cell k k` are black,
    giving `windowWeight (spatialWindow k k) ≥ 2`. -/
theorem spatialWindow_weight_ge_two_at_cone (k : Nat) (hk : 1 ≤ k) :
    2 ≤ windowWeight (spatialWindow k k) := by
  have hlen : (spatialWindow k k).length = 2 * k + 1 := spatialWindow_length k k
  have h0 : (spatialWindow k k).getD 0 false = true := by
    unfold spatialWindow
    rw [list_map_range_getD (2 * k + 1) _ 0 (by omega)]
    have hz : ((0 : Nat) : Int) - (k : Int) = -(k : Int) := by omega
    rw [hz, cell_left_edge k]
  have h2k : (spatialWindow k k).getD (2 * k) false = true := by
    unfold spatialWindow
    rw [list_map_range_getD (2 * k + 1) _ (2 * k) (by omega)]
    have hidx : ((2 * k : Nat) : Int) - (k : Int) = (k : Int) := by omega
    rw [hidx, cell_right_edge k]
  exact windowWeight_ge_two_of_true_pair (spatialWindow k k) 0 (2 * k) (by omega) (by omega) h0 h2k

/-- Fast packed-Nat Rule 30 row simulator (matching `Rule30Window.row`). -/
def stepRowNat (r : Nat) : Nat := (r <<< 1) ^^^ (r ||| (r >>> 1))

def rowNat (K : Nat) : Nat → Nat
  | 0 => 2 ^ K
  | t + 1 => stepRowNat (rowNat K t)

private theorem cell_congr_pos {t : Nat} {p q : Int} (h : p = q) : cell t p = cell t q :=
  h ▸ rfl

theorem rowNat_testBit (K : Nat) :
    ∀ t : Nat, t ≤ K → ∀ k : Nat, (rowNat K t).testBit k = cell t ((k : Int) - K)
  | 0, _, k => by
      simp only [rowNat, Nat.testBit_two_pow, cell]
      by_cases h : K = k
      · subst h; simp
      · rw [decide_eq_false h, decide_eq_false (by omega)]
  | t + 1, ht, k => by
      have ih := rowNat_testBit K t (by omega)
      have e : cell (t + 1) ((k : Int) - K) =
          rule (cell t ((k : Int) - K - 1)) (cell t ((k : Int) - K)) (cell t ((k : Int) - K + 1)) :=
        rfl
      rw [e]
      simp only [rowNat, stepRowNat, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, rule]
      rw [ih k, ih (1 + k), cell_congr_pos (show ((1 + k : Nat) : Int) - K = (k : Int) - K + 1 by omega)]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [cell_eq_false_of_lt t ((((0 : Nat) : Int)) - K - 1) (by omega)]
        simp
      · rw [show decide (k ≥ 1) = true from decide_eq_true hk, Bool.true_and, ih (k - 1),
            cell_congr_pos (show ((k - 1 : Nat) : Int) - K = (k : Int) - K - 1 by omega)]

private def fastSpatialWindow (K t k : Nat) : List Bool :=
  (List.range (2 * k + 1)).map fun j => (rowNat K t).testBit (K + j - k)

private theorem fastSpatialWindow_eq (K t k : Nat) (ht : t ≤ K) (hk : k ≤ K) :
    fastSpatialWindow K t k = spatialWindow t k := by
  unfold fastSpatialWindow spatialWindow
  apply List.map_congr_left
  intro j _
  rw [rowNat_testBit K t ht (K + j - k)]
  have hidx : ((K + j - k : Nat) : Int) - (K : Int) = (j : Int) - (k : Int) := by omega
  rw [hidx]

/-- Kernel witness matching Wolfram `window_weight_spatial_sample` (`k = 1`, `max_weight = 3` at `t = 1`,
    `min_weight = 0` at `t = 6`), refuting time-invariance of spatial `windowWeight`. -/
theorem spatialWindow_k1_t1_eq_3 : windowWeight (spatialWindow 1 1) = 3 := by
  rw [← fastSpatialWindow_eq 8 1 1 (by omega) (by omega)]
  decide

theorem spatialWindow_k1_t6_eq_0 : windowWeight (spatialWindow 6 1) = 0 := by
  rw [← fastSpatialWindow_eq 8 6 1 (by omega) (by omega)]
  decide

theorem spatialWindow_k1_not_constant :
    windowWeight (spatialWindow 1 1) ≠ windowWeight (spatialWindow 6 1) := by
  rw [spatialWindow_k1_t1_eq_3, spatialWindow_k1_t6_eq_0]
  decide

/-- Concrete 16-step `BitVec 16` packed-vs-`cell` and cone-edge `bvWindowWeight` verification
    for `k = 1..7`. -/
def packColNatFrom (K t n bitIdx : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 =>
      (if (rowNat K t).testBit bitIdx then 1 else 0) + 2 * packColNatFrom K (t + 1) n bitIdx

theorem packColNatFrom_testBit (K bitIdx : Nat) :
    ∀ n t i : Nat,
      (packColNatFrom K t n bitIdx).testBit i =
        if i < n then (rowNat K (t + i)).testBit bitIdx else false
  | 0, _, _ => by simp [packColNatFrom]
  | n + 1, t, 0 => by
      simp only [packColNatFrom, Nat.testBit_zero, Nat.add_zero]
      cases (rowNat K t).testBit bitIdx <;> simp <;> omega
  | n + 1, t, i + 1 => by
      have ih := packColNatFrom_testBit K bitIdx n (t + 1) i
      have hdiv : ((if (rowNat K t).testBit bitIdx then 1 else 0) +
          2 * packColNatFrom K (t + 1) n bitIdx) / 2 = packColNatFrom K (t + 1) n bitIdx := by
        cases (rowNat K t).testBit bitIdx <;> simp <;> omega
      rw [packColNatFrom, Nat.testBit_succ, hdiv, ih]
      by_cases h : i < n
      · have h' : i + 1 < n + 1 := by omega
        simp [h, h', show t + 1 + i = t + (i + 1) by omega]
      · have h' : ¬ (i + 1 < n + 1) := by omega
        simp [h, h']

private def r30ColBitVec16 (bitIdx : Nat) : BitVec 16 :=
  BitVec.ofNat 16 (packColNatFrom 16 0 16 bitIdx)

private theorem r30ColBitVec16_getLsbD_0 (i : Nat) (hi : i < 16) :
    (r30ColBitVec16 16).getLsbD i = cell i 0 := by
  unfold r30ColBitVec16
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
      packColNatFrom_testBit 16 16 16 0 i]
  simp [hi, rowNat_testBit 16 i (by omega) 16]

private theorem r30ColBitVec16_getLsbD_neg1 (i : Nat) (hi : i < 16) :
    (r30ColBitVec16 15).getLsbD i = cell i (-1) := by
  unfold r30ColBitVec16
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
      packColNatFrom_testBit 16 15 16 0 i]
  simp [hi, rowNat_testBit 16 i (by omega) 15]

theorem bvWindowWeight_cone_edge_ge_one (k len : Nat) (hlen : 1 ≤ len) (hbound : 2 * k < 16) :
    1 ≤ bvWindowWeight (packedRecon2BV (r30ColBitVec16 16) (r30ColBitVec16 15) k) k len := by
  have hbit : (packedRecon2BV (r30ColBitVec16 16) (r30ColBitVec16 15) k).getLsbD (k + 0) = true := by
    rw [Nat.add_zero, packedRecon2BV_agree_prefix _ _ (fun s => cell s 0) (fun s => cell s (-1))
      r30ColBitVec16_getLsbD_0 r30ColBitVec16_getLsbD_neg1 k k (by omega),
      ← cell_neg_eq_recon2, cell_left_edge k]
  unfold bvWindowWeight
  apply windowWeight_ge_one_of_true_at _ 0 (by simp; omega)
  rw [list_map_range_getD len _ 0 hlen]
  exact hbit

theorem packedRecon2BV_col4_weight_16 :
    bvWindowWeight (packedRecon2BV (r30ColBitVec16 16) (r30ColBitVec16 15) 4) 4 8 = 5 := by
  decide

/-! ## 4. `k = P` Horizon Slack Pair Arithmetic Bounds & Concrete Collapse Witness -/

/-- Top element `U = t0 + (K - 1) * P` of a `K`-element phase-aligned pool. -/
def slackU (t0 P K : Nat) : Nat := t0 + (K - 1) * P

/-- Slack horizon `W(k) = U - 25 - k`. -/
def slackHorizon (t0 P K k : Nat) : Nat := slackU t0 P K - 25 - k

/-- Unconditional arithmetic slack-horizon pair bound at any `k`:
    if `u = t0 + m * P` (`m < K`) satisfies the Sub-25 rigidity inequality `W(k) + 25 < u`,
    then `U - k < u`. -/
theorem slack_pair_bound_arith {t0 P K k m : Nat}
    (hk : 25 + k ≤ slackU t0 P K)
    (_hm : m < K)
    (hrigid : slackHorizon t0 P K k + 25 < t0 + m * P) :
    slackU t0 P K - k < t0 + m * P := by
  unfold slackHorizon at hrigid
  omega

/-- At `k = P`, any surviving pair's upper element `u = t0 + m * P` (`m < K`) satisfying the
    Sub-25 rigidity bound is forced to equal the top element `U = slackU t0 P K`. -/
theorem slack_k_eq_P_forces_top {t0 P K m : Nat}
    (hK : 1 ≤ K) (_hP : 0 < P)
    (hbound : 25 + P ≤ slackU t0 P K)
    (hm : m < K)
    (hrigid : slackHorizon t0 P K P + 25 < t0 + m * P) :
    t0 + m * P = slackU t0 P K := by
  have hgt := slack_pair_bound_arith hbound hm hrigid
  have hm_le : m ≤ K - 1 := by omega
  rcases Nat.lt_or_eq_of_le hm_le with hlt | rfl
  · exfalso
    have h1 : m + 1 ≤ K - 1 := hlt
    have hmul : (m + 1) * P ≤ (K - 1) * P := Nat.mul_le_mul_right P h1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    unfold slackU at hgt
    omega
  · rfl

/-- No sub-top pool element `u < U` can satisfy the `k = P` rigidity bound. -/
theorem slack_k_eq_P_no_subtop_pair {t0 P K m : Nat}
    (hK : 1 ≤ K) (hP : 0 < P)
    (hbound : 25 + P ≤ slackU t0 P K)
    (hm : m < K)
    (hlt : t0 + m * P < slackU t0 P K) :
    ¬ (slackHorizon t0 P K P + 25 < t0 + m * P) := by
  intro hrigid
  have heq := slack_k_eq_P_forces_top hK hP hbound hm hrigid
  omega

/-- Local majority-branch pool refinement step matching `ErrorConnector_Section3` (`refinePoolStep`). -/
def localPoolBit (W t : Nat) : Bool :=
  cell t (-((W + 1 : Nat) : Int))

def localRefineStep (W : Nat) (L : List Nat) : List Nat :=
  let tr := L.filter (localPoolBit W)
  let fa := L.filter (fun t => !(localPoolBit W t))
  if decide (fa.length ≤ tr.length) then tr else fa

def localPhasePool : Nat → Nat → Nat → List Nat
  | _t0, _P, 0 => []
  | t0, P, K + 1 => t0 :: localPhasePool (t0 + P) P K

private def fastPoolBit64 (W t : Nat) : Bool :=
  (rowNat 64 t).testBit (64 - (W + 1))

private theorem fastPoolBit64_eq (W t : Nat) (ht : t ≤ 64) (hW : W + 1 ≤ 64) :
    fastPoolBit64 W t = localPoolBit W t := by
  unfold fastPoolBit64 localPoolBit
  rw [rowNat_testBit 64 t ht (64 - (W + 1))]
  congr 1
  omega

/-- Kernel-checked early collapse of `(t0 = 54, P = 3, K = 4)`:
    reduces `[54, 57, 60, 63]` to `[57, 60]` at `W = 0` and `[60]` at `W = 1`
    (`first_1_W = 2`), leaving a 33-column slack margin before `W(k=P) = 35`. -/
theorem early_collapse_54_3_4_bits :
    localPoolBit 0 54 = false ∧
    localPoolBit 0 57 = true ∧
    localPoolBit 0 60 = true ∧
    localPoolBit 0 63 = false ∧
    localPoolBit 1 57 = false ∧
    localPoolBit 1 60 = true := by
  rw [← fastPoolBit64_eq 0 54 (by omega) (by omega),
      ← fastPoolBit64_eq 0 57 (by omega) (by omega),
      ← fastPoolBit64_eq 0 60 (by omega) (by omega),
      ← fastPoolBit64_eq 0 63 (by omega) (by omega),
      ← fastPoolBit64_eq 1 57 (by omega) (by omega),
      ← fastPoolBit64_eq 1 60 (by omega) (by omega)]
  decide

theorem early_collapse_54_3_4_pool_at_2 :
    localRefineStep 1 (localRefineStep 0 (localPhasePool 54 3 4)) = [60] := by
  obtain ⟨h0_54, h0_57, h0_60, h0_63, h1_57, h1_60⟩ := early_collapse_54_3_4_bits
  have hstep0 : localRefineStep 0 [54, 57, 60, 63] = [57, 60] := by
    simp [localRefineStep, h0_54, h0_57, h0_60, h0_63]
  have hstep1 : localRefineStep 1 [57, 60] = [60] := by
    simp [localRefineStep, h1_57, h1_60]
  change localRefineStep 1 (localRefineStep 0 [54, 57, 60, 63]) = [60]
  rw [hstep0, hstep1]

/-- Exact arithmetic check of all 14 Wolfram `(t0, P, K, U, U-25, W_at_k_eq_P, first_1_W, margin)`
    configurations (`slackHorizon t0 P K P - first_1_W = margin`). -/
def wolframSlackConfigs14 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [ (54, 3, 4, 63, 38, 35, 2, 33)
  , (54, 3, 8, 75, 50, 47, 3, 44)
  , (54, 3, 16, 99, 74, 71, 8, 63)
  , (54, 4, 4, 66, 41, 37, 3, 34)
  , (54, 4, 8, 82, 57, 53, 5, 48)
  , (54, 5, 4, 69, 44, 39, 7, 32)
  , (54, 5, 8, 89, 64, 59, 7, 52)
  , (54, 6, 8, 96, 71, 65, 5, 60)
  , (54, 7, 8, 103, 78, 71, 8, 63)
  , (54, 8, 8, 110, 85, 77, 6, 71)
  , (54, 10, 8, 124, 99, 89, 5, 84)
  , (54, 12, 7, 126, 101, 89, 4, 85)
  , (60, 3, 8, 81, 56, 53, 3, 50)
  , (75, 5, 8, 110, 85, 80, 5, 75)
  ]

theorem wolframSlackConfigs14_verified :
    wolframSlackConfigs14.all (fun c =>
      let (t0, p, kCnt, u, w25, wP, f1, margin) := c
      decide (slackU t0 p kCnt = u) &&
      decide (slackHorizon t0 p kCnt 0 = w25) &&
      decide (slackHorizon t0 p kCnt p = wP) &&
      decide (f1 < wP) &&
      decide (wP - f1 = margin)) = true := by
  decide

/-! ## Axiom Audit -/

#print axioms packedStepBV_getLsbD
#print axioms packedStepBV_clamp_of_or
#print axioms packedStepBV_toggle_of_nor
#print axioms packedReconBV_eq_recon
#print axioms packedReconBV_agree_prefix
#print axioms recon2_zero_eq_recon
#print axioms cell_neg_eq_recon2
#print axioms packedRecon2BV_eq_recon2
#print axioms packedRecon2BV_agree_prefix
#print axioms bool_010_clamp_forces
#print axioms recon_row_succ_010_forces
#print axioms recon_row1_010_forces
#print axioms packedReconBV_row1_010_forces
#print axioms recon2_row_succ_010_forces
#print axioms rule30_row1_no_010
#print axioms windowWeight_le_length
#print axioms windowWeight_append
#print axioms bvWindowWeight_le
#print axioms bvWindowWeight_add
#print axioms spatialWindow_weight_le
#print axioms spatialWindow_weight_ge_two_at_cone
#print axioms rowNat_testBit
#print axioms spatialWindow_k1_t1_eq_3
#print axioms spatialWindow_k1_t6_eq_0
#print axioms spatialWindow_k1_not_constant
#print axioms bvWindowWeight_cone_edge_ge_one
#print axioms packedRecon2BV_col4_weight_16
#print axioms slack_pair_bound_arith
#print axioms slack_k_eq_P_forces_top
#print axioms slack_k_eq_P_no_subtop_pair
#print axioms early_collapse_54_3_4_bits
#print axioms early_collapse_54_3_4_pool_at_2
#print axioms wolframSlackConfigs14_verified

end MutagenPyramidRecon
