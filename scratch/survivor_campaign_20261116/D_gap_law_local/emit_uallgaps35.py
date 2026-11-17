"""Emit D_gap_law_local/UAllGaps35.lean from trap_nodes_W16_T293.json."""
import json

d = json.load(open("trap_nodes_W16_T293.json"))
nodes = d["nodes"]
N = d["N"]
assert N == 1727
m0 = d["start_m0"]

state_p = 0
next_p = 0
for i, n in enumerate(nodes):
    sv = n["mask"] | ((1 if n["par"] else 0) << 16) | (n["c"] << 17)
    nv = n["next0"] | (n["next1"] << 11)
    state_p |= sv << (20 * i)
    next_p |= nv << (22 * i)

lean_template = '''import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Certified Width-16 Gap Trap and Full `{3, 5}` Gap Law for `u empty` (`s ≥ 146`)

This module removes Assumption A0.1 (`u_empty_gaps`) unconditionally in core Lean 4 using only
kernel-checked proofs (`decide +kernel`, zero `native_decide`, zero `sorry`).

## Summary of proved results
1. `u_next_false_of_true_all`: unconditionally for EVERY right half `R` and EVERY `s : Nat`,
   `u R s = true → u R (s + 1) = false` (width-1 local obstruction).
2. `rowNat_293_mask` & `u_empty_146`: exact packed-`Nat` evaluation of `drv altCol empty` from
   `t = 0` to `t = 293` (`s = 146`), certifying `u empty 146 = true` and columns `1..16` = `__M0__`.
3. `checkAll_ok`: kernel verification (`decide +kernel`) of a closed `1,727`-state finite-state
   trap of width `w = 16` starting at `t₀ = 293` (`s = 146`) under arbitrary column-`17` inflow.
4. `u_empty_gaps`: **Full `{3, 5}` gap law** from `s = 146` onward: every black cell `u empty s = true`
   with `146 ≤ s` is followed by either `(false, false, true)` (gap 3) or
   `(false, false, false, false, true)` (gap 5).
5. `u_empty_weak_spacing` & `u_empty_spacing_two`: for `146 ≤ s`, `u empty s = true` implies
   `u empty (s + 1) = false` and `u empty (s + 2) = false`.
6. `recon_4_odd_false_unconditional`: unconditional proof that `recon survivorDriver 4 (2 * s + 1) = false`
   for all `146 ≤ s`, eliminating the `hgap` hypothesis of `recon_4_odd_false_of_gaps`.
-/

namespace Ruliology.CellularAutomata
namespace Rule30UAllGaps35

open Rule30Jen Rule30ZeroBoundary Rule30Ether Rule30PeriodTwoCoupled Rule30PeriodTwoSideways

/-! ## Section 1: Universal width-1 weak spacing (`u R s = true → u R (s + 1) = false`) -/

/-- Unconditionally for any right half `R` and any index `s`, two consecutive odd steps
of column `1` cannot both be black. -/
theorem u_next_false_of_true_all (R : Nat → Bool) (s : Nat) (h : u R s = true) :
    u R (s + 1) = false := by
  unfold u at h ⊢
  have h0 : drv altCol R (2 * s + 1) 0 = false := by
    rw [drv_col0]; exact altCol_odd s
  have h1 : drv altCol R (2 * s + 2) 1 = true := by
    show rule (drv altCol R (2 * s + 1) 0) (drv altCol R (2 * s + 1) 1)
        (drv altCol R (2 * s + 1) 2) = true
    rw [h0, h]; unfold rule; cases drv altCol R (2 * s + 1) 2 <;> rfl
  have h0' : drv altCol R (2 * s + 2) 0 = true := by
    rw [drv_col0, show 2 * s + 2 = 2 * (s + 1) by omega]; exact altCol_even (s + 1)
  show drv altCol R ((2 * s + 2) + 1) (0 + 1) = false
  change rule (drv altCol R (2 * s + 2) 0) (drv altCol R (2 * s + 2) 1)
      (drv altCol R (2 * s + 2) 2) = false
  rw [h0', h1]; unfold rule; cases drv altCol R (2 * s + 2) 2 <;> rfl

/-! ## Section 2: Packed-`Nat` exact evaluator for `drv altCol empty` -/

theorem testBit_toNat (b : Bool) (i : Nat) : b.toNat.testBit i = (decide (i = 0) && b) := by
  cases b <;> cases i <;> simp [Bool.toNat, Nat.testBit_succ]

theorem altCol_succ (t : Nat) : altCol (t + 1) = !(altCol t) := by
  unfold altCol
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) % 2 = 1 by omega, h]; rfl
  · rw [show (t + 1) % 2 = 0 by omega, h]; rfl

/-- One step of the entire infinite right half packed as bits of a `Nat`. -/
def stepRowNat (cNext : Bool) (r : Nat) : Nat :=
  ((((r <<< 1) ^^^ (r ||| (r >>> 1))) >>> 1) <<< 1) ||| cNext.toNat

/-- Exact packed row of `drv altCol empty t` at step `t`. -/
def rowNat : Nat → Nat
  | 0 => 1
  | t + 1 => stepRowNat (altCol (t + 1)) (rowNat t)

theorem testBit_stepRowNat_zero (cNext : Bool) (r : Nat) :
    (stepRowNat cNext r).testBit 0 = cNext := by
  unfold stepRowNat
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_toNat]
  simp

theorem testBit_stepRowNat_succ (cNext : Bool) (r q : Nat) :
    (stepRowNat cNext r).testBit (q + 1) =
      rule (r.testBit q) (r.testBit (q + 1)) (r.testBit (q + 2)) := by
  unfold stepRowNat rule
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_xor,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_toNat]
  have h1 : decide (q + 1 ≥ 1) = true := decide_eq_true (by omega)
  have h0 : decide (q + 1 = 0) = false := decide_eq_false (by omega)
  rw [h1, h0]
  simp [show q + 1 - 1 = q by omega, show 1 + q = q + 1 by omega,
    show 1 + (q + 1) = q + 2 by omega]

theorem rowNat_testBit : ∀ t p : Nat, (rowNat t).testBit p = drv altCol empty t p
  | 0, 0 => by decide
  | 0, p + 1 => by
    show (1 : Nat).testBit (p + 1) = empty (p + 1)
    simp [Nat.testBit_succ, empty]
  | t + 1, 0 => by
    rw [rowNat, testBit_stepRowNat_zero, drv_col0]
  | t + 1, p + 1 => by
    rw [rowNat, testBit_stepRowNat_succ, rowNat_testBit t p, rowNat_testBit t (p + 1),
      rowNat_testBit t (p + 2)]
    rfl

/-- Columns `1..16` of `drv altCol empty t` packed into a 16-bit `Nat`. -/
def mask16 (t : Nat) : Nat := (rowNat t >>> 1) % 65536

theorem mask16_lt (t : Nat) : mask16 t < 65536 := Nat.mod_lt _ (by decide)

theorem testBit_mask16 (t k : Nat) (hk : k < 16) :
    (mask16 t).testBit k = drv altCol empty t (k + 1) := by
  unfold mask16
  rw [show (65536 : Nat) = 2 ^ 16 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true hk, Bool.true_and, Nat.testBit_shiftRight, rowNat_testBit, Nat.add_comm]

/-- Kernel evaluation of columns `1..16` at `t = 293` (`s = 146`). -/
theorem rowNat_293_mask : mask16 293 = __M0__ := by
  unfold mask16
  decide +kernel

/-- Base fact: `u empty 146 = true`. -/
theorem u_empty_146 : u empty 146 = true := by
  unfold u
  rw [show 2 * 146 + 1 = 293 by omega, ← testBit_mask16 293 0 (by decide), rowNat_293_mask]
  decide

/-! ## Section 3: 16-bit nondeterministic strip step and 1,727-state trap certificate -/

/-- One step of columns `1..16` with left boundary `e` (`altCol t`) and right inflow `x` (col 17). -/
def step16 (e x : Bool) (m : Nat) : Nat :=
  (((m <<< 1) ||| e.toNat) ^^^ (m ||| (m >>> 1) ||| (x.toNat <<< 15))) % 65536

theorem step16_lt (e x : Bool) (m : Nat) : step16 e x m < 65536 := Nat.mod_lt _ (by decide)

theorem testBit_step16 (e x : Bool) (m : Nat) (hm : m < 65536) (k : Nat) (hk : k < 16) :
    (step16 e x m).testBit k =
      rule (if k = 0 then e else m.testBit (k - 1)) (m.testBit k)
        (if k + 1 = 16 then x else m.testBit (k + 1)) := by
  unfold step16 rule
  rw [show (65536 : Nat) = 2 ^ 16 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true hk, Bool.true_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    testBit_toNat, testBit_toNat, Nat.add_comm 1 k]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h1 : k + 1 = 16
    · have hk15 : k = 15 := by omega
      subst hk15
      have hb : m.testBit 16 = false := Nat.testBit_lt_two_pow (by simpa using hm)
      simp [hb]
    · have hge1 : k ≥ 1 := by omega
      have hlt15 : ¬ (k ≥ 15) := by omega
      simp [h0, h1, hge1, hlt15]

theorem mask16_succ (t : Nat) :
    step16 (altCol t) (drv altCol empty t 17) (mask16 t) = mask16 (t + 1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 16
  · rw [testBit_step16 _ _ _ (mask16_lt t) k hk, testBit_mask16 (t + 1) k hk]
    show rule (if k = 0 then altCol t else (mask16 t).testBit (k - 1))
        ((mask16 t).testBit k)
        (if k + 1 = 16 then drv altCol empty t 17 else (mask16 t).testBit (k + 1)) =
      rule (drv altCol empty t k) (drv altCol empty t (k + 1)) (drv altCol empty t (k + 2))
    have hl : (if k = 0 then altCol t else (mask16 t).testBit (k - 1)) = drv altCol empty t k := by
      split
      · rename_i h0; subst h0; exact (drv_col0 _ _ t).symm
      · rename_i h0; rw [testBit_mask16 t (k - 1) (by omega), show k - 1 + 1 = k by omega]
    have hc : (mask16 t).testBit k = drv altCol empty t (k + 1) := testBit_mask16 t k hk
    have hr : (if k + 1 = 16 then drv altCol empty t 17 else (mask16 t).testBit (k + 1)) =
        drv altCol empty t (k + 2) := by
      split
      · rename_i h1; rw [show k + 2 = 17 by omega]
      · rename_i h1; rw [testBit_mask16 t (k + 1) (by omega), show k + 1 + 1 = k + 2 by omega]
    rw [hl, hc, hr]
  · have hb1 : (step16 (altCol t) (drv altCol empty t 17) (mask16 t)).testBit k = false := by
      apply Nat.testBit_lt_two_pow
      calc step16 (altCol t) (drv altCol empty t 17) (mask16 t) < 65536 := step16_lt _ _ _
        _ = 2 ^ 16 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hb2 : (mask16 (t + 1)).testBit k = false := by
      apply Nat.testBit_lt_two_pow
      calc mask16 (t + 1) < 65536 := mask16_lt (t + 1)
        _ = 2 ^ 16 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hb1, hb2]

/-- Packed trap certificate tables: `stateP` (20-bit node records) and `nextP` (22-bit transitions). -/
structure TrapCert where
  stateP : Nat
  nextP : Nat

namespace TrapCert

def gState (C : TrapCert) (i : Nat) : Nat := (C.stateP >>> (20 * i)) % 1048576
def gNext  (C : TrapCert) (i : Nat) : Nat := (C.nextP  >>> (22 * i)) % 4194304

def nodeMask (C : TrapCert) (i : Nat) : Nat := C.gState i % 65536
def nodePar  (C : TrapCert) (i : Nat) : Bool := (C.gState i >>> 16) % 2 == 1
def nodeC    (C : TrapCert) (i : Nat) : Nat := (C.gState i >>> 17) % 8
def nodeNext (C : TrapCert) (i : Nat) (x : Bool) : Nat :=
  let vn := C.gNext i
  if x then (vn >>> 11) % 2048 else vn % 2048

def checkEdge (C : TrapCert) (m : Nat) (e : Bool) (c : Nat) (x : Bool) (j : Nat) : Bool :=
  let jm := C.nodeMask j
  let je := C.nodePar j
  let jc := C.nodeC j
  decide (j < __N__) &&
  (jm == step16 e x m) &&
  (je == !e) &&
  (if e then
     if jm % 2 == 1 then (c == 2 || c == 4) && (jc == 0)
     else decide (c < 4) && (jc == c + 1)
   else jc == c)

def checkNode (C : TrapCert) (i : Nat) : Bool :=
  let m := C.nodeMask i
  let e := C.nodePar i
  let c := C.nodeC i
  let n0 := C.nodeNext i false
  let n1 := C.nodeNext i true
  decide (c < 5) && C.checkEdge m e c false n0 && C.checkEdge m e c true n1

def checkAll (C : TrapCert) : Nat → Bool
  | 0 => true
  | n + 1 => C.checkAll n && C.checkNode n

theorem checkAll_spec (C : TrapCert) :
    ∀ n i, i < n → C.checkAll n = true → C.checkNode i = true
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, h => by
    rw [checkAll, Bool.and_eq_true] at h
    by_cases hin : i < n
    · exact checkAll_spec C n i hin h.1
    · rw [show i = n by omega]; exact h.2

theorem checkNode_edge (C : TrapCert) (hAll : C.checkAll __N__ = true)
    {i : Nat} (hi : i < __N__) (x : Bool) :
    let j := C.nodeNext i x
    j < __N__ ∧
    C.nodeMask j = step16 (C.nodePar i) x (C.nodeMask i) ∧
    C.nodePar j = !(C.nodePar i) ∧
    (if C.nodePar i then
       if C.nodeMask j % 2 == 1 then (C.nodeC i = 2 ∨ C.nodeC i = 4) ∧ C.nodeC j = 0
       else C.nodeC i < 4 ∧ C.nodeC j = C.nodeC i + 1
     else C.nodeC j = C.nodeC i) := by
  have hc := checkAll_spec C __N__ i hi hAll
  unfold checkNode at hc
  simp only [Bool.and_eq_true] at hc
  have hedge : C.checkEdge (C.nodeMask i) (C.nodePar i) (C.nodeC i) x (C.nodeNext i x) = true := by
    cases x
    · exact hc.1.2
    · exact hc.2
  unfold checkEdge at hedge
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
  obtain ⟨⟨⟨hj, hm⟩, hp⟩, hgap⟩ := hedge
  refine ⟨hj, hm, hp, ?_⟩
  cases hpi : C.nodePar i
  · rw [hpi] at hgap; simpa using hgap
  · rw [hpi] at hgap
    simp only [ite_true] at hgap ⊢
    cases hb : (C.nodeMask (C.nodeNext i x) % 2 == 1)
    · have hne : C.nodeMask (C.nodeNext i x) % 2 ≠ 1 := fun h => by
        rw [beq_iff_eq.mpr h] at hb; exact Bool.noConfusion hb
      simp only [hne, ite_false, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hgap ⊢
      exact hgap
    · have heq : C.nodeMask (C.nodeNext i x) % 2 = 1 := beq_iff_eq.mp hb
      simp only [heq, ite_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hgap ⊢
      exact hgap

end TrapCert

/-- Concrete `w = 16, t₀ = 293` closed trap certificate (`1,727` states). -/
def trapCert293 : TrapCert :=
  { stateP := __STATE_P__
    nextP := __NEXT_P__ }

theorem checkAll_ok : trapCert293.checkAll __N__ = true := by decide +kernel

theorem start_mask : trapCert293.nodeMask 0 = __M0__ := by decide +kernel
theorem start_par  : trapCert293.nodePar 0 = false := by decide +kernel
theorem start_c    : trapCert293.nodeC 0 = 0 := by decide +kernel

/-! ## Section 4: Trajectory invariant and the full `{3, 5}` gap law (`s ≥ 146`) -/

/-- Index of the true `drv altCol empty` trajectory inside the 1,727-state trap at time `293 + n`. -/
def idxSeq : Nat → Nat
  | 0 => 0
  | n + 1 => trapCert293.nodeNext (idxSeq n) (drv altCol empty (293 + n) 17)

theorem idxSeq_inv : ∀ n : Nat,
    idxSeq n < __N__ ∧
    trapCert293.nodeMask (idxSeq n) = mask16 (293 + n) ∧
    trapCert293.nodePar (idxSeq n) = altCol (293 + n)
  | 0 => by
    refine ⟨by decide, ?_, ?_⟩
    · rw [idxSeq, start_mask, Nat.add_zero, rowNat_293_mask]
    · rw [idxSeq, start_par, Nat.add_zero]; decide
  | n + 1 => by
    obtain ⟨hi, hm, hp⟩ := idxSeq_inv n
    obtain ⟨hj, hjm, hjp, _⟩ :=
      trapCert293.checkNode_edge checkAll_ok hi (drv altCol empty (293 + n) 17)
    refine ⟨hj, ?_, ?_⟩
    · show trapCert293.nodeMask (trapCert293.nodeNext (idxSeq n) (drv altCol empty (293 + n) 17)) =
        mask16 (293 + (n + 1))
      rw [hjm, hp, hm, mask16_succ, show 293 + n + 1 = 293 + (n + 1) by omega]
    · show trapCert293.nodePar (trapCert293.nodeNext (idxSeq n) (drv altCol empty (293 + n) 17)) =
        altCol (293 + (n + 1))
      rw [hjp, hp, show 293 + (n + 1) = (293 + n) + 1 by omega, altCol_succ]

theorem idxSeq_even_bit (k : Nat) :
    (trapCert293.nodeMask (idxSeq (2 * k)) % 2 == 1) = u empty (146 + k) := by
  rw [(idxSeq_inv (2 * k)).2.1, show 293 + 2 * k = 2 * (146 + k) + 1 by omega]
  have h0 : (mask16 (2 * (146 + k) + 1)).testBit 0 = u empty (146 + k) :=
    testBit_mask16 (2 * (146 + k) + 1) 0 (by decide)
  rw [Nat.testBit_zero] at h0
  rcases Nat.mod_two_eq_zero_or_one (mask16 (2 * (146 + k) + 1)) with hmod | hmod
  · rw [hmod] at h0 ⊢; exact h0
  · rw [hmod] at h0 ⊢; exact h0

/-- Gap counter `c` sampled at odd step `2 * (146 + k) + 1`. -/
def cAt (k : Nat) : Nat := trapCert293.nodeC (idxSeq (2 * k))

theorem cAt_step (k : Nat) :
    (u empty (146 + k + 1) = true → (cAt k = 2 ∨ cAt k = 4) ∧ cAt (k + 1) = 0) ∧
    (u empty (146 + k + 1) = false → cAt k < 4 ∧ cAt (k + 1) = cAt k + 1) := by
  have hi0 := (idxSeq_inv (2 * k)).1
  have hp0 := (idxSeq_inv (2 * k)).2.2
  have he0 : altCol (293 + 2 * k) = false := by
    unfold altCol; rw [show (293 + 2 * k) % 2 = 1 by omega]; rfl
  have hedge0 := trapCert293.checkNode_edge checkAll_ok hi0 (drv altCol empty (293 + 2 * k) 17)
  have hc1 : trapCert293.nodeC (idxSeq (2 * k + 1)) = cAt k := by
    have := hedge0.2.2.2
    rw [hp0, he0] at this
    exact this
  have hi1 := (idxSeq_inv (2 * k + 1)).1
  have hp1 := (idxSeq_inv (2 * k + 1)).2.2
  have he1 : altCol (293 + (2 * k + 1)) = true := by
    unfold altCol; rw [show (293 + (2 * k + 1)) % 2 = 0 by omega]; rfl
  have hedge1 :=
    trapCert293.checkNode_edge checkAll_ok hi1 (drv altCol empty (293 + (2 * k + 1)) 17)
  have hgap1 := hedge1.2.2.2
  rw [hp1, he1] at hgap1
  simp only [ite_true] at hgap1
  have hnxt : trapCert293.nodeNext (idxSeq (2 * k + 1)) (drv altCol empty (293 + (2 * k + 1)) 17) =
      idxSeq (2 * (k + 1)) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]; rfl
  rw [hnxt, hc1] at hgap1
  have hbit : (trapCert293.nodeMask (idxSeq (2 * (k + 1))) % 2 == 1) = u empty (146 + k + 1) := by
    simpa [Nat.add_assoc] using idxSeq_even_bit (k + 1)
  rw [hbit] at hgap1
  cases hu : u empty (146 + k + 1)
  · rw [hu] at hgap1
    refine ⟨fun ht => absurd ht (by decide), fun _ => hgap1⟩
  · rw [hu] at hgap1
    refine ⟨fun _ => hgap1, fun hf => absurd hf (by decide)⟩

theorem cAt_zero_of_black (k : Nat) (hk : u empty (146 + k) = true) : cAt k = 0 := by
  cases k with
  | zero => exact start_c
  | succ k' => exact ((cAt_step k').1 hk).2

/-- **Full `{3, 5}` gap law for `u empty` (`s ≥ 146`)**, removing Assumption A0.1.
From `u empty 146 = true`, every black cell at `s ≥ 146` is followed by a gap of `3` or `5`. -/
theorem u_empty_gaps (s : Nat) (hs : 146 ≤ s) (hblack : u empty s = true) :
    (u empty (s + 1) = false ∧ u empty (s + 2) = false ∧ u empty (s + 3) = true) ∨
    (u empty (s + 1) = false ∧ u empty (s + 2) = false ∧ u empty (s + 3) = false ∧
      u empty (s + 4) = false ∧ u empty (s + 5) = true) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = 146 + k := ⟨s - 146, by omega⟩
  have hc0 : cAt k = 0 := cAt_zero_of_black k hblack
  -- Step k -> k + 1: cannot be black (cAt k = 0 ∉ {2, 4})
  have hu1 : u empty (146 + k + 1) = false := by
    cases hu : u empty (146 + k + 1)
    · rfl
    · have hbad := ((cAt_step k).1 hu).1
      rw [hc0] at hbad; rcases hbad with h | h <;> exact absurd h (by decide)
  have hc1 : cAt (k + 1) = 1 := by
    rw [((cAt_step k).2 hu1).2, hc0]
  -- Step k + 1 -> k + 2: cannot be black (cAt (k + 1) = 1 ∉ {2, 4})
  have hu2 : u empty (146 + k + 2) = false := by
    cases hu : u empty (146 + k + 2)
    · rfl
    · have hbad := ((cAt_step (k + 1)).1 (by simpa [Nat.add_assoc] using hu)).1
      rw [hc1] at hbad; rcases hbad with h | h <;> exact absurd h (by decide)
  have hc2 : cAt (k + 2) = 2 := by
    rw [((cAt_step (k + 1)).2 (by simpa [Nat.add_assoc] using hu2)).2, hc1]
  -- Step k + 2 -> k + 3: either black (gap 3) or white (continue to gap 5)
  cases hu3 : u empty (146 + k + 3) with
  | true => exact Or.inl ⟨hu1, hu2, rfl⟩
  | false =>
    have hc3 : cAt (k + 3) = 3 := by
      rw [((cAt_step (k + 2)).2 (by simpa [Nat.add_assoc] using hu3)).2, hc2]
    -- Step k + 3 -> k + 4: cannot be black (cAt (k + 3) = 3 ∉ {2, 4})
    have hu4 : u empty (146 + k + 4) = false := by
      cases hu : u empty (146 + k + 4)
      · rfl
      · have hbad := ((cAt_step (k + 3)).1 (by simpa [Nat.add_assoc] using hu)).1
        rw [hc3] at hbad; rcases hbad with h | h <;> exact absurd h (by decide)
    have hc4 : cAt (k + 4) = 4 := by
      rw [((cAt_step (k + 3)).2 (by simpa [Nat.add_assoc] using hu4)).2, hc3]
    -- Step k + 4 -> k + 5: must be black (since cAt (k + 4) = 4 is not < 4)
    have hu5 : u empty (146 + k + 5) = true := by
      cases hu : u empty (146 + k + 5)
      · have hbad := ((cAt_step (k + 4)).2 (by simpa [Nat.add_assoc] using hu)).1
        rw [hc4] at hbad; exact absurd hbad (by decide)
      · rfl
    exact Or.inr ⟨hu1, hu2, rfl, hu4, hu5⟩

/-- **Weak spacing (`s + 1` is white)** for `146 ≤ s` (exact hypothesis of `recon_4_odd_false_of_gaps`). -/
theorem u_empty_weak_spacing :
    ∀ s : Nat, 146 ≤ s → u empty s = true → u empty (s + 1) = false := by
  intro s hs hblack
  rcases u_empty_gaps s hs hblack with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1

/-- **Two-step spacing (`s + 1` and `s + 2` are white)** for `146 ≤ s`. -/
theorem u_empty_spacing_two :
    ∀ s : Nat, 146 ≤ s → u empty s = true → u empty (s + 1) = false ∧ u empty (s + 2) = false := by
  intro s hs hblack
  rcases u_empty_gaps s hs hblack with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩

/-- **Consecutive-blacks distance formulation**: any two consecutive black cells of `u empty`
starting at or beyond `146` are at distance `3` or `5`. -/
theorem u_empty_consecutive_gap_3_or_5 :
    ∀ s1 s2 : Nat, 146 ≤ s1 → s1 < s2 →
      u empty s1 = true → u empty s2 = true →
      (∀ k, s1 < k → k < s2 → u empty k = false) →
      s2 - s1 = 3 ∨ s2 - s1 = 5 := by
  intro s1 s2 hs1 hlt h1 h2 hmid
  rcases u_empty_gaps s1 hs1 h1 with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc, hd, he⟩
  · have hs2 : s2 = s1 + 3 := by
      by_cases hlt3 : s2 < s1 + 3
      · have hor : s2 = s1 + 1 ∨ s2 = s1 + 2 := by omega
        rcases hor with rfl | rfl <;> simp_all
      · by_cases heq3 : s2 = s1 + 3
        · exact heq3
        · have hf := hmid (s1 + 3) (by omega) (by omega)
          rw [hc] at hf; exact absurd hf (by decide)
    exact Or.inl (by omega)
  · have hs2 : s2 = s1 + 5 := by
      by_cases hlt5 : s2 < s1 + 5
      · have hor : s2 = s1 + 1 ∨ s2 = s1 + 2 ∨ s2 = s1 + 3 ∨ s2 = s1 + 4 := by omega
        rcases hor with rfl | rfl | rfl | rfl <;> simp_all
      · by_cases heq5 : s2 = s1 + 5
        · exact heq5
        · have hf := hmid (s1 + 5) (by omega) (by omega)
          rw [he] at hf; exact absurd hf (by decide)
    exact Or.inr (by omega)

/-- **Unbounded black cells in `u empty`**: for every `n`, there is a black cell at `s ≥ 146 + n`. -/
theorem u_empty_black_after : ∀ n : Nat, ∃ s : Nat, 146 + n ≤ s ∧ u empty s = true
  | 0 => ⟨146, Nat.le_refl _, u_empty_146⟩
  | n + 1 => by
    obtain ⟨s, hs, hblack⟩ := u_empty_black_after n
    rcases u_empty_gaps s (by omega) hblack with ⟨_, _, hc⟩ | ⟨_, _, _, _, he⟩
    · exact ⟨s + 3, by omega, hc⟩
    · exact ⟨s + 5, by omega, he⟩

/-! ## Section 5: Unconditional `recon survivorDriver 4 (2 * s + 1) = false` (`s ≥ 146`) -/

/-- Unconditional depth-4 odd vanishing for the survivor driver from `s = 146` onward. -/
theorem recon_4_odd_false_unconditional :
    ∀ s : Nat, 146 ≤ s → recon (fun t => zrow (Psi empty) t 1) 4 (2 * s + 1) = false := by
  intro s hs
  let d : Nat → Bool := fun t => zrow (Psi empty) t 1
  have heven : ∀ k, d (2 * k) = true := fun k => by
    show zrow (Psi empty) (2 * k) 1 = true
    rw [Psi_col]; exact alt_even _ k
  have hodd : ∀ k, d (2 * k + 1) = !(u empty k) := fun k => by
    show zrow (Psi empty) (2 * k + 1) 1 = !(u empty k)
    rw [Psi_col]; exact alt_odd _ k
  have hr2e : ∀ k, recon d 2 (2 * k) = u empty k := fun k => by
    show xor (recon d 1 (2 * k + 1)) (recon d 1 (2 * k) || recon d 0 (2 * k)) = u empty k
    change xor (d (2 * k + 1)) (d (2 * k) || false) = u empty k
    rw [hodd, heven]; cases u empty k <;> rfl
  have hr2o : ∀ k, recon d 2 (2 * k + 1) = u empty k := fun k => by
    show xor (recon d 1 (2 * k + 1 + 1)) (recon d 1 (2 * k + 1) || recon d 0 (2 * k + 1)) = u empty k
    change xor (d (2 * k + 1 + 1)) (d (2 * k + 1) || false) = u empty k
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, heven, hodd]; cases u empty k <;> rfl
  have hr3e : ∀ k, recon d 3 (2 * k) = !(u empty k) := fun k => by
    show xor (recon d 2 (2 * k + 1)) (recon d 2 (2 * k) || d (2 * k)) = !(u empty k)
    rw [hr2o, hr2e, heven]; cases u empty k <;> rfl
  have hr3o : ∀ k, recon d 3 (2 * k + 1) = !(u empty (k + 1)) := fun k => by
    show xor (recon d 2 (2 * k + 1 + 1)) (recon d 2 (2 * k + 1) || d (2 * k + 1)) = !(u empty (k + 1))
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hr2e, hr2o, hodd]
    cases u empty k <;> cases u empty (k + 1) <;> rfl
  have hr4o : recon d 4 (2 * s + 1) = (u empty s && u empty (s + 1)) := by
    show xor (recon d 3 (2 * s + 1 + 1)) (recon d 3 (2 * s + 1) || recon d 2 (2 * s + 1)) = _
    rw [show 2 * s + 1 + 1 = 2 * (s + 1) by omega, hr3e, hr3o, hr2o]
    cases u empty s <;> cases u empty (s + 1) <;> rfl
  rw [hr4o]
  cases hv : u empty s with
  | false => rfl
  | true => rw [u_empty_weak_spacing s hs hv]; rfl

#check @u_next_false_of_true_all
#check @u_empty_146
#check @u_empty_gaps
#check @u_empty_weak_spacing
#check @u_empty_spacing_two
#check @u_empty_consecutive_gap_3_or_5
#check @u_empty_black_after
#check @recon_4_odd_false_unconditional

#print axioms u_next_false_of_true_all
#print axioms u_empty_146
#print axioms u_empty_gaps
#print axioms u_empty_weak_spacing
#print axioms u_empty_spacing_two
#print axioms u_empty_consecutive_gap_3_or_5
#print axioms u_empty_black_after
#print axioms recon_4_odd_false_unconditional

end Rule30UAllGaps35
end Ruliology.CellularAutomata
'''

lean_code = (lean_template
    .replace("__M0__", str(m0))
    .replace("__N__", str(N))
    .replace("__STATE_P__", hex(state_p))
    .replace("__NEXT_P__", hex(next_p)))

open("UAllGaps35.lean", "w", encoding="utf-8").write(lean_code)
print("Wrote UAllGaps35.lean successfully.")
