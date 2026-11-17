import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Certified Width-16 Gap Trap and Full `{3, 5}` Gap Law for `u empty` (`s ≥ 146`)

This module removes Assumption A0.1 (`u_empty_gaps`) unconditionally in core Lean 4 using only
kernel-checked proofs (`decide +kernel`, zero `native_decide`, zero `sorry`).

## Summary of proved results
1. `u_next_false_of_true_all`: unconditionally for EVERY right half `R` and EVERY `s : Nat`,
   `u R s = true → u R (s + 1) = false` (width-1 local obstruction).
2. `rowNat_293_mask` & `u_empty_146`: exact packed-`Nat` evaluation of `drv altCol empty` from
   `t = 0` to `t = 293` (`s = 146`), certifying `u empty 146 = true` and columns `1..16` = `49415`.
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
theorem rowNat_293_mask : mask16 293 = 49415 := by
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
  decide (j < 1727) &&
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

theorem checkNode_edge (C : TrapCert) (hAll : C.checkAll 1727 = true)
    {i : Nat} (hi : i < 1727) (x : Bool) :
    let j := C.nodeNext i x
    j < 1727 ∧
    C.nodeMask j = step16 (C.nodePar i) x (C.nodeMask i) ∧
    C.nodePar j = !(C.nodePar i) ∧
    (if C.nodePar i then
       if C.nodeMask j % 2 == 1 then (C.nodeC i = 2 ∨ C.nodeC i = 4) ∧ C.nodeC j = 0
       else C.nodeC i < 4 ∧ C.nodeC j = C.nodeC i + 1
     else C.nodeC j = C.nodeC i) := by
  have hc := checkAll_spec C 1727 i hi hAll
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
  { stateP := 0x8ffe85ffc61ffb97ffab2ff8e4ff5c2ff1a9ff0c3fed35fec61feb99feac0fea74fe9c2fe8e7fe670fe674fe5c6fe3a9fe2c5fe2c8fde84fde88fd781fd395fd0c1fcf17fcab2fc8e3fc736fc6a0fc679fc2c8fbe85fbc61fbb97fb4b7fb2b3fb2b1faf15fae63fad31fab98faa84faa80faa72fa8e4fa5c3f9d39f9ac3f9ab0f9a72f98e8f9784f95c7f92b2f8da3f8d35f8c69f8ac7f8ab6f86a0f8674f85c5f7c67f7ab8f7a80f7a72f78e6f76a2f71a3f6d35f6c61f6b99f6ac0f6a74f69c2f68e0f6674f65c6f63a8f5e84f5e80f5978f5784f5786f56a5f5461f5397f52b5f50c1f4f13f4d31f4b99f4ac0f4a72f48e9f48c3f4736f46a4f45c9f42c2f3ce5f3c61f3b90f3970f3677f32b1f2f15f2e61f2b95f2ac8f2a80f2a72f28e6f26a4f25c9f22c3f1d39f1ac3f1ab0f1976f16a4f1644f15c5f1467f12b2f0da3f0d35f0c61f0b99f0ac7f0ab2f08e0f0674f05c1f0519f02c8efe81efb92ef8e4ef785ef467ef2b9ef0c3eed35eec61eeb99eeac4ee9c7ee670ee674ee5c9ee2c5ee2c8ede83edd30ed972ed8e6ed6a3ed4b1ecf11ecb97ecab3ec730ec679ec2c5ebc61ebb97eb4b3eb2b5eae63ead31eab95eaac8eaa80eaa72ea8e4ea5c2ea1a8e9e84e9e83e9ab8e9786e96a7e92b9e8ac6e86a4e85c9e82c3e7d35e7c67e7ab8e7a82e78e6e76a2e71a3e6d31e6b99e6ac7e6ab0e6a74e69c2e68e4e65c4e5e82e5ce8e5784e5781e5397e52b3e4d31e4b90e4a72e48e6e46a4e45c9e42c2e3ce5e3c66e36a0e3677e34b3e32b1e2f13e2d31e2b95e2ac0e2a72e28e4e25c8e1e83e1d39e1ac0e1976e16a4e15c1e1395e10c5e0c67e0ab8e0a86e06a0e0679e02c8dfe85dfc67dfab0df679df0c3ded31deb99deac4dea80dea72de8e4de5c6de3a9de2c5de2c2de1a8dde84dde83ddd39ddac0dda76dd6a1dcf15dcc67dcab2dc8e3dc736dc6a0dc678dbe85dbc66db6a7db4b5db3e7db2b3db2b3dad31dab99daac4daa80daa72da8e4da5c6da3a4d9e83d9d38d9a80d9a72d98e8d9784d95c2d8da5d8c61d8b97d8ab2d88e6d86a8d7a82d78e6d76a3d7432d71a7d6ab4d69c0d6678d5e82d5ce0d5974d5785d5467d52b9d50c1d4f11d4b99d4ac0d4a73d4734d45c9d42c5d42c5d3c61d3b90d3673d32b5d2e63d2d31d2b95d2ac8d2a82d28e6d26a4d25c3d1ab0d1976d16a4d1643d0d31d0b92d08e6d06a4d05c1d0519d02c8cfe80cfd73cfd31cfb92cf8e5cf463ced31ceb99ceac7ceab4cea80cea74ce9c0ce674ce5c8cde82cdce9cdac8cda80cda70cd972cd8e6cd6a4cd5c3cd4b7cd2b9cd0c1ccf15ccc61ccb97ccab3cc739cc2c5cbc61cbb97cb4b3cb2b5cae63cad31cab99caac5caac8caa80caa72ca8e4ca5c6ca3a2ca1a8c9e84c9e86c9c23c9ab7c92b9c8ac8c8a86c86a4c85c9c82c3c7d35c7c67c7ab2c71a3c6d31c6b99c6ac5c6ac7c6ab0c6a74c69c2c68e0c6674c65c6c63a2c61a8c5e82c5ce0c5978c5786c56a1c5397c52b9c50c2c48e9c48c3c4736c46a9c42c5c42c5c3c61c3b96c36a7c34b5c3463c32b1c2f13c2d31c2b99c2ac8c2a84c2a80c2a72c28e6c26a4c25c3c1d39c1ac8c1a82c18e4c15c5c1461c1393c0d35c0c61c0b97c0ab8c0a82c08e6c06a0c0674c05c3bfd35bfc61bfb97bfab2bf8e4bf5c2bf1a3bed35bec61beb99beac7beab0bea74be9c2be8e0be674be5c6be3a8bde82bdce8bd781bd397bd2b9bd0c5bd0c1bcf12bc8e3bc736bc6a9bc2c5bc2c8bbe85bbc61bbb97bb2b3bb2b1baf15bae63bad31bab98baa84baa80baa72ba8e4ba5c3b9d39b9ac3b9ab0b9a72b98e4b95c7b92b2b8da3b8d35b8c69b8ac7b8ab8b8a86b86a0b8674b85c5b7c67b7ab0b7a72b78e2b71a3b6d35b6c61b6b99b6ac0b6a74b69c2b68e0b6674b65c6b63a2b61a8b5e84b5e80b5978b5786b56a1b5397b52b5b50c1b4f12b4de2b48e9b48c3b4736b46a9b42c2b3ce1b3b90b3975b3467b32b1b2f15b2e63b2d39b2ac8b2a80b2a76b26a4b25c9b22c3b1d39b1ac3b1ab8b1a82b18e6b16a4b15c5b1467b12b2b0da3b0d35b0c61b0b99b0ac7b0ab2b08e0b0674b05c1b0518afe84af785af467af2b9af0c3aed31aeb99aeac4aea87ae674ae5c9ae2c5ae2c3add39adac0ada72ad8e6ad6a3ad4b5acc61acb97acab0ac675abc67ab4b3ab2b3aad31aab99aaac5aaac0aaa72aa8e4aa5c6aa3a2aa1a8a9e84a9e86a9c28a9786a96a7a92b2a88e6a86a9a82c3a7d38a7a82a78e6a76a2a71a1a6b97a6ab4a69c0a6678a5e82a5ce0a5974a5787a52b1a4f13a4d31a4b90a4a73a4734a45c9a42c5a3c61a3b98a3b80a3677a34b3a32b5a2e63a2d31a2b95a2ac8a2a80a2a72a28e6a26a4a25c8a1e80a1976a16a1a1395a10c3a0d38a0a82a08e6a06a4a05c1a0519a02c89fe859fc679fab09f6799f0c39ed319eb999eac49ea809ea729e8e49e5c69e3a99e2c59e2c29e1a89de839dd399dac09da769d6a19d3919cf159cc679cab29c8e39c7369c6a09c6789be859bc669b6a79b4b59b4679b2b39b2b19af139ad319ab999aac49aa809aa729a8e49a5c69a3a499e8399d3899a8099a72998e899786996a4995c3994b298da598c6198b92988e6986a09867097d7397d3197b9897a8097a72978e6976a4975c397432971a596c6796ab4969c09667895e8295ce09597495786956a595467952b9950c5950c194f1194b9994ac394734945c9942c5942c593c6193b9093677934b3932b592e6392d3192b9592ac892a8092a72928e6926a4925c391ab091976916a7912b390d3190b9990ac890a82908e6906a4905c190519902c88fe808fd738fd318fb928f8e58f4698f0c38ed318eb978eab48ea808ea708e6748e5c58e2c88de838dd328dce98dac88da808da708d9768d6a48d5c38d4b78d2b98d0c18cf158cc618cb978cab38c7358bc618bb978b4b38b2b58ae638ad318ab998aac58aac88aa808aa728a8e48a5c68a3a28a1a889e8489e8389ab889787892b988ac888a82888e6886a4885c9882c387d3587c6787ab887a86876a2871a386d3186b9586ac786ab086a74869c2868e086674865c6863a2861a885e8285ce08597885786856a185397852b9850c184b9084a72848e9848c384736846a9842c583c6183b9883b86836a083677834b58346182f1582e6382d3182b9982ac582ac882a8482a8082a72828e6826a4825c381d3981ac381ab881a8081972818e4815c58146380d3180b9780ab880a82808e6806a080674805c9802c87fe817fb927f8e47f5c27f1a97f0c57ec647ea847e9c77e6707e6797e2c57e2c87de897dac07da757d0c17cf157cc677cab37c7307c6797c2c57bc617bb977b4b37b2b57ae637ad317ab997aac87aa807aa727a8e47a5c67a3a479e8379ab879787792b378d3978ac2788e6786a4785c577c6777ab877a82778e6776a2771a376d3176b9976ac076a74769c2768e076674765c6763a875e8475e807597875784757857546175397752b174f1374d3174b9974ac074a72748e9748c374736746a4745c9742c273ce573c6173b907397073677732b172f1572e6172b9572ac872a8072a72728e4725c9722c371d3971ac071976716a4715c270da370d3570c6770ab2708e070674705c170519702c86fe806fd736fd316fb926f8e76f2b96f0c56ec676eab46e9c76e6706e6796e2c56e2c86de836dd326dce06d9776d2b96d0c16cf176cab36c7306c6796c2c56bc616bb976b4b36b2b56ae636ad316ab986aa806aa726a8e46a5c469e8369ab869787692b968ac868a86686a4685c567c6767ab867a82678e6676a366d3166b9966ac566ac066a72668e4665c2661a465e886578465786656a165397652b364d3164b9064a72648e6646a4645c263ce563c6163896636a0636756346162f1362d3962ac562ac062a72628e4625c861e8361d3961ac861a8061972618e6616a4615c5610c560c6160b9760ab060679602c55fc675fab05f6735ed315eb995eac05ea725e8e45e5c65e3a25e1a85de845de865d6a15d3915cf125c8e35c7365c6a85be865b6a55b3e75b2b15af135ad395aac45aa805aa7359d3859a8059a72598e4595c258da558c6158b9758ab05867157b9057a72578e357432571a556c6756ab4569c05667855e8255ce055976556a7552b9550c5550c154f1354739542c5542c553c6153b93532b552e6352d3152b9852a82528e6526a4525c351ab451647512b350d3150b9950ac2508e6506a84fe854f4694f0c34ed314eb994eac44ea804ea744e5c54e2c34dd394dac84da804da724d8e64d6a44d5c34d4b54cc614cb974cab54bc674b4b34ad314ab994aac54aac04aa724a8e44a5c64a3a24a1a849e8449e8649c2849787492b6486a9482c347d3847a86476a2471a146b9746ab4469c04667845e8245ce045977452b9450c144b9044a7344734445c9442c5442c543c6143b9043677434b3432b342d3142b9542ac842a8042a72428e6426a4425c041975414614139340d3840a82408e6406a4405c9402c33fd353fc613fb973fab23f8e43f5c33ed353ec613eb993eac73eab03ea723e8e03e6743e5c63e3a83de823dce83d7813d3973d2b93d0c53d0c23c8e33c7363c6a53c2c83be853bc673b2b33b2b13af153ae633ad313ab983aa843aa803aa723a8e43a5c339d3939ac339ab039a72398e4395c7392b238da338d3538c6938ac738ab838a86386a038674385c537c6037a72378e2371a336d3536c6136b9036a74369c2368e036674365c2361a835e8435e803597835786356a135397352b5350c134f1234de334736346a9342c233ce133b903397533467332b132f1532e6332d3932ac832a8032a76326a4325c9322c931ac331ab831a82318e6316a531467312b330d3130b9930ac730ab2308e030674305c1305182fe842f7852f4672f2b92f0c32ed312eb992eac42ea842e5c92e2c52e2c32dd392dac02da722d8e62d6a32d4b52cc612cb972cab02c6752bc672b4b32b2b32ad312ab992aac52aac02aa722a8e42a5c62a3a22a1a829e8429e8629c2829786296a7292b2288e6286a9282c327d3827a82278e6276a2271a126b9726ab4269c02667825e8225ce02597425787252b124f1324d3124b9024a7324734245c9242c523c6123b9823b8023677234b3232b522e6322d3122b9522ac822a8022a72228e6226a4225c821e8021976216a121395210c320d3820a82208e6206a4205c120519202c81fe851fc671fab01f6791f0c31ed311eb991eac41ea801ea721e8e61e3a91e2c51e2c21e1a81de831dd391dac01da711d3911cf151cc671cab21c8e31c7361c6a01c6781be851bc661b6a71b4b51b4651b3e71b2b31b2b11af131ad311ab991aac41aa801aa721a8e41a5c61a3a419e8319d3819a8019a72198e819786196a4195c3194b218da518c6118b92188e6186a01867017d7317d3117b9817a8017a72178e6176a4175c2171a516c6716ab4169c01667815e8215ce01597415786156a515467152b9150c5150c114f1114b9914ac314734145c9142c5142c513c6113b9013677134b512e6312d3112b9512ac812a8012a72128e6126a4125c311ab011976116a7112b310d3110b9910ac810a82108e6106a4105c110519102c80fe800fd730fd310fb920f8e50f4690f0c30ed310eb970eab40ea800ea700e6740e5c50e2c80de830dd320dce80da800da700d9760d6a40d5c30d4b70d2b90d0c10cf150cc610cb970cab30c7350bc610bb970b4b30b2b50ae630ad310ab990aac50aac80aa800aa720a8e40a5c60a3a20a1a809e8409e8309ab809787092b908ac808a82088e6086a4085c9082c307d3507c6707ab807a86076a2071a306d3106b9506ac706ab006a74069c2068e006674065c6063a2061a205ce00597805786056a105397052b9050c104b9004a72048e9048c6046a9042c5042c503c6103b9803b86036a003677034b50346102f1502e6302d3102b9902ac502ac402a8002a72028e6026a4025c301d3901ac301ab801a8001972018e4015c50146300d3100b9700ab800a82008e6006a000679002c0c107
    nextP := 0x80100600c0200400a014040080120240700e01803008811024048098130280500c0180340680c819040080108210440880e81d03c0780f01e048090118230540a81803005e0bc1e03c07c0f82084106c0d81c0380740e81a0340841082204408a114248490981302584b09a1342704e09e13c280500a8150298530aa1542b0560b616c3686d0de1bc380700e41c8398730e81d03a8750f41e8318630c8190328650ce19c340680ba1742f05e0be17c3f07e100200408811042084188310821043887110220448891142284588b11c2384809011e23c498931282504889112c2584a89513626c4e89d1382704f09e140280518a3148290510a21522a4550aa1582b0568ad15e2bc580b01622c4530a614e29c540a814a2946a0d41a634c6a8d51b03606c8d91ba3746f0de1c2384710e21c638c728e51cc398738e71d43a8758eb1d23a4610c2188310628c5192324658cb198330668cd19e33c688d11702e05c8b91742e85e0bc17a2f45f0be17e2fc5a8b516c2d85b8b71642c8768ed1e23c4798f31e83d07b0f61f03e07b8f71f23e47d0fa1f63ec7e0fc2024048290520c41883907208410821042104208490921c4388690d21e43c881102304608d11a23646c8a91522e45c8a11423c4788f91f2444889212424e49c941282524a49512a2584b09692d25c4b89893125e4bc9e93d2784f09f93f28650ca214428e51c9c9392664cc9a9352644c8bf97f302604c1182308610c3186310620c618c31e63cc8190322644c9993328650cb19632a654cd19a338670cf19e342684d01a034a694d31a63626c4d91b23686d0db1b63586b0d79af3526a4b39672cc598b596b2d85b0b716e2e05c0b91722e65ccba9752ee5dcbc1782f45e8bf17e2ae55cac1582b4568af95f2c0580b09612c8590b11622a4548aa1542ac558a614c29c538a514a36e6dcdc9b93766ecde9bd37e6fce01c0384708e19c338a714e31c638e71ce61cc392724e51ca394728e41c839c738e69cd39e73ce89d13a4748ea1d43b8770ee9dd3bc778ef9df3b2764ed1da3b676cf01e03c2784f11e23c678cf21e43cc798f29e53d27a4f51ea3d67acf61ec3dc7b8f79ef3e27c4f81f03fa7f4ff1fe4028050120240680d0220440a814fa9f53ee7dcfc1f83f47e8fe1fc3e47c904a0941682d0620c41a8350720e4248490aa1542e85d0d21a43686d0e21c43a8751022044688d10a214508a11522a4568ad1622c44a89513a274488911222448090121242488911232464929252524a49692d2624c49a93527a4f4a2945292524708e11da3b4788f11ea3d4648c919a3346c8d91722e4608c118a3145a8b559ab3568ad15aab556eadd5d2ba57aaf5612c2586b0d622c458ab15632c658eb1d642c859ab35672ce5a0b4169ad35acb596bad75b0b616d2da5b2b656dadb5bab756f2de5c4b89702e05d8bb176aed5dcbb977aef5ceb9d72ae55e6bcd7a2f45f0be17d2fa5f6bed7e2fc5fabf57f2fe5fcbf980300602c058130260ec1d82b05608c1189b13624c498ab1562ec5d8f31e61ec3d88310616c2d8630c612c2543a87510a2144a8951aa3547a8f520a4148a91522a4549292526a4d4aa95528a514c298532a654ba9752ca594d29a538a714f29e53ea7d502a0544a89522a4542a85582b0562ac554aa9554aa953aa754ea9d37a6f4e09c13a2744f09e13b2764f29e53d27a4f69ed3e27c4fa9f53fa7f4fc9f940280502a0542a8550ca1930a614c698d32a654cc999342684d49a936a6d4b29652d25a4b696d2ea5d4bc9792fa5f4aa9552b2564ae95d90320644c8991b23648c9193b27650ca196b2d660cc198b31664cc999b3366acd59c338674ce99cb39682d05a134267acf5a1b4368ad15a534a6a0d41a8b5169ed3da7b4f6bad75b13626aed5dacb596aad55aab556c6d8db2b656ccd99b6b6d6d8db1b736e6dedbdb83706e2dc5bab756e8dd1bb3766eedddbe37c71ee3dc8b91724e49ca39472ae55cbb97738e71c238470ae15c3386710e21c4b89714e29bf37e6fedfdc0380740e81d13a2748e91d2ba5752ea5d53aa756eadd63ac75aeb5d83b0764ec9d8bb176ced9dbbb7768ed1d9bb3772ee5dc3b877cef9e03c0782f05e33c678ef1de2bc5798f31e6bcd7a8f51eabd5792f25e53ca790f21fbbf77f0fe1fdbfb7faff600c0180500a02c0580d01a0440881502a05c0b81f03e0841081d039f33e67d0fa1f4be97d4fa9f63ec7defbdf83f07e4fc9fa3f47b8f71eebdd7bcf79f03e07c2f85f13e27c6f8decbd97b4f69edbdb82504a0cc1983706e0ec1d8390720f41e84108210c2184708e1542a8590b214c298530a61742e8610c218c318650ca1a43486b0d61f43e87f0fe204408790f221c4388f11e24c4989b1362744e89f13e27c4f8a514a29c538ad15a2ac558a9152314628c3186324648d31a63546a8db1b6304608b11622bc5795d2ba59cb396b2d65bcb79772ee5fcbf98530a62cc599332666ccd99f33e68cd19a534a6c4d89c939272ce59cd39a744e89bb376714e29b736e4849092724e494929312624d49a9392724fc9f941282514a294929252ca594d29a544a89592b256cad90320644c8991522a4748e9192323d47a8ff1fe404808e51ca3ac758ef1de38470b9572ae65ccb9b736e8dd1ba9752ec5d8bb3766ed5dabb776eee5dcbbb776f1de3bc1782f0de1bc3786efddfbcb796f35e6bd37a6f55eabd97b2f85f0bf57eafddfbbfb7f700600be97d2fb5f6bf17e300e01c0780f02e05c0f81f03606c1582b04e09c1782f0660cc1b8370760ec2184308e11c2584b0be17c2b85712624c4d89b1562ac578af16e2dc5d8bb17e2fc618c318e31c3d87b0fe1fc4188311622c3786f0e61cc6d8db1be37c738e71de3bc798f31f63ec8190320e41c8790f23646c9792f2764eca39472b656cb39672e65ccc798f32664ccb99734668cdb9b735e6bcd79af3c678cf59eb3de7bce59cb3b676ce19c338670d41a83516a2d4da9b53ea7d51aa3566acd5bab7586b0d65acb59eb3d69ad35b6b6d77aef5eebdd25a4b4be97d33a674ee9dd11a234568ad17a2f46e8dd1da3b41682d09a1343686d01a02b1d63ac9592b2d65acf59eb4d69ad75aeb656cadd5bab8570ae35c6b9572ae75cebc578af35e6bbd77af75eebe57cafb5f6bf57eaff5fec0580b03606c1d83b09612c2d85b11622c3586b19632c758eb1f63ec8590b1562ac8d91b2564acc598b3b676cf59eb3f67ed05a0b43686d0da1b4768ed25a4b4b696d5dabb536a6d35a6b796f2dddbbb83706e2dc5b93726dadb5b6d6dadbdb7b636c6d95b2b5b6b69552aa574ae9652ca5b4b69752ea5f4be9ad35a6d4da9bd37a714e29dd3ba7b4f69e53ca81502a0d41a7f4fe9f53ea8550aa1d43a8f51ea4548a93526a9552aa754ea754eabd57aafd5fac1582b0d61aad55aacd59aab55686d0da2144287d0fa2544a89d13a2b4568a514a334668d51aa3746e8ed1da3f47e8fd1fa4548a90d21a4748e92524a4d49a93d279f73ee7f4fe9ff3fe80d01a0941281d03a0d41a845089ed3da7bcf79f13e27ccf99f53ea784f09e33c6794f29d93b000b1f008c8c04327012ca00732d018cac0933102ccd80d33a040d0010b4103ccf80f33e048d0c14348052d2417b4f078d741eb5e07cd7c1b357074d6c1a355088d9422b66092da825b6c09cdbc27b700a0dc428b720a8dd42ab760acddc2db7c0b2de83638e0e0e483a3960f4e70323850cee203538c0badf82fb800fce80403a2102e8c41ba5108e9843ba9110ea8453ac116eb4473b0120ec847bb1126ed84a3b7122ed04b3b912aee04dbbe13af004e3bf140f0c51bc6148f1c54bcc154f38563d015af4457bd3160f5058bd514cf2453bca150f2c52bc81a8fdc69bf61aafe06c3fb1b2ff06ec011bd00870c051c501c71c081cb0287340b1cf03075c101d3038613e6188fa064bed196fbc66bf0170f705cbdd174f785f3e217ef8c5abd916cf685bbdb164f5876c121dd04c77c141e305879c181f10747bc1c1f507c7ec2220309882c2a20d0ac824292090a48442d2130b88542f21d0cc89c382230d88c43d2371008ac3a22f0f08a43923d10c8fc4424511c9244924f1309444d2531389645125b148974532631589e46127f194a1c6928f1b49cc5e27517c99c5826b168c0cb03052c4c24b330d2d4c44b731f2f8c84bf323300c8cc032930ccacc4335328cc4c7339330d0cd3341348d14d434b35cd34d8363394d94e63693a0db4ea35937cd7ce22cf244b34902d1250b5c972d9260b6c992e5278b9ca02ef290bbca42f1298bd4a82fd2b4abc812b1208ad4842b9218afc892bb21cb048a2c322cb148c2a51eca9c7c2a91f4a74742951c0dcced3773bcdecf43813ece14fd3873f8e350238f40ce650a39341ce450539d430e6d0b3a9448eb5173b9494efd283b3478ed5203c14a4f152e3c94c0f35323cf4ccf4d353d74dcf65393dd4ecff5544035690155b40757102d5d3eb528fbd4c3f1534fd5503e7515045674155a105d6941b5a90756d4215bd0957142b5d50bd784355ed0dd7d4396050fd8344762110d864436191458c44b62912589449625205ae4856c1235b84936f5255be4976fd26dc249f71128dc74a57211c5a247b6a11fdac46565d19d994696691b59c45d64d59e3557b9115f64558592961e4c5899356364f58f9416765759795168e5a5ad97d6be605b19856ce625b79956ee675bd9a576e795dd9e977e7c5e7a057c6895f9a3d7ee905fda457f691603a518169560fa7182e9a609a6189eab625aa98aeaf633add8f6be617a8d84e9f50f8094560451781546e085218354960f52b84d4c6165358614e61a53d875526235438855763255f8cd54e295578b153e2754f89d37de74e17a13aded4f17bd3cdf14f77c93e5f34fb7d53fdf75017e140df950b7f9435ff4cf779355e24db7912cdd24bd7552fdd64ab7392bdcf4a972e759b89da6e6771ba9de6ee799bc9ea6fa7d9c09f87067e9c29fc70e801c4a0471a819c7a1272e851cca0e726861cea1c742889d3a2e75a8c1d7a2c7568b1d5a5077e8f1d9a4076a8e1d8a52782959e1a6479a989e5a6679e9a1e8a6a7a69b1eaa747b69c9eca767ba9e1efa827c6aa1feaae7feac200ab680aae203aba816b1206a947d6a59f6a987dea79f9aa07eaa89fba887caa29f3a8c7d2b3207ad082ab4a0bada83ab720fade842b8211ae684ebaa15ae8852bc217af2862bb216af686abd219b02872c121eb0687ec3a22b1088ec3221b188a2c6a29b14896c5a26b12892d7a41b6090ad9a43b68916dca47b74922dea49b7c92ae024cb84936e1a4eb8e946e4252b8c942d0a37b448e2d1a39b4a8ead3a3cb548fad623fb2e8cacca33b348d2cda35b388daca22fb2a8c2cb231b9494ee8258ba696aeba60ba8972ec261bb298aed263bb6992f1a6cbc29a6f0a69bcc9baf4a71bd49caf5a73bd89d2f7277bf6a0afe283bfaa12fc280c06a2303a8cc12a3b0628fc1aa4307291c1ca4708a93c24a530ba99c2aa5f0a296c4aa9b122a5c50aa3172acc5eab71a2b2c44a8f0da9dc32a6f3faf2d06bd742af6d0ebdf462f9d20bf749affd2cc0f4db06d3cc2350b0ad48c3752b0ed52c475c31ad72c6f5d31cd78c7758b16d6ac6357314cb6b4b2f2d5cbab53332dccd4b7f362e1cdcb8f37ae4ce2b9b39ae8ce8ba73aaeaceebaf3eaf0cfcbc724ac1ca4b2729acacb0b3f2aaccc84af323abfc90b031d2b8c7aae71fabbc70ada090ed82a3c20b8f28343d60e0f783c3e6100fb8423f2118fe8483fe1290085040e149048524121390285a4221710986042e1890c86e44a1e91887c4662011b8824721d11587645a1e1178844762191e88a4822392288c486241238944962492489649a2692889c4a62792a8a04ae2912d8a64ba2b1318aa4c23093c8c64fa331408ce506341428d250e351448d6516361468b64da2e1378ba4e23013b8b04ce2c9348dc522379498e252e3994d8e853a3b14f8f05423c9518fc5564195990a56e4415e91a58e4796592259e4a96992c5aa4b96b9325b64e9719365be4d96f9525ee5517c9565f65197694e5e6509749425d26719d9a067e6a9a39ac6926c9a79b46a26e1aa9bc6ae701ad9c26ba719b09ce6ce749b598264a631979906666599b9706265c98a97462e5e18d97a63a591839686165b18795e601ce87b73c1f1cf87d7421fdd288374e215d4086754221d608a75c231d788d760239db09376e251da892772259dd097776261de09977a269df09b782279e109f788285e38a478a289e60a979e2ade80ac7a42b9e48a67ae2cdec0b47be2edf20c07ca305f30c27ce30df40c47d0311f50c67d631df60c87e6341f88ce7dc32a020e080637e048e481a3a2088ec7fc369ff8db800371fc8d67f435dfa8d26c810db28446ce119b40476d2121b584a6e013db88506e4145b98526ec155bc0576ee159bd85a6f816dbd0596f2161be85c702181c1061706189c586971a1adc38667301d9cc8777341e1cd8797261c5c806e7201b9a202568e09da30266960ada602c69c0b9a682d6a40c5a98326a80cdab0356b00ddac0376b40e5ad83a6b80edb003f6c2101980116660519a01566e05d9d81b6720659e01c67e07d9480a65402d9600d65c03d9781064a0199300764200935a6b }

theorem checkAll_ok : trapCert293.checkAll 1727 = true := by decide +kernel

theorem start_mask : trapCert293.nodeMask 0 = 49415 := by decide +kernel
theorem start_par  : trapCert293.nodePar 0 = false := by decide +kernel
theorem start_c    : trapCert293.nodeC 0 = 0 := by decide +kernel

/-! ## Section 4: Trajectory invariant and the full `{3, 5}` gap law (`s ≥ 146`) -/

/-- Index of the true `drv altCol empty` trajectory inside the 1,727-state trap at time `293 + n`. -/
def idxSeq : Nat → Nat
  | 0 => 0
  | n + 1 => trapCert293.nodeNext (idxSeq n) (drv altCol empty (293 + n) 17)

theorem idxSeq_inv : ∀ n : Nat,
    idxSeq n < 1727 ∧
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
