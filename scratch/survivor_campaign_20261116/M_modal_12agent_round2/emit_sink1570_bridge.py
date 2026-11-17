"""Emit M_modal_12agent_round2/Sink1570RenormBridge.lean from invariant_W16_T311_1570.json.

Eliminates Wall B3 (gate31 / gap-pattern '33') and certifies both no-'33' and no-'3553'
from t0 = 311 (s = 155) onward in core Lean 4.35.0 using a single O(1570) 3-mask pass
checked via `decide +kernel`, then bridges directly to Stage-1 renormalization (`recon_translate_8`)
and the `CQ01Empty` row-1/010 reductions on `sinkGate`.
"""

import json
import pathlib
import sys

sys.set_int_max_str_digits(100000)

HERE = pathlib.Path(__file__).resolve().parent
INV_PATH = HERE.parent / "D_gap_law_local" / "invariant_W16_T311_1570.json"
OUT_LEAN = HERE / "Sink1570RenormBridge.lean"


def step16_py(e_even: bool, x17: int, m: int) -> int:
    left = 1 if e_even else 0
    cols = [left] + [(m >> k) & 1 for k in range(16)] + [x17]
    nm = 0
    for k in range(16):
        b = cols[k] ^ (cols[k + 1] | cols[k + 2])
        nm |= b << k
    return nm


def build_cert_and_masks():
    inv = json.loads(INV_PATH.read_text(encoding="utf-8"))
    states = inv["states"] if isinstance(inv, dict) else inv
    assert len(states) == 1570
    start_key = "1:1:1001011100011010"
    assert start_key in states
    ordered = [start_key] + [s for s in states if s != start_key]
    o_idx = {s: i for i, s in enumerate(ordered)}

    masks = [int(s.split(":")[2], 2) for s in ordered]
    epars = [int(s.split(":")[0]) == 0 for s in ordered]  # true iff t is even
    cs = [int(s.split(":")[1]) for s in ordered]

    next0 = [0] * 1570
    next1 = [0] * 1570
    for i in range(1570):
        par, c, m = epars[i], cs[i], masks[i]
        for x in (0, 1):
            nm = step16_py(par, x, m)
            if par:
                if nm & 1:
                    assert c in (2, 4), f"bad hit at {i} c={c}"
                    nc = 0
                else:
                    assert c < 4, f"overflow at {i} c={c}"
                    nc = c + 1
            else:
                nc = c
            ns = f"{0 if not par else 1}:{nc}:{nm:016b}"
            j = o_idx[ns]
            if x == 0:
                next0[i] = j
            else:
                next1[i] = j

    hit3 = {
        j
        for i in range(1570)
        if epars[i] and cs[i] == 2
        for j in (next0[i], next1[i])
        if (masks[j] & 1) == 1
    }

    def expand_until(seeds, stop_e: bool, stop_c: int):
        S = set(seeds)
        q = list(seeds)
        exits = []
        while q:
            u = q.pop()
            for v in (next0[u], next1[u]):
                if epars[u] == stop_e and cs[u] == stop_c:
                    exits.append((u, v))
                elif v not in S:
                    S.add(v)
                    q.append(v)
        return S, exits

    b1, ex1 = expand_until(hit3, True, 2)
    e35, ex_35 = expand_until({v for _, v in ex1}, True, 4)
    b2, ex2 = expand_until({v for _, v in ex_35}, True, 2)
    e355, ex_355 = expand_until({v for _, v in ex2 if (masks[v] & 1) == 0}, True, 4)
    b3, _ex3 = expand_until({v for _, v in ex_355}, True, 2)

    p_after3 = b1 | e35
    p_after35 = b2 | e355
    p_after355 = b3

    for i in range(1570):
        e, c = epars[i], cs[i]
        for j in (next0[i], next1[i]):
            hit = (masks[j] & 1) == 1
            if e and c == 2 and hit:
                assert j in p_after3
            if i in p_after3:
                if e and c == 2:
                    assert (not hit) and (j in p_after3)
                elif e and c == 4:
                    assert j in p_after35
                else:
                    assert j in p_after3
            if i in p_after35:
                if e and c == 2 and hit:
                    assert j in p_after3
                elif e and c == 4:
                    assert j in p_after355
                else:
                    assert j in p_after35
            if i in p_after355:
                if e and c == 2:
                    assert not hit
                else:
                    assert j in p_after355

    state_p = 0
    next_p = 0
    for i in range(1570):
        sv = masks[i] | ((1 if epars[i] else 0) << 16) | (cs[i] << 17)
        nv = next0[i] | (next1[i] << 11)
        state_p |= sv << (20 * i)
        next_p |= nv << (22 * i)

    def to_bitmask_nat(s: set[int]) -> int:
        val = 0
        for idx in s:
            val |= 1 << idx
        return val

    return {
        "m0": masks[0],
        "par0": epars[0],
        "c0": cs[0],
        "state_p": state_p,
        "next_p": next_p,
        "p_after3": to_bitmask_nat(p_after3),
        "p_after35": to_bitmask_nat(p_after35),
        "p_after355": to_bitmask_nat(p_after355),
        "counts": (len(p_after3), len(p_after35), len(p_after355)),
    }


LEAN_TEMPLATE = r'''import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Sink1570 Renormalization Bridge (`s ≥ 155`) and `Wall B3` Elimination

This module certifies inside core Lean 4.35.0 (`decide +kernel`, zero `sorry`, zero `native_decide`):
1. `trapCert311`: closure of the `1,570`-state width-16 trap starting at `t₀ = 311` (`s = 155`,
   `mask16 311 = 38682`, `u empty 155 = false`, `u empty 157 = true`), proving the `{3, 5}` gap law
   `u_empty_gaps_155` from `s = 155` onward.
2. `check3Masks_ok`: a single linear `0..1569` inductive check over three `1570`-bit `Nat` masks
   (`pAfter3`, `pAfter35`, `pAfter355`) certifying BOTH **`u_empty_no_gap33`** and
   **`u_empty_no_gap3553`** for all `s ≥ 155`, formally eliminating the generic `Wall B3` (`gate31`)
   counterexample mechanism for `u empty`.
3. Self-contained Stage-1 spacing renormalization (`Spaced`, `boundary`, `transform`,
   `recon_translate_8`, `finite_transfer_8`) transferred to `sinkGate r := u empty (157 + r)` and
   its `transform sinkGate`, reducing `CQ01Empty` directly to `UnboundedRow1Black (boundary sinkGate)`,
   `Unbounded010 (boundary sinkGate)`, `UnboundedRow1Black (boundary (transform sinkGate))`, and
   `Unbounded010 (boundary (transform sinkGate))`.
-/

namespace Ruliology.CellularAutomata
namespace Sink1570RenormBridge

open Rule30Jen Rule30ZeroBoundary Rule30Ether Rule30PeriodTwoCoupled Rule30PeriodTwoSideways

/-! ## Section 1: Packed-`Nat` exact evaluator for `drv altCol empty` (`t = 311`, `315`) -/

private theorem testBit_toNat (b : Bool) (i : Nat) :
    b.toNat.testBit i = (decide (i = 0) && b) := by
  cases b <;> cases i <;> simp [Bool.toNat, Nat.testBit_succ]

def stepRowNat (cNext : Bool) (r : Nat) : Nat :=
  ((((r <<< 1) ^^^ (r ||| (r >>> 1))) >>> 1) <<< 1) ||| cNext.toNat

def rowNat : Nat → Nat
  | 0 => 1
  | t + 1 => stepRowNat (altCol (t + 1)) (rowNat t)

private theorem testBit_stepRowNat_zero (cNext : Bool) (r : Nat) :
    (stepRowNat cNext r).testBit 0 = cNext := by
  unfold stepRowNat
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_toNat]
  simp

private theorem testBit_stepRowNat_succ (cNext : Bool) (r q : Nat) :
    (stepRowNat cNext r).testBit (q + 1) =
      rule (r.testBit q) (r.testBit (q + 1)) (r.testBit (q + 2)) := by
  unfold stepRowNat rule
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_xor,
    testBit_toNat, show decide (q + 1 ≥ 1) = true from decide_eq_true (by omega),
    show decide (q + 1 = 0) = false from decide_eq_false (by omega),
    Bool.true_and, Bool.false_and, Bool.or_false, show q + 1 - 1 = q by omega]
  have hd : decide (1 + q ≥ 1) = true := decide_eq_true (by omega)
  have ha : 1 + q - 1 = q := by omega
  have hb : 1 + (1 + q) = q + 2 := by omega
  have hc : 1 + q = q + 1 := by omega
  rw [hd, Bool.true_and, ha, hb, hc]

theorem rowNat_testBit : ∀ t p, (rowNat t).testBit p = drv altCol empty t p
  | 0, 0 => by rw [rowNat, drv_col0]; rfl
  | 0, p + 1 => by
    rw [rowNat, drv_init _ _ _ (by omega)]
    have hb : (1 : Nat).testBit (p + 1) = false :=
      Nat.testBit_lt_two_pow (by calc (1 : Nat) < 2 := by decide
        _ = 2 ^ 1 := by decide
        _ ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by decide) (by omega))
    rw [hb]; rfl
  | t + 1, 0 => by rw [rowNat, testBit_stepRowNat_zero, drv_col0]
  | t + 1, p + 1 => by
    rw [rowNat, testBit_stepRowNat_succ, rowNat_testBit t p,
      rowNat_testBit t (p + 1), rowNat_testBit t (p + 2)]
    rfl

def mask16 (t : Nat) : Nat := (rowNat t >>> 1) % 65536

theorem mask16_lt (t : Nat) : mask16 t < 65536 := Nat.mod_lt _ (by decide)

theorem testBit_mask16 (t k : Nat) (hk : k < 16) :
    (mask16 t).testBit k = drv altCol empty t (k + 1) := by
  unfold mask16
  rw [show (65536 : Nat) = 2 ^ 16 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true hk, Bool.true_and, Nat.testBit_shiftRight, rowNat_testBit, Nat.add_comm]

theorem rowNat_311_mask : mask16 311 = __M311__ := by
  unfold mask16
  decide +kernel

theorem rowNat_315_mask : mask16 315 = __M315__ := by
  unfold mask16
  decide +kernel

theorem u_empty_155_false : u empty 155 = false := by
  unfold u
  rw [show 2 * 155 + 1 = 311 by omega, ← testBit_mask16 311 0 (by decide), rowNat_311_mask]
  decide

theorem u_empty_156_false : u empty 156 = false := by
  unfold u
  have h156 : mask16 313 = 6824 := by unfold mask16; decide +kernel
  rw [show 2 * 156 + 1 = 313 by omega, ← testBit_mask16 313 0 (by decide), h156]
  decide

theorem u_empty_157 : u empty 157 = true := by
  unfold u
  rw [show 2 * 157 + 1 = 315 by omega, ← testBit_mask16 315 0 (by decide), rowNat_315_mask]
  decide

/-! ## Section 2: 16-bit strip step & 1,570-state trap from `t₀ = 311` + 3-mask `no33`/`no3553` cert -/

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
    show rule (if k = 0 then altCol t else (mask16 t).testBit (k - 1))
        ((mask16 t).testBit k)
        (if k + 1 = 16 then drv altCol empty t 17 else (mask16 t).testBit (k + 1)) =
      rule (drv altCol empty t k) (drv altCol empty t (k + 1)) (drv altCol empty t (k + 2))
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
  decide (j < 1570) &&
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

theorem checkNode_edge (C : TrapCert) (hAll : C.checkAll 1570 = true)
    {i : Nat} (hi : i < 1570) (x : Bool) :
    let j := C.nodeNext i x
    j < 1570 ∧
    C.nodeMask j = step16 (C.nodePar i) x (C.nodeMask i) ∧
    C.nodePar j = !(C.nodePar i) ∧
    (if C.nodePar i then
       if C.nodeMask j % 2 == 1 then (C.nodeC i = 2 ∨ C.nodeC i = 4) ∧ C.nodeC j = 0
       else C.nodeC i < 4 ∧ C.nodeC j = C.nodeC i + 1
     else C.nodeC j = C.nodeC i) := by
  have hc := checkAll_spec C 1570 i hi hAll
  unfold checkNode at hc
  simp only [Bool.and_eq_true] at hc
  have hedge : C.checkEdge (C.nodeMask i) (C.nodePar i) (C.nodeC i) x (C.nodeNext i x) = true := by
    cases x
    · exact hc.1.2
    · exact hc.2
  unfold checkEdge at hedge
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hedge
  rcases hedge with ⟨⟨⟨hjlt, hjm⟩, hje⟩, hjc⟩
  refine ⟨of_decide_eq_true hjlt, eq_of_beq hjm, eq_of_beq hje, ?_⟩
  cases he : C.nodePar i
  · rw [he] at hjc; simp only [Bool.false_eq_true, ↓reduceIte] at hjc ⊢; exact eq_of_beq hjc
  · rw [he] at hjc; simp only [↓reduceIte] at hjc ⊢
    cases hm : (C.nodeMask (C.nodeNext i x) % 2 == 1)
    · rw [hm] at hjc; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hjc ⊢
      exact ⟨of_decide_eq_true hjc.1, eq_of_beq hjc.2⟩
    · rw [hm] at hjc; simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hjc ⊢
      exact ⟨hjc.1.imp eq_of_beq eq_of_beq, eq_of_beq hjc.2⟩

/-! ### Single-pass 3-mask invariant (`no '33'` & `no '3553'`) -/

def inMask (P i : Nat) : Bool := P.testBit i

def check3MasksEdge (C : TrapCert) (P3 P35 P355 : Nat) (i : Nat) (x : Bool) : Bool :=
  let e := C.nodePar i
  let c := C.nodeC i
  let j := C.nodeNext i x
  let hit := C.nodeMask j % 2 == 1
  (if e && (c == 2) && hit then inMask P3 j else true) &&
  (if inMask P3 i then
     if e && (c == 2) then !hit && inMask P3 j
     else if e && (c == 4) then inMask P35 j
     else inMask P3 j
   else true) &&
  (if inMask P35 i then
     if e && (c == 2) && hit then inMask P3 j
     else if e && (c == 4) then inMask P355 j
     else inMask P35 j
   else true) &&
  (if inMask P355 i then
     if e && (c == 2) then !hit else inMask P355 j
   else true)

def check3MasksNode (C : TrapCert) (P3 P35 P355 i : Nat) : Bool :=
  check3MasksEdge C P3 P35 P355 i false && check3MasksEdge C P3 P35 P355 i true

def check3Masks (C : TrapCert) (P3 P35 P355 : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => check3Masks C P3 P35 P355 n && check3MasksNode C P3 P35 P355 n

theorem check3Masks_spec (C : TrapCert) (P3 P35 P355 : Nat) :
    ∀ n i, i < n → check3Masks C P3 P35 P355 n = true →
      check3MasksNode C P3 P35 P355 i = true
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, h => by
    rw [check3Masks, Bool.and_eq_true] at h
    by_cases hin : i < n
    · exact check3Masks_spec C P3 P35 P355 n i hin h.1
    · rw [show i = n by omega]; exact h.2

end TrapCert

def trapCert311 : TrapCert :=
  { stateP := __STATE_P__
    nextP  := __NEXT_P__ }

def pAfter3   : Nat := __P_AFTER3__
def pAfter35  : Nat := __P_AFTER35__
def pAfter355 : Nat := __P_AFTER355__

theorem checkAll_ok : trapCert311.checkAll 1570 = true := by decide +kernel
theorem check3Masks_ok : TrapCert.check3Masks trapCert311 pAfter3 pAfter35 pAfter355 1570 = true := by
  decide +kernel

theorem trap_node0_mask : trapCert311.nodeMask 0 = __M311__ := by decide
theorem trap_node0_par  : trapCert311.nodePar 0 = false := by decide
theorem trap_node0_c    : trapCert311.nodeC 0 = 1 := by decide

attribute [irreducible] trapCert311 pAfter3 pAfter35 pAfter355

/-- Trajectory index along `t = 311 + n`. -/
def idx : Nat → Nat
  | 0 => 0
  | n + 1 => trapCert311.nodeNext (idx n) (drv altCol empty (311 + n) 17)

theorem idx_lt : ∀ n, idx n < 1570
  | 0 => by decide
  | n + 1 => (TrapCert.checkNode_edge trapCert311 checkAll_ok (idx_lt n) _).1

theorem idx_step (n : Nat) :
    idx (n + 1) = trapCert311.nodeNext (idx n) (drv altCol empty (311 + n) 17) := rfl

private theorem altCol_311_add (n : Nat) :
    altCol (311 + n) = if n % 2 = 0 then false else true := by
  unfold altCol
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h1 : (311 + n) % 2 = 1 := by omega
    simp [h, h1]
  · have h0 : (311 + n) % 2 = 0 := by omega
    simp [h, h0]

theorem idx_inv : ∀ n : Nat,
    trapCert311.nodeMask (idx n) = mask16 (311 + n) ∧
    trapCert311.nodePar (idx n) = altCol (311 + n)
  | 0 => ⟨by rw [idx, trap_node0_mask, show 311 + 0 = 311 by omega, rowNat_311_mask],
          by rw [idx, trap_node0_par, show 311 + 0 = 311 by omega]; decide⟩
  | n + 1 => by
    obtain ⟨hm, hp⟩ := idx_inv n
    obtain ⟨_, hnm, hnp, _⟩ := TrapCert.checkNode_edge trapCert311 checkAll_ok (idx_lt n)
      (drv altCol empty (311 + n) 17)
    refine ⟨?_, ?_⟩
    · rw [idx_step, hnm, hm, hp, mask16_succ, show 311 + n + 1 = 311 + (n + 1) by omega]
    · rw [idx_step, hnp, hp, show 311 + (n + 1) = (311 + n) + 1 by omega]
      unfold altCol
      rcases Nat.mod_two_eq_zero_or_one (311 + n) with h | h
      · have h1 : (311 + n + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h0 : (311 + n + 1) % 2 = 0 := by omega
        simp [h, h0]

theorem idx_mask (n : Nat) : trapCert311.nodeMask (idx n) = mask16 (311 + n) := (idx_inv n).1
theorem idx_par (n : Nat) : trapCert311.nodePar (idx n) = altCol (311 + n) := (idx_inv n).2

private theorem mask16_bit0_mod2 (m : Nat) :
    (m % 2 == 1) = m.testBit 0 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

theorem u_empty_eq_mask_mod2 {s : Nat} (hs : 156 ≤ s) :
    u empty s = (trapCert311.nodeMask (idx (2 * s - 310)) % 2 == 1) := by
  have hlen : 311 + (2 * s - 310) = 2 * s + 1 := by omega
  unfold u
  rw [← testBit_mask16 (2 * s + 1) 0 (by decide), ← hlen, ← idx_mask, mask16_bit0_mod2]

private theorem trap_step_c_reset {s : Nat} (hs : 156 ≤ s) (h : u empty s = true) :
    (trapCert311.nodeC (idx (2 * s - 311)) = 2 ∨ trapCert311.nodeC (idx (2 * s - 311)) = 4) ∧
    trapCert311.nodeC (idx (2 * s - 310)) = 0 := by
  have hk : 2 * s - 310 = (2 * s - 311) + 1 := by omega
  have hp : trapCert311.nodePar (idx (2 * s - 311)) = true := by
    rw [idx_par, show 311 + (2 * s - 311) = 2 * s by omega]; exact altCol_even s
  have hm : ((trapCert311.nodeMask (idx (2 * s - 310)) % 2 == 1) = true) := by
    rw [← u_empty_eq_mask_mod2 hs]; exact h
  have hedge := (TrapCert.checkNode_edge trapCert311 checkAll_ok (idx_lt (2 * s - 311))
    (drv altCol empty (311 + (2 * s - 311)) 17)).2.2.2
  rw [← idx_step, ← hk, hp, hm] at hedge
  simp only [↓reduceIte] at hedge
  exact hedge

private theorem idx_par_even {n : Nat} (hn : n % 2 = 0) :
    trapCert311.nodePar (idx n) = false := by
  rw [idx_par, altCol_311_add]; simp [hn]

private theorem idx_par_odd {n : Nat} (hn : n % 2 = 1) :
    trapCert311.nodePar (idx n) = true := by
  rw [idx_par, altCol_311_add]; simp [hn]

private theorem step_even_c {n : Nat} (he : n % 2 = 0) :
    trapCert311.nodeC (idx (n + 1)) = trapCert311.nodeC (idx n) := by
  have hp := idx_par_even he
  have hedge := (TrapCert.checkNode_edge trapCert311 checkAll_ok (idx_lt n)
    (drv altCol empty (311 + n) 17)).2.2.2
  rw [← idx_step, hp] at hedge
  exact hedge

private theorem step_odd_c_of_lt2 {n : Nat} (ho : n % 2 = 1)
    (hlt : trapCert311.nodeC (idx n) < 2) :
    ((trapCert311.nodeMask (idx (n + 1)) % 2 == 1) = false) ∧
    trapCert311.nodeC (idx (n + 1)) = trapCert311.nodeC (idx n) + 1 := by
  have hp := idx_par_odd ho
  have hedge := (TrapCert.checkNode_edge trapCert311 checkAll_ok (idx_lt n)
    (drv altCol empty (311 + n) 17)).2.2.2
  rw [← idx_step, hp] at hedge
  simp only [↓reduceIte] at hedge
  cases hm : (trapCert311.nodeMask (idx (n + 1)) % 2 == 1)
  · rw [hm] at hedge; simp only [Bool.false_eq_true, ↓reduceIte] at hedge
    exact ⟨rfl, hedge.2⟩
  · rw [hm] at hedge; simp only [↓reduceIte] at hedge
    omega

private theorem step_odd_c3 {n : Nat} (ho : n % 2 = 1)
    (hc3 : trapCert311.nodeC (idx n) = 3) :
    ((trapCert311.nodeMask (idx (n + 1)) % 2 == 1) = false) ∧
    trapCert311.nodeC (idx (n + 1)) = 4 := by
  have hp := idx_par_odd ho
  have hedge := (TrapCert.checkNode_edge trapCert311 checkAll_ok (idx_lt n)
    (drv altCol empty (311 + n) 17)).2.2.2
  rw [← idx_step, hp] at hedge
  simp only [↓reduceIte] at hedge
  cases hm : (trapCert311.nodeMask (idx (n + 1)) % 2 == 1)
  · rw [hm] at hedge; simp only [Bool.false_eq_true, ↓reduceIte] at hedge
    exact ⟨rfl, by rw [hedge.2, hc3]⟩
  · rw [hm] at hedge; simp only [↓reduceIte] at hedge
    omega

private theorem step_odd_c4 {n : Nat} (ho : n % 2 = 1)
    (hc4 : trapCert311.nodeC (idx n) = 4) :
    ((trapCert311.nodeMask (idx (n + 1)) % 2 == 1) = true) ∧
    trapCert311.nodeC (idx (n + 1)) = 0 := by
  have hp := idx_par_odd ho
  have hedge := (TrapCert.checkNode_edge trapCert311 checkAll_ok (idx_lt n)
    (drv altCol empty (311 + n) 17)).2.2.2
  rw [← idx_step, hp] at hedge
  simp only [↓reduceIte] at hedge
  cases hm : (trapCert311.nodeMask (idx (n + 1)) % 2 == 1)
  · rw [hm] at hedge; simp only [Bool.false_eq_true, ↓reduceIte] at hedge
    omega
  · rw [hm] at hedge; simp only [↓reduceIte] at hedge
    exact ⟨rfl, hedge.2⟩

private theorem step_odd_c2 {n : Nat} (ho : n % 2 = 1)
    (hc2 : trapCert311.nodeC (idx n) = 2) :
    (((trapCert311.nodeMask (idx (n + 1)) % 2 == 1) = true) ∧ trapCert311.nodeC (idx (n + 1)) = 0) ∨
    (((trapCert311.nodeMask (idx (n + 1)) % 2 == 1) = false) ∧ trapCert311.nodeC (idx (n + 1)) = 3) := by
  have hp := idx_par_odd ho
  have hedge := (TrapCert.checkNode_edge trapCert311 checkAll_ok (idx_lt n)
    (drv altCol empty (311 + n) 17)).2.2.2
  rw [← idx_step, hp] at hedge
  simp only [↓reduceIte] at hedge
  cases hm : (trapCert311.nodeMask (idx (n + 1)) % 2 == 1)
  · rw [hm] at hedge; simp only [Bool.false_eq_true, ↓reduceIte] at hedge
    exact Or.inr ⟨rfl, by rw [hedge.2, hc2]⟩
  · rw [hm] at hedge; simp only [↓reduceIte] at hedge
    exact Or.inl ⟨rfl, hedge.2⟩

/-- **Full `{3, 5}` gap law from `s = 155` onward (`t₀ = 311`)**. -/
theorem u_empty_gaps_155 :
    ∀ s : Nat, 155 ≤ s → u empty s = true →
      (u empty (s + 1) = false ∧ u empty (s + 2) = false ∧ u empty (s + 3) = true) ∨
      (u empty (s + 1) = false ∧ u empty (s + 2) = false ∧ u empty (s + 3) = false ∧
        u empty (s + 4) = false ∧ u empty (s + 5) = true) := by
  intro s hs hblack
  have hs156 : 156 ≤ s := by
    by_cases h55 : s = 155
    · subst h55; exact absurd hblack (by rw [u_empty_155_false]; decide)
    · omega
  let n := 2 * s - 310
  have hn_even : n % 2 = 0 := by omega
  have hc0 : trapCert311.nodeC (idx n) = 0 := (trap_step_c_reset hs156 hblack).2
  have hc1 : trapCert311.nodeC (idx (n + 1)) = 0 := by rw [step_even_c hn_even, hc0]
  have hs1 := step_odd_c_of_lt2 (by omega : (n + 1) % 2 = 1) (by omega)
  have hu1 : u empty (s + 1) = false := by
    rw [u_empty_eq_mask_mod2 (by omega), show 2 * (s + 1) - 310 = n + 2 by omega]; exact hs1.1
  have hc2 : trapCert311.nodeC (idx (n + 2)) = 1 := by rw [hs1.2, hc1]
  have hc3 : trapCert311.nodeC (idx (n + 3)) = 1 := by
    rw [step_even_c (by omega), hc2]
  have hs2 := step_odd_c_of_lt2 (by omega : (n + 3) % 2 = 1) (by omega)
  have hu2 : u empty (s + 2) = false := by
    rw [u_empty_eq_mask_mod2 (by omega), show 2 * (s + 2) - 310 = n + 4 by omega]; exact hs2.1
  have hc4 : trapCert311.nodeC (idx (n + 4)) = 2 := by rw [hs2.2, hc3]
  have hc5 : trapCert311.nodeC (idx (n + 5)) = 2 := by
    rw [step_even_c (by omega), hc4]
  rcases step_odd_c2 (by omega : (n + 5) % 2 = 1) hc5 with ⟨hm6, _⟩ | ⟨hm6, hc6⟩
  · have hu3 : u empty (s + 3) = true := by
      rw [u_empty_eq_mask_mod2 (by omega), show 2 * (s + 3) - 310 = n + 6 by omega]; exact hm6
    exact Or.inl ⟨hu1, hu2, hu3⟩
  · have hu3 : u empty (s + 3) = false := by
      rw [u_empty_eq_mask_mod2 (by omega), show 2 * (s + 3) - 310 = n + 6 by omega]; exact hm6
    have hc7 : trapCert311.nodeC (idx (n + 7)) = 3 := by rw [step_even_c (by omega), hc6]
    have hs4 := step_odd_c3 (by omega : (n + 7) % 2 = 1) hc7
    have hu4 : u empty (s + 4) = false := by
      rw [u_empty_eq_mask_mod2 (by omega), show 2 * (s + 4) - 310 = n + 8 by omega]; exact hs4.1
    have hc9 : trapCert311.nodeC (idx (n + 9)) = 4 := by
      rw [step_even_c (by omega), hs4.2]
    have hs5 := step_odd_c4 (by omega : (n + 9) % 2 = 1) hc9
    have hu5 : u empty (s + 5) = true := by
      rw [u_empty_eq_mask_mod2 (by omega), show 2 * (s + 5) - 310 = n + 10 by omega]; exact hs5.1
    exact Or.inr ⟨hu1, hu2, hu3, hu4, hu5⟩

private theorem mask3_edge_props (n : Nat) :
    let i := idx n
    let j := idx (n + 1)
    let e := trapCert311.nodePar i
    let c := trapCert311.nodeC i
    let hit := trapCert311.nodeMask j % 2 == 1
    (e = true → c = 2 → hit = true → TrapCert.inMask pAfter3 j = true) ∧
    (TrapCert.inMask pAfter3 i = true →
      if e = true ∧ c = 2 then hit = false ∧ TrapCert.inMask pAfter3 j = true
      else if e = true ∧ c = 4 then TrapCert.inMask pAfter35 j = true
      else TrapCert.inMask pAfter3 j = true) ∧
    (TrapCert.inMask pAfter35 i = true →
      if e = true ∧ c = 2 ∧ hit = true then TrapCert.inMask pAfter3 j = true
      else if e = true ∧ c = 4 then TrapCert.inMask pAfter355 j = true
      else TrapCert.inMask pAfter35 j = true) ∧
    (TrapCert.inMask pAfter355 i = true →
      if e = true ∧ c = 2 then hit = false else TrapCert.inMask pAfter355 j = true) := by
  have hc := TrapCert.check3Masks_spec trapCert311 pAfter3 pAfter35 pAfter355 1570 (idx n)
    (idx_lt n) check3Masks_ok
  unfold TrapCert.check3MasksNode at hc
  rw [Bool.and_eq_true] at hc
  have hedge : TrapCert.check3MasksEdge trapCert311 pAfter3 pAfter35 pAfter355 (idx n)
      (drv altCol empty (311 + n) 17) = true := by
    cases drv altCol empty (311 + n) 17
    · exact hc.1
    · exact hc.2
  unfold TrapCert.check3MasksEdge at hedge
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hedge
  rcases hedge with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he hc2 hhit
    rw [← idx_step, he, hc2, hhit] at h0
    exact h0
  · intro hp3
    rw [← idx_step, hp3] at h1
    simp only [↓reduceIte] at h1
    by_cases hec2 : trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 2
    · simp only [hec2]
      rw [hec2.1, hec2.2] at h1
      simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte, Bool.and_eq_true] at h1
      exact ⟨by cases hm : (trapCert311.nodeMask (idx (n + 1)) % 2 == 1) <;> simp_all, h1.2⟩
    · simp only [hec2, ↓reduceIte]
      have b2 : (trapCert311.nodePar (idx n) && (trapCert311.nodeC (idx n) == 2)) = false := by
        cases hpar : trapCert311.nodePar (idx n) <;>
        cases hce : (trapCert311.nodeC (idx n) == 2) <;> simp_all
      rw [b2] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hec4 : trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 4
      · simp only [hec4]
        rw [hec4.1, hec4.2] at h1
        exact h1
      · simp only [hec4, ↓reduceIte]
        have b4 : (trapCert311.nodePar (idx n) && (trapCert311.nodeC (idx n) == 4)) = false := by
          cases hpar : trapCert311.nodePar (idx n) <;>
          cases hce : (trapCert311.nodeC (idx n) == 4) <;> simp_all
        rw [b4] at h1
        exact h1
  · intro hp35
    rw [← idx_step, hp35] at h2
    simp only [↓reduceIte] at h2
    by_cases hec2h : trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 2 ∧
        ((trapCert311.nodeMask (idx (n + 1)) % 2 == 1) = true)
    · simp only [hec2h]
      rw [hec2h.1, hec2h.2.1, hec2h.2.2] at h2
      exact h2
    · simp only [hec2h, ↓reduceIte]
      have b2h : (trapCert311.nodePar (idx n) && (trapCert311.nodeC (idx n) == 2) &&
          (trapCert311.nodeMask (idx (n + 1)) % 2 == 1)) = false := by
        cases hpar : trapCert311.nodePar (idx n) <;>
        cases hce : (trapCert311.nodeC (idx n) == 2) <;>
        cases hht : (trapCert311.nodeMask (idx (n + 1)) % 2 == 1) <;> simp_all
      rw [b2h] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      by_cases hec4 : trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 4
      · simp only [hec4]
        rw [hec4.1, hec4.2] at h2
        exact h2
      · simp only [hec4, ↓reduceIte]
        have b4 : (trapCert311.nodePar (idx n) && (trapCert311.nodeC (idx n) == 4)) = false := by
          cases hpar : trapCert311.nodePar (idx n) <;>
          cases hce : (trapCert311.nodeC (idx n) == 4) <;> simp_all
        rw [b4] at h2
        exact h2
  · intro hp355
    rw [← idx_step, hp355] at h3
    simp only [↓reduceIte] at h3
    by_cases hec2 : trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 2
    · simp only [hec2]
      rw [hec2.1, hec2.2] at h3
      simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte] at h3
      cases hm : (trapCert311.nodeMask (idx (n + 1)) % 2 == 1) <;> simp_all
    · simp only [hec2, ↓reduceIte]
      have b2 : (trapCert311.nodePar (idx n) && (trapCert311.nodeC (idx n) == 2)) = false := by
        cases hpar : trapCert311.nodePar (idx n) <;>
        cases hce : (trapCert311.nodeC (idx n) == 2) <;> simp_all
      rw [b2] at h3
      exact h3

private theorem pAfter3_step_stay {n : Nat} (hn : n % 2 = 0)
    (hp3 : TrapCert.inMask pAfter3 (idx n) = true) :
    TrapCert.inMask pAfter3 (idx (n + 1)) = true := by
  have hp0 := idx_par_even hn
  have h := (mask3_edge_props n).2.1 hp3
  have hn1 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 2) := by
    rw [hp0]; simp
  have hn2 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 4) := by
    rw [hp0]; simp
  simp only [hn1, hn2, ↓reduceIte] at h
  exact h

private theorem pAfter3_step_odd_lt2 {n : Nat} (hc : trapCert311.nodeC (idx n) < 2)
    (hp3 : TrapCert.inMask pAfter3 (idx n) = true) :
    TrapCert.inMask pAfter3 (idx (n + 1)) = true := by
  have h := (mask3_edge_props n).2.1 hp3
  have hn1 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 2) := by omega
  have hn2 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 4) := by omega
  simp only [hn1, hn2, ↓reduceIte] at h
  exact h

private theorem pAfter3_step_odd_c3 {n : Nat} (hc : trapCert311.nodeC (idx n) = 3)
    (hp3 : TrapCert.inMask pAfter3 (idx n) = true) :
    TrapCert.inMask pAfter3 (idx (n + 1)) = true := by
  have h := (mask3_edge_props n).2.1 hp3
  have hn1 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 2) := by omega
  have hn2 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 4) := by omega
  simp only [hn1, hn2, ↓reduceIte] at h
  exact h

private theorem pAfter3_6steps {n : Nat} (hn : n % 2 = 0)
    (hp3 : TrapCert.inMask pAfter3 (idx n) = true) (hc0 : trapCert311.nodeC (idx n) = 0) :
    ((trapCert311.nodeMask (idx (n + 6)) % 2 == 1) = false) ∧
    TrapCert.inMask pAfter3 (idx (n + 6)) = true ∧
    trapCert311.nodeC (idx (n + 6)) = 3 := by
  have hp3_1 := pAfter3_step_stay hn hp3
  have hc1 : trapCert311.nodeC (idx (n + 1)) = 0 := by rw [step_even_c hn, hc0]
  have hs1 := step_odd_c_of_lt2 (by omega : (n + 1) % 2 = 1) (by omega)
  have hc2 : trapCert311.nodeC (idx (n + 2)) = 1 := by rw [hs1.2, hc1]
  have hp3_2 := pAfter3_step_odd_lt2 (by omega : trapCert311.nodeC (idx (n + 1)) < 2) hp3_1
  have hp3_3 := pAfter3_step_stay (by omega : (n + 2) % 2 = 0) hp3_2
  have hc3 : trapCert311.nodeC (idx (n + 3)) = 1 := by rw [step_even_c (by omega), hc2]
  have hs3 := step_odd_c_of_lt2 (by omega : (n + 3) % 2 = 1) (by omega)
  have hc4 : trapCert311.nodeC (idx (n + 4)) = 2 := by rw [hs3.2, hc3]
  have hp3_4 := pAfter3_step_odd_lt2 (by omega : trapCert311.nodeC (idx (n + 3)) < 2) hp3_3
  have hp3_5 := pAfter3_step_stay (by omega : (n + 4) % 2 = 0) hp3_4
  have hc5 : trapCert311.nodeC (idx (n + 5)) = 2 := by rw [step_even_c (by omega), hc4]
  have hp5 := idx_par_odd (by omega : (n + 5) % 2 = 1)
  have h5 := (mask3_edge_props (n + 5)).2.1 hp3_5
  have hhec : trapCert311.nodePar (idx (n + 5)) = true ∧ trapCert311.nodeC (idx (n + 5)) = 2 := ⟨hp5, hc5⟩
  simp only [hhec] at h5
  rcases step_odd_c2 (by omega : (n + 5) % 2 = 1) hc5 with ⟨hm, _⟩ | ⟨_, hc6⟩
  · rw [hm] at h5; exact absurd h5.1 (by decide)
  · exact ⟨h5.1, h5.2, hc6⟩

private theorem pAfter3_6to10 {n : Nat} (hn : n % 2 = 0)
    (hp3 : TrapCert.inMask pAfter3 (idx n) = true) (hc3 : trapCert311.nodeC (idx n) = 3) :
    TrapCert.inMask pAfter35 (idx (n + 4)) = true ∧ trapCert311.nodeC (idx (n + 4)) = 0 := by
  have hp3_1 := pAfter3_step_stay hn hp3
  have hc1 : trapCert311.nodeC (idx (n + 1)) = 3 := by rw [step_even_c hn, hc3]
  have hs1 := step_odd_c3 (by omega : (n + 1) % 2 = 1) hc1
  have hp3_2 := pAfter3_step_odd_c3 hc1 hp3_1
  have hp3_3 := pAfter3_step_stay (by omega : (n + 2) % 2 = 0) hp3_2
  have hc3' : trapCert311.nodeC (idx (n + 3)) = 4 := by rw [step_even_c (by omega), hs1.2]
  have hp3_par := idx_par_odd (by omega : (n + 3) % 2 = 1)
  have h4 := (mask3_edge_props (n + 3)).2.1 hp3_3
  have hn1 : ¬ (trapCert311.nodePar (idx (n + 3)) = true ∧ trapCert311.nodeC (idx (n + 3)) = 2) := by omega
  have hhec : trapCert311.nodePar (idx (n + 3)) = true ∧ trapCert311.nodeC (idx (n + 3)) = 4 := ⟨hp3_par, hc3'⟩
  simp only [hn1, ↓reduceIte] at h4
  simp only [hhec] at h4
  have hs3 := step_odd_c4 (by omega : (n + 3) % 2 = 1) hc3'
  exact ⟨h4, hs3.2⟩

/-- **No `'33'` gap pair from `s = 155` onward**. -/
theorem u_empty_no_gap33 :
    ∀ s : Nat, 155 ≤ s → u empty s = true → u empty (s + 3) = true →
      u empty (s + 6) = false ∧ u empty (s + 8) = true := by
  intro s hs h0 h3
  have hs156 : 156 ≤ s := by
    by_cases h55 : s = 155
    · subst h55; exact absurd h0 (by rw [u_empty_155_false]; decide)
    · omega
  let n := 2 * s - 310
  have hn_even : n % 2 = 0 := by omega
  have hc0 : trapCert311.nodeC (idx n) = 0 := (trap_step_c_reset hs156 h0).2
  have hc1 : trapCert311.nodeC (idx (n + 1)) = 0 := by rw [step_even_c hn_even, hc0]
  have hs1 := step_odd_c_of_lt2 (by omega : (n + 1) % 2 = 1) (by omega)
  have hc2 : trapCert311.nodeC (idx (n + 2)) = 1 := by rw [hs1.2, hc1]
  have hc3 : trapCert311.nodeC (idx (n + 3)) = 1 := by rw [step_even_c (by omega), hc2]
  have hs2 := step_odd_c_of_lt2 (by omega : (n + 3) % 2 = 1) (by omega)
  have hc4 : trapCert311.nodeC (idx (n + 4)) = 2 := by rw [hs2.2, hc3]
  have hc5 : trapCert311.nodeC (idx (n + 5)) = 2 := by rw [step_even_c (by omega), hc4]
  have hp5 := idx_par_odd (by omega : (n + 5) % 2 = 1)
  have hhit6 : ((trapCert311.nodeMask (idx (n + 6)) % 2 == 1) = true) := by
    rw [u_empty_eq_mask_mod2 (by omega : 156 ≤ s + 3)] at h3
    rwa [show 2 * (s + 3) - 310 = n + 6 by omega] at h3
  have hp3_6 : TrapCert.inMask pAfter3 (idx (n + 6)) = true := (mask3_edge_props (n + 5)).1 hp5 hc5 hhit6
  have hc6 : trapCert311.nodeC (idx (n + 6)) = 0 := by
    have := (trap_step_c_reset (by omega : 156 ≤ s + 3) h3).2
    rwa [show 2 * (s + 3) - 310 = n + 6 by omega] at this
  have h6s := pAfter3_6steps (by omega : (n + 6) % 2 = 0) hp3_6 hc6
  have hu6 : u empty (s + 6) = false := by
    rw [u_empty_eq_mask_mod2 (by omega), show 2 * (s + 6) - 310 = n + 6 + 6 by omega]
    exact h6s.1
  rcases u_empty_gaps_155 (s + 3) (by omega) h3 with ⟨_, _, hu6'⟩ | ⟨_, _, _, _, hu8⟩
  · rw [hu6] at hu6'; exact absurd hu6' (by decide)
  · exact ⟨hu6, hu8⟩

private theorem pAfter35_step_stay {n : Nat} (hn : n % 2 = 0)
    (hp : TrapCert.inMask pAfter35 (idx n) = true) :
    TrapCert.inMask pAfter35 (idx (n + 1)) = true := by
  have hpn := idx_par_even hn
  have h := (mask3_edge_props n).2.2.1 hp
  have hn1 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 2 ∧
      ((trapCert311.nodeMask (idx (n + 1)) % 2 == 1) = true)) := by rw [hpn]; simp
  have hn2 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 4) := by rw [hpn]; simp
  simp only [hn1, hn2, ↓reduceIte] at h
  exact h

private theorem pAfter35_step_odd_lt2 {n : Nat} (hc : trapCert311.nodeC (idx n) < 2)
    (hp : TrapCert.inMask pAfter35 (idx n) = true) :
    TrapCert.inMask pAfter35 (idx (n + 1)) = true := by
  have h := (mask3_edge_props n).2.2.1 hp
  have hn1 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 2 ∧
      ((trapCert311.nodeMask (idx (n + 1)) % 2 == 1) = true)) := by omega
  have hn2 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 4) := by omega
  simp only [hn1, hn2, ↓reduceIte] at h
  exact h

private theorem pAfter35_step_odd_c3 {n : Nat} (hc : trapCert311.nodeC (idx n) = 3)
    (hp : TrapCert.inMask pAfter35 (idx n) = true) :
    TrapCert.inMask pAfter35 (idx (n + 1)) = true := by
  have h := (mask3_edge_props n).2.2.1 hp
  have hn1 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 2 ∧
      ((trapCert311.nodeMask (idx (n + 1)) % 2 == 1) = true)) := by omega
  have hn2 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 4) := by omega
  simp only [hn1, hn2, ↓reduceIte] at h
  exact h

private theorem pAfter355_step_stay {n : Nat} (hn : n % 2 = 0)
    (hp : TrapCert.inMask pAfter355 (idx n) = true) :
    TrapCert.inMask pAfter355 (idx (n + 1)) = true := by
  have hpn := idx_par_even hn
  have h := (mask3_edge_props n).2.2.2 hp
  have hn1 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 2) := by rw [hpn]; simp
  simp only [hn1, ↓reduceIte] at h
  exact h

private theorem pAfter355_step_odd_lt2 {n : Nat} (hc : trapCert311.nodeC (idx n) < 2)
    (hp : TrapCert.inMask pAfter355 (idx n) = true) :
    TrapCert.inMask pAfter355 (idx (n + 1)) = true := by
  have h := (mask3_edge_props n).2.2.2 hp
  have hn1 : ¬ (trapCert311.nodePar (idx n) = true ∧ trapCert311.nodeC (idx n) = 2) := by omega
  simp only [hn1, ↓reduceIte] at h
  exact h

/-- **No `'3553'` gap pattern from `s = 155` onward**. -/
theorem u_empty_no_gap3553 :
    ∀ s : Nat, 155 ≤ s →
      u empty s = true → u empty (s + 3) = true →
      u empty (s + 8) = true → u empty (s + 13) = true →
      u empty (s + 16) = false ∧ u empty (s + 18) = true := by
  intro s hs h0 h3 h8 h13
  have hs156 : 156 ≤ s := by
    by_cases h55 : s = 155
    · subst h55; exact absurd h0 (by rw [u_empty_155_false]; decide)
    · omega
  let n := 2 * s - 310
  have hc5 : trapCert311.nodeC (idx (n + 5)) = 2 := by
    have hc0 : trapCert311.nodeC (idx n) = 0 := (trap_step_c_reset hs156 h0).2
    have hc1 : trapCert311.nodeC (idx (n + 1)) = 0 := by rw [step_even_c (by omega), hc0]
    have hs1 := step_odd_c_of_lt2 (by omega : (n + 1) % 2 = 1) (by omega)
    have hc3 : trapCert311.nodeC (idx (n + 3)) = 1 := by rw [step_even_c (by omega), hs1.2, hc1]
    have hs2 := step_odd_c_of_lt2 (by omega : (n + 3) % 2 = 1) (by omega)
    rw [step_even_c (by omega), hs2.2, hc3]
  have hp5 := idx_par_odd (by omega : (n + 5) % 2 = 1)
  have hhit6 : ((trapCert311.nodeMask (idx (n + 6)) % 2 == 1) = true) := by
    rw [u_empty_eq_mask_mod2 (by omega : 156 ≤ s + 3)] at h3
    rwa [show 2 * (s + 3) - 310 = n + 6 by omega] at h3
  have hp3_6 : TrapCert.inMask pAfter3 (idx (n + 6)) = true := (mask3_edge_props (n + 5)).1 hp5 hc5 hhit6
  have hc6 : trapCert311.nodeC (idx (n + 6)) = 0 := by
    have := (trap_step_c_reset (by omega : 156 ≤ s + 3) h3).2
    rwa [show 2 * (s + 3) - 310 = n + 6 by omega] at this
  have h6s := pAfter3_6steps (by omega : (n + 6) % 2 = 0) hp3_6 hc6
  have h10s := pAfter3_6to10 (by omega : (n + 6 + 6) % 2 = 0) h6s.2.1 h6s.2.2
  let m := n + 16
  have hm_eq : n + 6 + 6 + 4 = m := by omega
  have hp35_m : TrapCert.inMask pAfter35 (idx m) = true := hm_eq ▸ h10s.1
  have hcm0 : trapCert311.nodeC (idx m) = 0 := hm_eq ▸ h10s.2
  have hu11_false : u empty (s + 11) = false := by
    rcases u_empty_gaps_155 (s + 8) (by omega) h8 with ⟨_, _, h11⟩ | ⟨_, _, h11, _, _⟩
    · rcases u_empty_gaps_155 (s + 11) (by omega) h11 with ⟨_, h13', _⟩ | ⟨_, h13', _, _, _⟩ <;>
      · rw [h13] at h13'; exact absurd h13' (by decide)
    · exact h11
  have hp35_1 := pAfter35_step_stay (by omega : m % 2 = 0) hp35_m
  have hcm1 : trapCert311.nodeC (idx (m + 1)) = 0 := by rw [step_even_c (by omega), hcm0]
  have hsm1 := step_odd_c_of_lt2 (by omega : (m + 1) % 2 = 1) (by omega)
  have hp35_2 := pAfter35_step_odd_lt2 (by omega : trapCert311.nodeC (idx (m + 1)) < 2) hp35_1
  have hp35_3 := pAfter35_step_stay (by omega : (m + 2) % 2 = 0) hp35_2
  have hcm3 : trapCert311.nodeC (idx (m + 3)) = 1 := by rw [step_even_c (by omega), hsm1.2, hcm1]
  have hsm3 := step_odd_c_of_lt2 (by omega : (m + 3) % 2 = 1) (by omega)
  have hp35_4 := pAfter35_step_odd_lt2 (by omega : trapCert311.nodeC (idx (m + 3)) < 2) hp35_3
  have hp35_5 : TrapCert.inMask pAfter35 (idx (m + 5)) = true :=
    pAfter35_step_stay (by omega : (m + 4) % 2 = 0) hp35_4
  have hcm5 : trapCert311.nodeC (idx (m + 5)) = 2 := by rw [step_even_c (by omega), hsm3.2, hcm3]
  have hnohit6 : ((trapCert311.nodeMask (idx (m + 6)) % 2 == 1) = false) := by
    rw [u_empty_eq_mask_mod2 (by omega : 156 ≤ s + 11)] at hu11_false
    rwa [show 2 * (s + 11) - 310 = m + 6 by omega] at hu11_false
  have hp35_6 : TrapCert.inMask pAfter35 (idx (m + 6)) = true := by
    have h := (mask3_edge_props (m + 5)).2.2.1 hp35_5
    have hn1 : ¬ (trapCert311.nodePar (idx (m + 5)) = true ∧ trapCert311.nodeC (idx (m + 5)) = 2 ∧
        ((trapCert311.nodeMask (idx (m + 5 + 1)) % 2 == 1) = true)) := by
      intro a; have := a.2.2; rw [show m + 5 + 1 = m + 6 by omega, hnohit6] at this; exact absurd this (by decide)
    have hn2 : ¬ (trapCert311.nodePar (idx (m + 5)) = true ∧ trapCert311.nodeC (idx (m + 5)) = 4) := by omega
    simp only [hn1, hn2, ↓reduceIte] at h
    exact h
  have hcm6 : trapCert311.nodeC (idx (m + 6)) = 3 := by
    rcases step_odd_c2 (by omega : (m + 5) % 2 = 1) hcm5 with ⟨hm, _⟩ | ⟨_, hc⟩
    · rw [hnohit6] at hm; exact absurd hm (by decide)
    · exact hc
  have hp35_7 := pAfter35_step_stay (by omega : (m + 6) % 2 = 0) hp35_6
  have hcm7 : trapCert311.nodeC (idx (m + 7)) = 3 := by rw [step_even_c (by omega), hcm6]
  have hsm7 := step_odd_c3 (by omega : (m + 7) % 2 = 1) hcm7
  have hp35_8 := pAfter35_step_odd_c3 hcm7 hp35_7
  have hp35_9 : TrapCert.inMask pAfter35 (idx (m + 9)) = true :=
    pAfter35_step_stay (by omega : (m + 8) % 2 = 0) hp35_8
  have hcm9 : trapCert311.nodeC (idx (m + 9)) = 4 := by rw [step_even_c (by omega), hsm7.2]
  have hpm9 := idx_par_odd (by omega : (m + 9) % 2 = 1)
  have hsm9 := step_odd_c4 (by omega : (m + 9) % 2 = 1) hcm9
  have hp355_10 : TrapCert.inMask pAfter355 (idx (m + 10)) = true := by
    have h := (mask3_edge_props (m + 9)).2.2.1 hp35_9
    have hn1 : ¬ (trapCert311.nodePar (idx (m + 9)) = true ∧ trapCert311.nodeC (idx (m + 9)) = 2 ∧
        ((trapCert311.nodeMask (idx (m + 9 + 1)) % 2 == 1) = true)) := by omega
    have hhec : trapCert311.nodePar (idx (m + 9)) = true ∧ trapCert311.nodeC (idx (m + 9)) = 4 := ⟨hpm9, hcm9⟩
    simp only [hn1, ↓reduceIte] at h
    simp only [hhec] at h
    exact h
  let p := m + 10
  have hcp0 : trapCert311.nodeC (idx p) = 0 := hsm9.2
  have hp355_1 := pAfter355_step_stay (by omega : p % 2 = 0) hp355_10
  have hcp1 : trapCert311.nodeC (idx (p + 1)) = 0 := by rw [step_even_c (by omega), hcp0]
  have hsp1 := step_odd_c_of_lt2 (by omega : (p + 1) % 2 = 1) (by omega)
  have hp355_2 := pAfter355_step_odd_lt2 (by omega : trapCert311.nodeC (idx (p + 1)) < 2) hp355_1
  have hp355_3 := pAfter355_step_stay (by omega : (p + 2) % 2 = 0) hp355_2
  have hcp3 : trapCert311.nodeC (idx (p + 3)) = 1 := by rw [step_even_c (by omega), hsp1.2, hcp1]
  have hsp3 := step_odd_c_of_lt2 (by omega : (p + 3) % 2 = 1) (by omega)
  have hp355_4 := pAfter355_step_odd_lt2 (by omega : trapCert311.nodeC (idx (p + 3)) < 2) hp355_3
  have hp355_5 : TrapCert.inMask pAfter355 (idx (p + 5)) = true :=
    pAfter355_step_stay (by omega : (p + 4) % 2 = 0) hp355_4
  have hcp5 : trapCert311.nodeC (idx (p + 5)) = 2 := by rw [step_even_c (by omega), hsp3.2, hcp3]
  have hpp5 := idx_par_odd (by omega : (p + 5) % 2 = 1)
  have hfinal : ((trapCert311.nodeMask (idx (p + 6)) % 2 == 1) = false) := by
    have h := (mask3_edge_props (p + 5)).2.2.2 hp355_5
    have hhec : trapCert311.nodePar (idx (p + 5)) = true ∧ trapCert311.nodeC (idx (p + 5)) = 2 := ⟨hpp5, hcp5⟩
    simp only [hhec] at h
    exact h
  have hu16 : u empty (s + 16) = false := by
    rw [u_empty_eq_mask_mod2 (by omega), show 2 * (s + 16) - 310 = p + 6 by omega]
    exact hfinal
  rcases u_empty_gaps_155 (s + 13) (by omega) h13 with ⟨_, _, hu16'⟩ | ⟨_, _, _, _, hu18⟩
  · rw [hu16] at hu16'; exact absurd hu16' (by decide)
  · exact ⟨hu16, hu18⟩

/-! ## Section 3: Self-contained Stage-1 Renormalization (`recon_translate_8`, `finite_transfer_8`) -/

def Spaced (G : Nat → Bool) : Prop :=
  ∀ r, G r = true → G (r + 1) = false ∧ G (r + 2) = false

def boundary (G : Nat → Bool) (t : Nat) : Bool :=
  if t % 2 = 0 then !(G (t / 2)) else true

def transform (G : Nat → Bool) (r : Nat) : Bool :=
  xor (G (r + 2)) (G (r + 4))

theorem boundary_even (G : Nat → Bool) (r : Nat) : boundary G (2 * r) = !(G r) := by
  unfold boundary
  simp [show 2 * r % 2 = 0 by omega, show 2 * r / 2 = r by omega]

theorem boundary_odd (G : Nat → Bool) (r : Nat) : boundary G (2 * r + 1) = true := by
  unfold boundary
  simp

private theorem spaced_h1 {G : Nat → Bool} (h : Spaced G) (r : Nat) :
    (G r && G (r + 1)) = false := by
  cases hg : G r
  · rfl
  · simp [(h r hg).1]

private theorem spaced_h2 {G : Nat → Bool} (h : Spaced G) (r : Nat) :
    (G r && G (r + 2)) = false := by
  cases hg : G r
  · rfl
  · simp [(h r hg).2]

private theorem recon_1_even (G : Nat → Bool) (r : Nat) :
    recon (boundary G) 1 (2 * r) = !(G r) := by
  rw [recon, boundary_even]

private theorem recon_1_odd (G : Nat → Bool) (r : Nat) :
    recon (boundary G) 1 (2 * r + 1) = true := by
  rw [recon, boundary_odd]

private theorem recon_2_even (G : Nat → Bool) (r : Nat) :
    recon (boundary G) 2 (2 * r) = G r := by
  rw [recon_two, recon_1_odd, recon_1_even, show recon (boundary G) 0 (2 * r) = false by rw [recon]]
  cases G r <;> rfl

private theorem recon_2_odd (G : Nat → Bool) (r : Nat) :
    recon (boundary G) 2 (2 * r + 1) = G (r + 1) := by
  rw [recon_two, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, recon_1_even, recon_1_odd,
    show recon (boundary G) 0 (2 * r + 1) = false by rw [recon]]
  cases G (r + 1) <;> rfl

private theorem recon_3_even {G : Nat → Bool} (h : Spaced G) (r : Nat) :
    recon (boundary G) 3 (2 * r) = !(G (r + 1)) := by
  rw [recon_two, recon_2_odd, recon_2_even, recon_1_even]
  have h1 := spaced_h1 h r
  cases hg0 : G r <;> cases hg1 : G (r + 1) <;> simp_all

private theorem recon_3_odd (G : Nat → Bool) (r : Nat) :
    recon (boundary G) 3 (2 * r + 1) = !(G (r + 1)) := by
  rw [recon_two, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, recon_2_even, recon_2_odd, recon_1_odd]
  cases G (r + 1) <;> rfl

private theorem recon_4_even {G : Nat → Bool} (h : Spaced G) (r : Nat) :
    recon (boundary G) 4 (2 * r) = false := by
  rw [recon_two, recon_3_odd, recon_3_even h, recon_2_even]
  have h1 := spaced_h1 h r
  cases hg0 : G r <;> cases hg1 : G (r + 1) <;> simp_all

private theorem recon_4_odd {G : Nat → Bool} (h : Spaced G) (r : Nat) :
    recon (boundary G) 4 (2 * r + 1) = G (r + 2) := by
  rw [recon_two, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, recon_3_even h, recon_3_odd, recon_2_odd]
  cases G (r + 1) <;> cases G (r + 2) <;> rfl

private theorem recon_5_even {G : Nat → Bool} (h : Spaced G) (r : Nat) :
    recon (boundary G) 5 (2 * r) = !(G (r + 1) || G (r + 2)) := by
  rw [recon_two, recon_4_odd h, recon_4_even h, recon_3_even h]
  have h1 := spaced_h1 h (r + 1)
  cases hg1 : G (r + 1) <;> cases hg2 : G (r + 2) <;> simp_all

private theorem recon_5_odd {G : Nat → Bool} (h : Spaced G) (r : Nat) :
    recon (boundary G) 5 (2 * r + 1) = !(G (r + 1)) := by
  rw [recon_two, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, recon_4_even h, recon_4_odd h, recon_3_odd]
  have h1 := spaced_h1 h (r + 1)
  cases hg1 : G (r + 1) <;> cases hg2 : G (r + 2) <;> simp_all

private theorem recon_6_even {G : Nat → Bool} (h : Spaced G) (r : Nat) :
    recon (boundary G) 6 (2 * r) = G (r + 2) := by
  rw [recon_two, recon_5_odd h, recon_5_even h, recon_4_even h]
  have h1 := spaced_h1 h (r + 1)
  cases hg1 : G (r + 1) <;> cases hg2 : G (r + 2) <;> simp_all

private theorem recon_6_odd {G : Nat → Bool} (h : Spaced G) (r : Nat) :
    recon (boundary G) 6 (2 * r + 1) = xor (G (r + 1)) (xor (G (r + 2)) (G (r + 3))) := by
  rw [recon_two, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, recon_5_even h, recon_5_odd h, recon_4_odd h]
  have h1 := spaced_h1 h (r + 1)
  have h2 := spaced_h2 h (r + 1)
  have h1' := spaced_h1 h (r + 2)
  cases hg1 : G (r + 1) <;> cases hg2 : G (r + 2) <;> cases hg3 : G (r + 3) <;> simp_all

private theorem recon_7_even {G : Nat → Bool} (h : Spaced G) (r : Nat) :
    recon (boundary G) 7 (2 * r) = !(G (r + 2) || G (r + 3)) := by
  rw [recon_two, recon_6_odd h, recon_6_even h, recon_5_even h]
  have h1 := spaced_h1 h (r + 1)
  have h2 := spaced_h2 h (r + 1)
  have h1' := spaced_h1 h (r + 2)
  cases hg1 : G (r + 1) <;> cases hg2 : G (r + 2) <;> cases hg3 : G (r + 3) <;> simp_all

private theorem recon_7_odd {G : Nat → Bool} (h : Spaced G) (r : Nat) :
    recon (boundary G) 7 (2 * r + 1) = !(G (r + 3)) := by
  rw [recon_two, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, recon_6_even h, recon_6_odd h, recon_5_odd h]
  have h1 := spaced_h1 h (r + 1)
  have h2 := spaced_h2 h (r + 1)
  have h1' := spaced_h1 h (r + 2)
  cases hg1 : G (r + 1) <;> cases hg2 : G (r + 2) <;> cases hg3 : G (r + 3) <;> simp_all

theorem recon_8_even_of_spaced {G : Nat → Bool} (h : Spaced G) (r : Nat) :
    recon (boundary G) 8 (2 * r) = false := by
  rw [recon_two, recon_7_odd h, recon_7_even h, recon_6_even h]
  have h1' := spaced_h1 h (r + 2)
  cases hg2 : G (r + 2) <;> cases hg3 : G (r + 3) <;> simp_all

private theorem recon_8_odd {G : Nat → Bool} (h : Spaced G) (r : Nat) :
    recon (boundary G) 8 (2 * r + 1) = xor (G (r + 3)) (G (r + 4)) := by
  rw [recon_two, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, recon_7_even h, recon_7_odd h, recon_6_odd h]
  have h11 := spaced_h1 h (r + 1)
  have h21 := spaced_h2 h (r + 1)
  have h12 := spaced_h1 h (r + 2)
  have h22 := spaced_h2 h (r + 2)
  have h13 := spaced_h1 h (r + 3)
  cases hg1 : G (r + 1) <;> cases hg2 : G (r + 2) <;> cases hg3 : G (r + 3) <;>
    cases hg4 : G (r + 4) <;> simp_all

theorem recon_9_of_spaced {G : Nat → Bool} (h : Spaced G) :
    ∀ t : Nat, recon (boundary G) 9 t = boundary (transform G) t := by
  intro t
  obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r ∨ t = 2 * r + 1 := ⟨t / 2, by omega⟩
  · rw [recon_two, recon_8_odd h, recon_8_even_of_spaced h, recon_7_even h, boundary_even, transform]
    have h22 := spaced_h2 h (r + 2)
    have h12 := spaced_h1 h (r + 2)
    have h13 := spaced_h1 h (r + 3)
    cases hg2 : G (r + 2) <;> cases hg3 : G (r + 3) <;> cases hg4 : G (r + 4) <;> simp_all
  · rw [recon_two, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, recon_8_even_of_spaced h,
      recon_8_odd h, recon_7_odd h, boundary_odd]
    have h13 := spaced_h1 h (r + 3)
    cases hg3 : G (r + 3) <;> cases hg4 : G (r + 4) <;> simp_all

theorem recon_10_of_spaced {G : Nat → Bool} (h : Spaced G) :
    ∀ t : Nat, recon (boundary G) 10 t = recon (boundary (transform G)) 2 t := by
  intro t
  rw [recon_two (boundary G) 8 t, recon_two (boundary (transform G)) 0 t,
    recon_9_of_spaced h (t + 1), recon_9_of_spaced h t,
    show recon (boundary (transform G)) 0 t = false by rw [recon],
    show recon (boundary (transform G)) 1 (t + 1) = boundary (transform G) (t + 1) by rw [recon],
    show recon (boundary (transform G)) 1 t = boundary (transform G) t by rw [recon]]
  obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r ∨ t = 2 * r + 1 := ⟨t / 2, by omega⟩
  · rw [recon_8_even_of_spaced h]
  · rw [boundary_odd]; simp

theorem recon_translate_8 {G : Nat → Bool} (h : Spaced G) :
    ∀ m t : Nat, recon (boundary G) (m + 9) t = recon (boundary (transform G)) (m + 1) t := by
  have key : ∀ m, (∀ t, recon (boundary G) (m + 9) t = recon (boundary (transform G)) (m + 1) t) ∧
      (∀ t, recon (boundary G) (m + 10) t = recon (boundary (transform G)) (m + 2) t) := by
    intro m
    induction m with
    | zero => exact ⟨fun t => recon_9_of_spaced h t, fun t => recon_10_of_spaced h t⟩
    | succ m ih =>
      refine ⟨ih.2, fun t => ?_⟩
      rw [show m + 1 + 10 = (m + 9) + 2 by omega, show m + 1 + 2 = (m + 1) + 2 by omega,
        recon_two (boundary G) (m + 9) t, recon_two (boundary (transform G)) (m + 1) t,
        ih.2 (t + 1), ih.2 t, ih.1 t]
  exact fun m t => (key m).1 t

def RowZeroFinite (a : Nat → Bool) (W : Nat) : Prop :=
  ∀ k, W < k → recon a k 0 = false

def Occurs010 (a : Nat → Bool) (K : Nat) : Prop :=
  recon a (K + 1) 1 = false ∧ recon a (K + 2) 1 = true ∧ recon a (K + 3) 1 = false

def Unbounded010 (a : Nat → Bool) : Prop :=
  ∀ W, ∃ K, W ≤ K ∧ Occurs010 a K

def UnboundedRow1Black (a : Nat → Bool) : Prop :=
  ∀ W, ∃ j, W ≤ j ∧ recon a (j + 1) 1 = true

def EventuallyAllBlack (a : Nat → Bool) : Prop :=
  ∃ W, ∀ k, W < k → recon a k 0 = true

theorem finite_transfer_8 {G : Nat → Bool} (h : Spaced G) {W : Nat}
    (hf : RowZeroFinite (boundary G) W) :
    RowZeroFinite (boundary (transform G)) W := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [← recon_translate_8 h m 0]
  exact hf (m + 9) (by omega)

/-! ## Section 4: `sinkGate` exact shift & `CQ01Empty` bridge -/

def sinkGate (r : Nat) : Bool := u empty (157 + r)

theorem sinkGate_zero : sinkGate 0 = true := u_empty_157

theorem sinkGate_spaced : Spaced sinkGate := by
  intro r hr
  unfold sinkGate at hr ⊢
  rcases u_empty_gaps_155 (157 + r) (by omega) hr with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · refine ⟨?_, ?_⟩
    · rwa [show 157 + (r + 1) = 157 + r + 1 by omega]
    · rwa [show 157 + (r + 2) = 157 + r + 2 by omega]
  · refine ⟨?_, ?_⟩
    · rwa [show 157 + (r + 1) = 157 + r + 1 by omega]
    · rwa [show 157 + (r + 2) = 157 + r + 2 by omega]

theorem sinkGate_no33 (r : Nat) (h0 : sinkGate r = true) (h3 : sinkGate (r + 3) = true) :
    sinkGate (r + 6) = false ∧ sinkGate (r + 8) = true := by
  unfold sinkGate at h0 h3 ⊢
  have h3' : u empty (157 + r + 3) = true := by rw [Nat.add_assoc]; exact h3
  have := u_empty_no_gap33 (157 + r) (by omega) h0 h3'
  refine ⟨?_, ?_⟩
  · rw [show 157 + (r + 6) = 157 + r + 6 by omega]; exact this.1
  · rw [show 157 + (r + 8) = 157 + r + 8 by omega]; exact this.2

theorem sinkGate_no3553 (r : Nat) (h0 : sinkGate r = true) (h3 : sinkGate (r + 3) = true)
    (h8 : sinkGate (r + 8) = true) (h13 : sinkGate (r + 13) = true) :
    sinkGate (r + 16) = false ∧ sinkGate (r + 18) = true := by
  unfold sinkGate at h0 h3 h8 h13 ⊢
  have h3'  : u empty (157 + r + 3) = true  := by rw [Nat.add_assoc]; exact h3
  have h8'  : u empty (157 + r + 8) = true  := by rw [Nat.add_assoc]; exact h8
  have h13' : u empty (157 + r + 13) = true := by rw [Nat.add_assoc]; exact h13
  have := u_empty_no_gap3553 (157 + r) (by omega) h0 h3' h8' h13'
  refine ⟨?_, ?_⟩
  · rw [show 157 + (r + 16) = 157 + r + 16 by omega]; exact this.1
  · rw [show 157 + (r + 18) = 157 + r + 18 by omega]; exact this.2

theorem rowZeroFinite_shift {a : Nat → Bool} {W : Nat} (hf : RowZeroFinite a W) (n : Nat) :
    RowZeroFinite (fun t => a (t + n)) (W + n) := by
  intro k hk
  rw [← recon_shift a n k 0, Nat.zero_add, ← zrow_lam]
  exact zrow_fin (fun j hj => by rw [lam]; exact hf j hj) n k (by omega)

theorem eventuallyAllBlack_imp_rowZeroFinite_shift {a : Nat → Bool} (h : EventuallyAllBlack a) :
    ∃ M, RowZeroFinite (fun t => a (t + 1)) M := by
  obtain ⟨W, hW⟩ := h
  refine ⟨W + 1, fun k hk => ?_⟩
  rw [← recon_shift a 1 k 0, Nat.zero_add]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hrec := recon_two a m 0
  have h0 := hW m (by omega)
  have h1 := hW (m + 1) (by omega)
  have h2 := hW (m + 2) (by omega)
  rw [h0, h1, h2] at hrec
  by_cases hv : recon a (m + 1) 1 = true
  · rw [hv] at hrec; simp at hrec
  · cases hc : recon a (m + 1) 1
    · rfl
    · exact absurd hc hv

def aPsi (t : Nat) : Bool := zrow (Psi empty) t 1

theorem aPsi_even (s : Nat) : aPsi (2 * s) = true := by
  unfold aPsi; rw [Psi_col, alt_even]

theorem aPsi_odd (s : Nat) : aPsi (2 * s + 1) = !(u empty s) := by
  unfold aPsi; rw [Psi_col, alt_odd]

theorem boundary_sinkGate_eq (t : Nat) : boundary sinkGate t = aPsi (t + 315) := by
  obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r ∨ t = 2 * r + 1 := ⟨t / 2, by omega⟩
  · rw [boundary_even, show 2 * r + 315 = 2 * (157 + r) + 1 by omega, aPsi_odd]; rfl
  · rw [boundary_odd, show (2 * r + 1) + 315 = 2 * (158 + r) by omega, aPsi_even]

theorem finSupp_Psi_imp_rowZeroFinite_sinkGate (h : FinSupp (Psi empty)) :
    ∃ W, RowZeroFinite (boundary sinkGate) W := by
  obtain ⟨W, hW⟩ := h
  have ha : RowZeroFinite aPsi W := by
    intro k hk
    have e : zrow (Psi empty) 0 k = recon aPsi k 0 := history_eq_recon (Psi empty) k 0
    have hz : zrow (Psi empty) 0 k = false := by
      rw [zrow_zero_of_pos _ (by omega)]; exact hW k hk
    rw [← e]; exact hz
  have hs := rowZeroFinite_shift ha 315
  refine ⟨W + 315, fun k hk => ?_⟩
  have hfn : (fun t => aPsi (t + 315)) = boundary sinkGate :=
    funext fun t => (boundary_sinkGate_eq t).symm
  rw [← hfn]; exact hs k hk

theorem rowZeroFinite_not_unboundedRow1Black (a : Nat → Bool) {W : Nat}
    (hf : RowZeroFinite a W) : ¬ UnboundedRow1Black a := by
  intro hu
  obtain ⟨j, hjW, hj⟩ := hu (W + 1)
  have hr : recon a (j + 1) 1 = false := by
    rw [← zrow_lam]
    exact zrow_fin (fun k hk => by rw [lam]; exact hf k hk) 1 (j + 1) (by omega)
  rw [hr] at hj
  exact Bool.noConfusion hj

theorem unboundedRow1Black_not_rowZeroFinite (a : Nat → Bool)
    (hu : UnboundedRow1Black a) : ∀ W, ¬ RowZeroFinite a W :=
  fun _ hf => rowZeroFinite_not_unboundedRow1Black a hf hu

theorem unbounded010_not_rowZeroFinite (a : Nat → Bool)
    (hu : Unbounded010 a) : ∀ W, ¬ RowZeroFinite a W := by
  apply unboundedRow1Black_not_rowZeroFinite
  intro W
  obtain ⟨K, hKW, _, hK2, _⟩ := hu W
  exact ⟨K + 1, by omega, hK2⟩

theorem CQ01Empty_of_not_rowZeroFinite_sinkGate
    (h : ∀ W, ¬ RowZeroFinite (boundary sinkGate) W) : CQ01Empty := by
  intro hfin
  obtain ⟨W, hW⟩ := finSupp_Psi_imp_rowZeroFinite_sinkGate hfin
  exact h W hW

theorem CQ01Empty_of_unboundedRow1Black_sinkGate
    (h : UnboundedRow1Black (boundary sinkGate)) : CQ01Empty :=
  CQ01Empty_of_not_rowZeroFinite_sinkGate (unboundedRow1Black_not_rowZeroFinite _ h)

theorem CQ01Empty_of_unbounded010_sinkGate
    (h : Unbounded010 (boundary sinkGate)) : CQ01Empty :=
  CQ01Empty_of_not_rowZeroFinite_sinkGate (unbounded010_not_rowZeroFinite _ h)

theorem CQ01Empty_of_unboundedRow1Black_transform_sinkGate
    (h : UnboundedRow1Black (boundary (transform sinkGate))) : CQ01Empty := by
  apply CQ01Empty_of_not_rowZeroFinite_sinkGate
  intro W hf
  exact unboundedRow1Black_not_rowZeroFinite _ h W (finite_transfer_8 sinkGate_spaced hf)

theorem CQ01Empty_of_unbounded010_transform_sinkGate
    (h : Unbounded010 (boundary (transform sinkGate))) : CQ01Empty := by
  apply CQ01Empty_of_not_rowZeroFinite_sinkGate
  intro W hf
  exact unbounded010_not_rowZeroFinite _ h W (finite_transfer_8 sinkGate_spaced hf)

#print axioms u_empty_155_false
#print axioms u_empty_157
#print axioms u_empty_gaps_155
#print axioms u_empty_no_gap33
#print axioms u_empty_no_gap3553
#print axioms recon_translate_8
#print axioms finite_transfer_8
#print axioms sinkGate_spaced
#print axioms sinkGate_no33
#print axioms sinkGate_no3553
#print axioms eventuallyAllBlack_imp_rowZeroFinite_shift
#print axioms CQ01Empty_of_not_rowZeroFinite_sinkGate
#print axioms CQ01Empty_of_unboundedRow1Black_sinkGate
#print axioms CQ01Empty_of_unbounded010_sinkGate
#print axioms CQ01Empty_of_unboundedRow1Black_transform_sinkGate
#print axioms CQ01Empty_of_unbounded010_transform_sinkGate

end Sink1570RenormBridge
end Ruliology.CellularAutomata
'''


def main():
    data = build_cert_and_masks()
    print("Built Sink1570 cert:", {k: v for k, v in data.items() if isinstance(v, tuple) or k in ("m0", "par0", "c0")})
    txt = LEAN_TEMPLATE
    txt = txt.replace("__M311__", str(data["m0"]))
    txt = txt.replace("__M315__", "60071")
    txt = txt.replace("__STATE_P__", str(data["state_p"]))
    txt = txt.replace("__NEXT_P__", str(data["next_p"]))
    txt = txt.replace("__P_AFTER3__", str(data["p_after3"]))
    txt = txt.replace("__P_AFTER35__", str(data["p_after35"]))
    txt = txt.replace("__P_AFTER355__", str(data["p_after355"]))
    OUT_LEAN.write_text(txt, encoding="utf-8")
    print(f"Wrote {OUT_LEAN} ({len(txt)} chars, {len(txt.splitlines())} lines)")


if __name__ == "__main__":
    main()
