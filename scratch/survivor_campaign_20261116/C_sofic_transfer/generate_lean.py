"""Generate C_sofic_transfer/SoficTransfer.lean containing:
1. Exact local BAD5 characterization (row t -> t+1, row 0 -> row 1, Theta + two_step_shift).
2. Exact (1000)^inf counterexample proved via decide (zero sorry):
   - Theta f1000 = th1000 (temporal period 8 everywhere, spatial period 7 from k >= 10)
   - Avoids 010 in row 1 for all K >= 1 (at K,K+1,K+2) and all K >= 0 (at K+1,K+2,K+3)
   - All shifts sigma^n f1000 avoid 010 in row 1 from K >= 9 onward
   - Refutes unconstrained Uniform/8-shift 3A and proves unconstrained Theta f can enter Z_odd <= Y forever.
3. Exact finite-horizon W=13 29-step collapse lemma to the 76 words of Z_odd via decide +kernel!
"""
from __future__ import annotations
import json
from pathlib import Path

OUT = Path(__file__).parent
data = json.loads((OUT / "certificates_and_entropies.json").read_text())
masks_hex = data["w13_masks_hex"]
counts = data["w13_counts"]
assert len(masks_hex) == 29 and counts[-1] == 76

# Build w13Masks definition in Lean as a helper function matching Fin 29 -> Nat
mask_defs = []
for i, h in enumerate(masks_hex):
    mask_defs.append(f"  | {i} => {h}")

lean_template = r'''import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Symbolic-Dynamics (`Z_odd`, `BAD5`) Transfer Theorems for Rule 30 Zero-Boundary Left Half

This module establishes:
1. **Exact local `BAD5` characterization**: `010` occurs at `(K+1, K+2, K+3)` in `zrow L (t+1)`
   if and only if the length-5 row-`t` block `(zrow L t K, ..., zrow L t (K+4))` lies in
   `BAD5 = {00011, 01101, 10101, 11101}`, lifted to `Theta f` and `two_step_shift`.
2. **Exact `(1000)^∞` counterexample (pure `decide`, zero `sorry`)**:
   For `f1000 s := (s % 4 == 0)`, `Theta f1000` enters `(0000001)^∞` at `k = 10` with exact
   temporal period `8` (`zrow (Theta f1000) 8 = Theta f1000`), avoids `010` in row 1 at `(K+1..K+3)`
   for ALL `K`, and for ALL shifts `n` avoids `010` in row 1 from `K ≥ 9` onward. Thus
   unconstrained Uniform/8-shift 3A is false, and unconstrained `Theta f` can remain in `Z_odd ⊆ Y` forever.
3. **Finite-horizon `Z_odd` collapse (`W = 13`, `29` iterations of `F^2`, pure `decide +kernel`)**:
   Any configuration `L` avoiding `BAD5` across rows `0, 2, ..., 56` on a width-`125` cone forces
   its central length-`13` word to belong to `Z_odd` (the `76` words of the `14` primitive cycles,
   zero connecting edges), specialized directly to `Theta f` across `29` shifts via `two_step_shift`.
-/

namespace Ruliology.CellularAutomata
namespace SoficTransfer

open Rule30ZeroBoundary

theorem zrow_Theta_even (f : Nat → Bool) :
    ∀ S, zrow (Theta f) (2 * S) = Theta (fun s => f (s + S))
  | 0 => by
    funext k
    cases k with
    | zero => exact (zrow_lam (alt f) 0 0).symm
    | succ k' => rfl
  | S + 1 => by
    funext k
    rw [show 2 * (S + 1) = 2 * S + 2 by omega, zrow_shift, zrow_Theta_even f S, two_step_shift]
    congr 1
    funext s
    rw [show s + 1 + S = s + (S + 1) by omega]

/-! ## Part 1: Exact `BAD5` Characterization -/

def is010 (a b c : Bool) : Bool := !a && b && !c

def inBAD5 (x0 x1 x2 x3 x4 : Bool) : Bool :=
  (!x0 && !x1 && !x2 && x3 && x4) ||
  (!x0 && x1 && x2 && !x3 && x4) ||
  (x0 && !x1 && x2 && !x3 && x4) ||
  (x0 && x1 && x2 && !x3 && x4)

theorem local_010_iff_inBAD5 (x0 x1 x2 x3 x4 : Bool) :
    is010 (xor x2 (x1 || x0)) (xor x3 (x2 || x1)) (xor x4 (x3 || x2)) =
      inBAD5 x0 x1 x2 x3 x4 := by
  revert x0 x1 x2 x3 x4
  decide

theorem zrow_succ_010_iff_BAD5 (L : Nat → Bool) (t K : Nat) :
    is010 (zrow L (t + 1) (K + 1)) (zrow L (t + 1) (K + 2)) (zrow L (t + 1) (K + 3)) =
      inBAD5 (zrow L t K) (zrow L t (K + 1)) (zrow L t (K + 2)) (zrow L t (K + 3)) (zrow L t (K + 4)) := by
  rw [zrow_succ L t K, zrow_succ L t (K + 1), zrow_succ L t (K + 2)]
  exact local_010_iff_inBAD5 _ _ _ _ _

theorem zrow_row1_010_iff_BAD5_pos (L : Nat → Bool) (K : Nat) (hK : 1 ≤ K) :
    is010 (zrow L 1 (K + 1)) (zrow L 1 (K + 2)) (zrow L 1 (K + 3)) =
      inBAD5 (L K) (L (K + 1)) (L (K + 2)) (L (K + 3)) (L (K + 4)) := by
  have h0 := zrow_succ_010_iff_BAD5 L 0 K
  rw [zrow_zero_of_pos L hK, zrow_zero_of_pos L (by omega), zrow_zero_of_pos L (by omega),
      zrow_zero_of_pos L (by omega), zrow_zero_of_pos L (by omega)] at h0
  exact h0

theorem zrow_row1_010_at_0_iff_BAD5 (L : Nat → Bool) :
    is010 (zrow L 1 1) (zrow L 1 2) (zrow L 1 3) =
      inBAD5 false (L 1) (L 2) (L 3) (L 4) := by
  have h0 := zrow_succ_010_iff_BAD5 L 0 0
  rw [zrow_wall L 0, zrow_zero_of_pos L (by omega), zrow_zero_of_pos L (by omega),
      zrow_zero_of_pos L (by omega), zrow_zero_of_pos L (by omega)] at h0
  exact h0

theorem zrow_odd_Theta_eq (f : Nat → Bool) (n k : Nat) :
    zrow (Theta f) (2 * n + 1) k = zrow (Theta (fun s => f (s + n))) 1 k := by
  rw [show 2 * n + 1 = 2 * n + 1 from rfl, zrow_shift, zrow_Theta_even]

theorem zrow_odd_Theta_010_iff_BAD5 (f : Nat → Bool) (n K : Nat) :
    is010 (zrow (Theta f) (2 * n + 1) (K + 1))
          (zrow (Theta f) (2 * n + 1) (K + 2))
          (zrow (Theta f) (2 * n + 1) (K + 3)) =
      inBAD5 (zrow (Theta f) (2 * n) K)
             (zrow (Theta f) (2 * n) (K + 1))
             (zrow (Theta f) (2 * n) (K + 2))
             (zrow (Theta f) (2 * n) (K + 3))
             (zrow (Theta f) (2 * n) (K + 4)) :=
  zrow_succ_010_iff_BAD5 (Theta f) (2 * n) K

theorem recon_alt_row1_010_iff_BAD5 (f : Nat → Bool) (K : Nat) (hK : 1 ≤ K) :
    is010 (recon (alt f) (K + 1) 1) (recon (alt f) (K + 2) 1) (recon (alt f) (K + 3) 1) =
      inBAD5 (Theta f K) (Theta f (K + 1)) (Theta f (K + 2)) (Theta f (K + 3)) (Theta f (K + 4)) := by
  change is010 (recon (alt f) (K + 1) 1) (recon (alt f) (K + 2) 1) (recon (alt f) (K + 3) 1) = _
  rw [← zrow_lam (alt f) 1 (K + 1), ← zrow_lam (alt f) 1 (K + 2), ← zrow_lam (alt f) 1 (K + 3)]
  exact zrow_row1_010_iff_BAD5_pos (Theta f) K hK

/-! ## Part 2: Light-Cone Congruence & The `(1000)^∞` Ether Counterexample -/

theorem zrow_cone_eq (L1 L2 : Nat → Bool) :
    ∀ t k, (∀ j, k - t ≤ j → j ≤ k + t → j = 0 ∨ L1 j = L2 j) →
      zrow L1 t k = zrow L2 t k
  | 0, k, h => by
    cases k with
    | zero => rfl
    | succ k' =>
      have hk := h (k' + 1) (by omega) (by omega)
      rcases hk with h0 | heq
      · omega
      · simpa [zrow] using heq
  | t + 1, k, h => by
    cases k with
    | zero => rfl
    | succ m =>
      rw [zrow_succ, zrow_succ]
      have h0 := zrow_cone_eq L1 L2 t m (fun j hj1 hj2 => h j (by omega) (by omega))
      have h1 := zrow_cone_eq L1 L2 t (m + 1) (fun j hj1 hj2 => h j (by omega) (by omega))
      have h2 := zrow_cone_eq L1 L2 t (m + 2) (fun j hj1 hj2 => h j (by omega) (by omega))
      rw [h0, h1, h2]

theorem zrow_shift_spatial_per7 (L : Nat → Bool) (hper : ∀ j, 1 ≤ j → L (j + 7) = L j) :
    ∀ t k, t + 1 ≤ k → zrow L t (k + 7) = zrow L t k
  | 0, k, hk => by
    rw [zrow_zero_of_pos L (by omega), zrow_zero_of_pos L (by omega)]
    exact hper k hk
  | t + 1, k, hk => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show m + 1 + 7 = (m + 7) + 1 by omega, zrow_succ, zrow_succ]
    have h0 := zrow_shift_spatial_per7 L hper t m (by omega)
    have h1 := zrow_shift_spatial_per7 L hper t (m + 1) (by omega)
    have h2 := zrow_shift_spatial_per7 L hper t (m + 2) (by omega)
    rw [show m + 7 + 2 = (m + 2) + 7 by omega,
        show m + 7 + 1 = (m + 1) + 7 by omega]
    rw [h0, h1, h2]

theorem zrow_shift_spatial_mul7 (L : Nat → Bool) (hper : ∀ j, 1 ≤ j → L (j + 7) = L j) :
    ∀ q t k, t + 1 ≤ k → zrow L t (k + 7 * q) = zrow L t k
  | 0, t, k, hk => by simp
  | q + 1, t, k, hk => by
    rw [show k + 7 * (q + 1) = (k + 7 * q) + 7 by omega,
        zrow_shift_spatial_per7 L hper t (k + 7 * q) (by omega),
        zrow_shift_spatial_mul7 L hper q t k hk]

def f1000 (s : Nat) : Bool := (s % 4 == 0)

def th1000 (k : Nat) : Bool :=
  match k with
  | 0 => false
  | 1 => true
  | 2 => false
  | 3 => true
  | 4 => true
  | 5 => true
  | 6 => false
  | 7 => false
  | 8 => false
  | 9 => true
  | k => (k % 7 == 2)

def th1000Mod7 (k : Nat) : Bool := (k % 7 == 2)

theorem th1000Mod7_per7 (j : Nat) (_ : 1 ≤ j) : th1000Mod7 (j + 7) = th1000Mod7 j := by
  simp [th1000Mod7, Nat.add_mod_right]

theorem th1000_eq_mod7 (j : Nat) (hj : 10 ≤ j) : th1000 j = th1000Mod7 j := by
  rcases Nat.lt_or_ge j 10 with hlt | _
  · omega
  · match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
    | n + 10 => rfl

theorem zrow_th1000_eq_mod7 (t k : Nat) (hk : t + 10 ≤ k) :
    zrow th1000 t k = zrow th1000Mod7 t k :=
  zrow_cone_eq th1000 th1000Mod7 t k (fun j hj1 _ => Or.inr (th1000_eq_mod7 j (by omega)))

theorem zrow_th1000Mod7_8_small :
    ∀ k : Fin 7, zrow th1000Mod7 8 (k.val + 10) = th1000Mod7 (k.val + 10) := by
  decide

theorem zrow_th1000_8_small :
    ∀ k : Fin 18, zrow th1000 8 k.val = th1000 k.val := by
  decide

theorem zrow_th1000_8_eq (k : Nat) : zrow th1000 8 k = th1000 k := by
  by_cases h : k < 18
  · exact zrow_th1000_8_small ⟨k, h⟩
  · have hk : 18 ≤ k := by omega
    rw [zrow_th1000_eq_mod7 8 k (by omega), th1000_eq_mod7 k (by omega)]
    let r := (k - 10) % 7
    let q := (k - 10) / 7
    have hdiv : k = (r + 10) + 7 * q := by
      have := Nat.div_add_mod (k - 10) 7
      omega
    have hr : r < 7 := Nat.mod_lt _ (by omega)
    rw [hdiv, zrow_shift_spatial_mul7 th1000Mod7 th1000Mod7_per7 q 8 (r + 10) (by omega)]
    have hp : th1000Mod7 (r + 10 + 7 * q) = th1000Mod7 (r + 10) := by
      simp [th1000Mod7, Nat.add_mul_mod_self_left]
    rw [hp]
    exact zrow_th1000Mod7_8_small ⟨r, hr⟩

theorem zrow_th1000_mod8 (t k : Nat) : zrow th1000 (t + 8) k = zrow th1000 t k := by
  rw [show t + 8 = 8 + t by omega, zrow_shift]
  have h8 : zrow th1000 8 = th1000 := funext zrow_th1000_8_eq
  rw [h8]

theorem zrow_th1000_col1_small :
    ∀ t : Fin 8, zrow th1000 t.val 1 = alt f1000 t.val := by
  decide

theorem zrow_th1000_col1 (t : Nat) : zrow th1000 t 1 = alt f1000 t := by
  have hlt : t % 8 < 8 := Nat.mod_lt t (by omega)
  have hall : ∀ q r, zrow th1000 (r + 8 * q) 1 = zrow th1000 r 1 := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + 8 * (q + 1) = (r + 8 * q) + 8 by omega, zrow_th1000_mod8, ih]
  have hdiv : t = t % 8 + 8 * (t / 8) := by
    have := Nat.div_add_mod t 8
    omega
  have hlhs : zrow th1000 t 1 = zrow th1000 (t % 8) 1 := by
    have he := congrArg (fun x => zrow th1000 x 1) hdiv
    rw [he, hall]
  rw [hlhs, zrow_th1000_col1_small ⟨t % 8, hlt⟩]
  unfold alt f1000
  have h2 : (t % 8) % 2 = t % 2 := by omega
  have h4 : ((t % 8) / 2) % 4 = (t / 2) % 4 := by omega
  simp [h2, h4]

theorem Theta_f1000_eq : Theta f1000 = th1000 := by
  funext k
  cases k with
  | zero => exact (zrow_lam (alt f1000) 0 0).symm
  | succ k' =>
    have h0 := zrow_zero_of_pos th1000 (by omega : 1 ≤ k' + 1)
    have hr := history_eq_recon th1000 (k' + 1) 0
    have ha : (fun t => zrow th1000 t 1) = alt f1000 := funext zrow_th1000_col1
    rw [ha] at hr
    change Theta f1000 (k' + 1) = th1000 (k' + 1)
    rw [← h0, hr]
    rfl

theorem zrow_th1000_row1_small :
    ∀ K : Fin 12, is010 (zrow th1000 1 (K.val + 1)) (zrow th1000 1 (K.val + 2)) (zrow th1000 1 (K.val + 3)) = false := by
  decide

theorem zrow_th1000Mod7_row1_mod7 :
    ∀ r : Fin 7, is010 (zrow th1000Mod7 1 (r.val + 11)) (zrow th1000Mod7 1 (r.val + 12)) (zrow th1000Mod7 1 (r.val + 13)) = false := by
  decide

/-- `Theta f1000` avoids `010` at `(K+1, K+2, K+3)` in row 1 for EVERY `K : Nat`! -/
theorem f1000_avoids_010_row1_everywhere (K : Nat) :
    is010 (zrow (Theta f1000) 1 (K + 1)) (zrow (Theta f1000) 1 (K + 2)) (zrow (Theta f1000) 1 (K + 3)) = false := by
  rw [Theta_f1000_eq]
  by_cases h : K < 12
  · exact zrow_th1000_row1_small ⟨K, h⟩
  · have hK : 12 ≤ K := by omega
    rw [zrow_th1000_eq_mod7 1 (K + 1) (by omega),
        zrow_th1000_eq_mod7 1 (K + 2) (by omega),
        zrow_th1000_eq_mod7 1 (K + 3) (by omega)]
    let r := (K - 10) % 7
    let q := (K - 10) / 7
    have hdiv : K - 10 = r + 7 * q := by
      have := Nat.div_add_mod (K - 10) 7
      omega
    have hr : r < 7 := Nat.mod_lt _ (by omega)
    rw [show K + 1 = (r + 11) + 7 * q by omega,
        show K + 2 = (r + 12) + 7 * q by omega,
        show K + 3 = (r + 13) + 7 * q by omega,
        zrow_shift_spatial_mul7 th1000Mod7 th1000Mod7_per7 q 1 (r + 11) (by omega),
        zrow_shift_spatial_mul7 th1000Mod7 th1000Mod7_per7 q 1 (r + 12) (by omega),
        zrow_shift_spatial_mul7 th1000Mod7 th1000Mod7_per7 q 1 (r + 13) (by omega)]
    exact zrow_th1000Mod7_row1_mod7 ⟨r, hr⟩

theorem zrow_th1000_odd_small :
    ∀ r : Fin 4, ∀ K : Fin 10,
      is010 (zrow th1000 (2 * r.val + 1) (K.val + 10))
            (zrow th1000 (2 * r.val + 1) (K.val + 11))
            (zrow th1000 (2 * r.val + 1) (K.val + 12)) = false := by
  decide

theorem zrow_th1000Mod7_odd_mod7 :
    ∀ r : Fin 4, ∀ j : Fin 7,
      is010 (zrow th1000Mod7 (2 * r.val + 1) (j.val + 17))
            (zrow th1000Mod7 (2 * r.val + 1) (j.val + 18))
            (zrow th1000Mod7 (2 * r.val + 1) (j.val + 19)) = false := by
  decide

/-- Every shift `n : Nat` of `f1000` avoids `010` in row 1 from `K ≥ 9` onward!
Refutes unconstrained Uniform / 8-shift 3A (`∃ n < 8, ∀ K0, ∃ K ≥ K0, ...`). -/
theorem f1000_all_shifts_avoid_010_from_9 (n K : Nat) (hK : 9 ≤ K) :
    is010 (zrow (Theta (fun s => f1000 (s + n))) 1 (K + 1))
          (zrow (Theta (fun s => f1000 (s + n))) 1 (K + 2))
          (zrow (Theta (fun s => f1000 (s + n))) 1 (K + 3)) = false := by
  simp only [← zrow_odd_Theta_eq, Theta_f1000_eq]
  have hmod : ∀ q m k, zrow th1000 (m + 8 * q) k = zrow th1000 m k := by
    intro q
    induction q with
    | zero => intro m k; simp
    | succ q ih =>
      intro m k
      rw [show m + 8 * (q + 1) = (m + 8 * q) + 8 by omega, zrow_th1000_mod8, ih]
  have hr4 : n % 4 < 4 := Nat.mod_lt n (by omega)
  have h2n : 2 * n + 1 = (2 * (n % 4) + 1) + 8 * (n / 4) := by
    have := Nat.div_add_mod n 4
    omega
  simp only [h2n, hmod]
  by_cases hlt : K < 19
  · have hK9 : K - 9 < 10 := by omega
    rw [show K + 1 = (K - 9) + 10 by omega,
        show K + 2 = (K - 9) + 11 by omega,
        show K + 3 = (K - 9) + 12 by omega]
    exact zrow_th1000_odd_small ⟨n % 4, hr4⟩ ⟨K - 9, hK9⟩
  · have hK19 : 19 ≤ K := by omega
    have hrow : 2 * (n % 4) + 1 ≤ 7 := by omega
    rw [zrow_th1000_eq_mod7 (2 * (n % 4) + 1) (K + 1) (by omega),
        zrow_th1000_eq_mod7 (2 * (n % 4) + 1) (K + 2) (by omega),
        zrow_th1000_eq_mod7 (2 * (n % 4) + 1) (K + 3) (by omega)]
    let j := (K - 16) % 7
    let q := (K - 16) / 7
    have hj7 : j < 7 := Nat.mod_lt _ (by omega)
    have hjdiv : K - 16 = j + 7 * q := by
      have := Nat.div_add_mod (K - 16) 7
      omega
    rw [show K + 1 = (j + 17) + 7 * q by omega,
        show K + 2 = (j + 18) + 7 * q by omega,
        show K + 3 = (j + 19) + 7 * q by omega,
        zrow_shift_spatial_mul7 th1000Mod7 th1000Mod7_per7 q _ (j + 17) (by omega),
        zrow_shift_spatial_mul7 th1000Mod7 th1000Mod7_per7 q _ (j + 18) (by omega),
        zrow_shift_spatial_mul7 th1000Mod7 th1000Mod7_per7 q _ (j + 19) (by omega)]
    exact zrow_th1000Mod7_odd_mod7 ⟨n % 4, hr4⟩ ⟨j, hj7⟩

/-! ## Part 3: Finite-Horizon `Z_odd` Collapse (`W = 13`, 29 Iterations of `F^2`) -/

def allBelowPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | k + 1, lo => allBelowPow2 p k lo && allBelowPow2 p k (lo + 2 ^ k)

theorem allBelowPow2_spec {p : Nat → Bool} :
    ∀ k lo, allBelowPow2 p k lo = true → ∀ x, lo ≤ x → x < lo + 2 ^ k → p x = true
  | 0, lo, h, x, hlo, hhi => by
    have : x = lo := by omega
    subst this; exact h
  | k + 1, lo, h, x, hlo, hhi => by
    unfold allBelowPow2 at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : x < lo + 2 ^ k
    · exact allBelowPow2_spec k lo h.1 x hlo hmid
    · exact allBelowPow2_spec k (lo + 2 ^ k) h.2 x (by omega) (by rw [Nat.pow_succ] at hhi; omega)

/-- Encode `row[k .. k + L - 1]` MSB-first (`row k` is bit `L - 1`, `row (k + L - 1)` is bit `0`). -/
def encMSB (row : Nat → Bool) (k : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => ((row k).toNat <<< L) ||| encMSB row (k + 1) L

theorem testBit_boolToNat (b : Bool) (i : Nat) :
    b.toNat.testBit i = (decide (i = 0) && b) := by
  cases i with
  | zero => cases b <;> decide
  | succ n =>
    have hlt : b.toNat < 2 ^ 1 := by cases b <;> decide
    have h0 : b.toNat.testBit (n + 1) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h0]

theorem testBit_encMSB (row : Nat → Bool) :
    ∀ k L i, (encMSB row k L).testBit i = (decide (i < L) && row (k + L - 1 - i))
  | _, 0, i => by simp [encMSB]
  | k, L + 1, i => by
    have ih := testBit_encMSB row (k + 1) L i
    unfold encMSB
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_boolToNat, ih]
    by_cases hL : i = L
    · subst hL; simp
    · by_cases hi : i < L
      · have hnot : ¬ (L ≤ i) := by omega
        have hlt1 : i < L + 1 := by omega
        have hidx : k + 1 + L - 1 - i = k + (L + 1) - 1 - i := by omega
        rw [hidx]
        simp [decide_eq_false hnot, decide_eq_true hi, decide_eq_true hlt1]
      · have hnot : ¬ (i < L + 1) := by omega
        have hsub0 : ¬ (i - L = 0) := by omega
        simp [decide_eq_false hi, decide_eq_false hnot, decide_eq_false hsub0]

theorem encMSB_lt_pow2 (row : Nat → Bool) (k L : Nat) : encMSB row k L < 2 ^ L := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_encMSB]
  have hnot : ¬ (i < L) := by omega
  simp [decide_eq_false hnot]

theorem encMSB_subword (row : Nat → Bool) (k L off W : Nat) (h : off + W ≤ L) :
    ((encMSB row k L) >>> (L - (off + W))) &&& (2 ^ W - 1) = encMSB row (k + off) W := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_encMSB, testBit_encMSB,
      Nat.testBit_two_pow_sub_one]
  by_cases hi : i < W
  · have h1 : L - (off + W) + i < L := by omega
    have h2 : k + L - 1 - (L - (off + W) + i) = k + off + W - 1 - i := by omega
    simp [decide_eq_true hi, decide_eq_true h1, h2]
  · simp [decide_eq_false hi]

/-- Single local Rule 30 step `F` on MSB-encoded length-`L` window (returns length `L - 2`). -/
def fstep (L u : Nat) : Nat :=
  (u ^^^ ((u >>> 1) ||| (u >>> 2))) &&& ((1 <<< (L - 2)) - 1)

theorem fstep_encMSB_zrow (row : Nat → Bool) (k L : Nat) (hk : 1 ≤ k) (hL : 2 ≤ L) :
    fstep L (encMSB row k L) = encMSB (zrow row 1) (k + 1) (L - 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold fstep
  rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      testBit_encMSB, testBit_encMSB, testBit_encMSB, testBit_encMSB]
  by_cases hi : i < L - 2
  · have h0 : i < L := by omega
    have h1 : 1 + i < L := by omega
    have h2 : 2 + i < L := by omega
    have hr := zrow_succ row 0 (k + L - 2 - i - 1)
    rw [zrow_zero_of_pos row (by omega : 1 ≤ k + L - 2 - i - 1 + 2),
        zrow_zero_of_pos row (by omega : 1 ≤ k + L - 2 - i - 1 + 1),
        zrow_zero_of_pos row (by omega : 1 ≤ k + L - 2 - i - 1)] at hr
    have hr' : xor (row (k + L - 1 - i)) (row (k + L - 1 - (1 + i)) || row (k + L - 1 - (2 + i))) =
        zrow row 1 (k + (L - 2) - i) := by
      have ha : k + (L - 2) - i = k + L - 2 - i - 1 + 1 := by omega
      have hb : k + L - 1 - i = k + L - 2 - i - 1 + 2 := by omega
      have hc : k + L - 1 - (1 + i) = k + L - 2 - i - 1 + 1 := by omega
      have hd : k + L - 1 - (2 + i) = k + L - 2 - i - 1 := by omega
      rw [ha, hb, hc, hd]
      exact hr.symm
    have hidxL : k + 1 + (L - 2) - 1 - i = k + (L - 2) - i := by omega
    rw [hidxL]
    simp only [decide_eq_true hi, decide_eq_true h0, decide_eq_true h1, decide_eq_true h2,
               Bool.true_and, Bool.and_true]
    exact hr'
  · simp [decide_eq_false hi]

theorem fstep2_encMSB_zrow2 (row : Nat → Bool) (k : Nat) (hk : 1 ≤ k) :
    fstep 15 (fstep 17 (encMSB row k 17)) = encMSB (zrow row 2) (k + 2) 13 := by
  rw [fstep_encMSB_zrow row k 17 hk (by omega)]
  have h1 : 1 ≤ k + 1 := by omega
  have he := fstep_encMSB_zrow (zrow row 1) (k + 1) 15 h1 (by omega)
  rw [he]
  congr 1
  funext j
  rw [← zrow_shift]

/-- Exact 29 bitmasks of `W = 13` SFT elimination (`hist = __COUNTS__`). -/
def w13Mask (t : Fin 29) : Nat :=
  match t.val with
__MASK_DEFS__
  | _ => 0

def noBAD5Window13 (w : Nat) : Bool :=
  let b := fun sh => (w >>> sh) &&& 31
  let bad := fun x => x == 3 || x == 13 || x == 21 || x == 29
  !(bad (b 0) || bad (b 1) || bad (b 2) || bad (b 3) || bad (b 4) ||
    bad (b 5) || bad (b 6) || bad (b 7) || bad (b 8))

theorem encMSB_5_eq_inBAD5 (row : Nat → Bool) (k : Nat) :
    (encMSB row k 5 == 3 || encMSB row k 5 == 13 || encMSB row k 5 == 21 || encMSB row k 5 == 29) =
      inBAD5 (row k) (row (k + 1)) (row (k + 2)) (row (k + 3)) (row (k + 4)) := by
  have hb : ∀ j, j < 5 → (encMSB row k 5).testBit (4 - j) = row (k + j) := by
    intro j hj
    rw [testBit_encMSB]
    have h4 : 4 - j < 5 := by omega
    have hidx : k + 5 - 1 - (4 - j) = k + j := by omega
    rw [decide_eq_true h4, Bool.true_and, hidx]
  have hr0 : (encMSB row k 5).testBit 4 = row k := by simpa using hb 0 (by omega)
  have hr1 : (encMSB row k 5).testBit 3 = row (k + 1) := hb 1 (by omega)
  have hr2 : (encMSB row k 5).testBit 2 = row (k + 2) := hb 2 (by omega)
  have hr3 : (encMSB row k 5).testBit 1 = row (k + 3) := hb 3 (by omega)
  have hr4 : (encMSB row k 5).testBit 0 = row (k + 4) := hb 4 (by omega)
  have hlt : encMSB row k 5 < 32 := encMSB_lt_pow2 row k 5
  have hchk : allBelowPow2 (fun w =>
      inBAD5 (w.testBit 4) (w.testBit 3) (w.testBit 2) (w.testBit 1) (w.testBit 0) ==
        (w == 3 || w == 13 || w == 21 || w == 29)) 5 0 = true := by decide
  have heq := beq_iff_eq.mp (allBelowPow2_spec 5 0 hchk (encMSB row k 5) (Nat.zero_le _) hlt)
  rw [← hr0, ← hr1, ← hr2, ← hr3, ← hr4]
  exact heq.symm

def ext17 (b2L b1L c b1R b2R : Nat) : Nat :=
  (b2L <<< 16) ||| (b1L <<< 15) ||| (c <<< 2) ||| (b1R <<< 1) ||| b2R

def extValid (m c e : Nat) : Bool :=
  let b2L := (e >>> 3) &&& 1
  let b1L := (e >>> 2) &&& 1
  let b1R := (e >>> 1) &&& 1
  let b2R := e &&& 1
  let u := ext17 b2L b1L c b1R b2R
  m.testBit ((u >>> 4) &&& 8191) &&
  m.testBit ((u >>> 3) &&& 8191) &&
  m.testBit ((u >>> 1) &&& 8191) &&
  m.testBit (u &&& 8191) &&
  m.testBit (fstep 15 (fstep 17 u))

def hasExt16 (m c : Nat) : Bool :=
  extValid m c 0  || extValid m c 1  || extValid m c 2  || extValid m c 3  ||
  extValid m c 4  || extValid m c 5  || extValid m c 6  || extValid m c 7  ||
  extValid m c 8  || extValid m c 9  || extValid m c 10 || extValid m c 11 ||
  extValid m c 12 || extValid m c 13 || extValid m c 14 || extValid m c 15

theorem mask0_eq_noBAD5 :
    allBelowPow2 (fun w => (w13Mask 0).testBit w == noBAD5Window13 w) 13 0 = true := by
  decide +kernel

theorem step_sound_all :
    (List.finRange 28).all (fun t =>
      allBelowPow2 (fun c =>
        !((w13Mask ⟨t.val, by omega⟩).testBit c) ||
        (w13Mask ⟨t.val + 1, by omega⟩).testBit c ||
        !(hasExt16 (w13Mask ⟨t.val, by omega⟩) c)) 13 0) = true := by
  decide +kernel

/-- The `14` primitive cycles defining `Z_odd` (sum of periods = `76`). -/
def zoddCycles : List (List Bool) :=
  [ [false]
  , [true]
  , [false, false, true]
  , [false, false, false, true]
  , [false, false, true, true]
  , [false, false, false, false, true]
  , [false, false, true, false, true]
  , [false, false, true, true, true]
  , [false, false, false, true, false, true]
  , [false, false, false, false, false, false, true]
  , [false, false, false, true, false, false, true]
  , [false, false, true, false, false, true, true]
  , [false, false, true, true, true, true, true]
  , [false, false, false, true, false, false, false, true, false, true, false, false, true, true]
  ]

/-- Explicit MSB-first window word starting at phase `ph` of a cycle. -/
def cycWordAtMSB (cyc : List Bool) (ph W : Nat) : Nat :=
  (List.range W).foldl (fun acc pos => (acc <<< 1) ||| (cyc.getD ((ph + pos) % cyc.length) false).toNat) 0

def cyclesMask (W : Nat) : Nat :=
  zoddCycles.foldl (fun m cyc =>
    (List.range cyc.length).foldl (fun m2 ph => m2 ||| (1 <<< cycWordAtMSB cyc ph W)) m) 0

def zodd13MaskFromCycles : Nat := cyclesMask 13
def zodd11MaskFromCycles : Nat := cyclesMask 11

theorem mask28_eq_zodd13 :
    allBelowPow2 (fun w => !((w13Mask 28).testBit w) || zodd13MaskFromCycles.testBit w) 13 0 = true := by
  decide +kernel

theorem zodd13_sub11_sound :
    allBelowPow2 (fun w => !(zodd13MaskFromCycles.testBit w) ||
      (zodd11MaskFromCycles.testBit ((w >>> 2) &&& 2047) &&
       zodd11MaskFromCycles.testBit ((w >>> 1) &&& 2047) &&
       zodd11MaskFromCycles.testBit (w &&& 2047))) 13 0 = true := by
  decide +kernel

theorem zodd13_popcount_check :
    ((List.range 8192).filter (fun w => zodd13MaskFromCycles.testBit w)).length = 76 ∧
    ((List.range 2048).filter (fun w => zodd11MaskFromCycles.testBit w)).length = 76 := by
  decide +kernel

theorem row_noBAD5_implies_mask0 (row : Nat → Bool) (k : Nat)
    (hbad : ∀ j, j < 9 → inBAD5 (row (k + j)) (row (k + j + 1)) (row (k + j + 2)) (row (k + j + 3)) (row (k + j + 4)) = false) :
    (w13Mask 0).testBit (encMSB row k 13) = true := by
  have hlt := encMSB_lt_pow2 row k 13
  have hm := allBelowPow2_spec 13 0 mask0_eq_noBAD5 (encMSB row k 13) (Nat.zero_le _) hlt
  rw [beq_iff_eq] at hm
  rw [hm]
  unfold noBAD5Window13
  have hsub : ∀ sh, sh < 9 → ((encMSB row k 13 >>> sh) &&& 31) = encMSB row (k + (8 - sh)) 5 := by
    intro sh hsh
    have := encMSB_subword row k 13 (8 - sh) 5 (by omega)
    rw [show 13 - (8 - sh + 5) = sh by omega] at this
    exact this
  have hcheck : ∀ j, j < 9 →
      (encMSB row (k + j) 5 == 3 || encMSB row (k + j) 5 == 13 ||
       encMSB row (k + j) 5 == 21 || encMSB row (k + j) 5 == 29) = false := by
    intro j hj
    rw [encMSB_5_eq_inBAD5]
    exact hbad j hj
  simp only [hsub 0 (by omega), hsub 1 (by omega), hsub 2 (by omega),
             hsub 3 (by omega), hsub 4 (by omega), hsub 5 (by omega),
             hsub 6 (by omega), hsub 7 (by omega), hsub 8 (by omega)]
  rw [hcheck 8 (by omega), hcheck 7 (by omega), hcheck 6 (by omega),
      hcheck 5 (by omega), hcheck 4 (by omega), hcheck 3 (by omega),
      hcheck 2 (by omega), hcheck 1 (by omega), hcheck 0 (by omega)]
  rfl

theorem ext17_eq_encMSB (row : Nat → Bool) (k : Nat) :
    ext17 (row k).toNat (row (k + 1)).toNat (encMSB row (k + 2) 13)
          (row (k + 15)).toNat (row (k + 16)).toNat = encMSB row k 17 := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold ext17
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_encMSB, testBit_boolToNat]
  by_cases hi17 : i < 17
  · by_cases hi16 : i = 16
    · subst hi16; simp
    · by_cases hi15 : i = 15
      · subst hi15; simp
      · by_cases hi2 : 2 ≤ i
        · have hi' : i - 2 < 13 := by omega
          have hn16 : ¬ (16 ≤ i) := by omega
          have hn15 : ¬ (15 ≤ i) := by omega
          have h1i : 1 ≤ i := by omega
          have hn1 : ¬ (i - 1 = 0) := by omega
          have hne0 : ¬ (i = 0) := by omega
          have hidx1 : k + 14 - (i - 2) = k + 16 - i := by omega
          simp [decide_eq_true hi17, decide_eq_false hn16, decide_eq_false hn15,
                decide_eq_true hi2, decide_eq_true hi', decide_eq_true h1i,
                decide_eq_false hn1, decide_eq_false hne0, hidx1]
        · by_cases hi1 : i = 1
          · subst hi1; simp
          · have hi0 : i = 0 := by omega
            subst hi0; simp
  · have h16 : 16 ≤ i := by omega
    have h15 : 15 ≤ i := by omega
    have h2 : 2 ≤ i := by omega
    have h1 : 1 ≤ i := by omega
    have ha : i - 16 ≠ 0 := by omega
    have hb : i - 15 ≠ 0 := by omega
    have hc : ¬ (i - 2 < 13) := by omega
    have hd : i - 1 ≠ 0 := by omega
    have he : i ≠ 0 := by omega
    simp [decide_eq_false hi17, decide_eq_true h16, decide_eq_true h15,
          decide_eq_true h2, decide_eq_true h1,
          decide_eq_false ha, decide_eq_false hb, decide_eq_false hc,
          decide_eq_false hd, decide_eq_false he]

theorem hasExt16_of_extValid (m c e : Nat) (he : e < 16) (h : extValid m c e = true) :
    hasExt16 m c = true := by
  revert he h
  match e with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    intro _ h; simp [hasExt16, h]
  | _ + 16 => intro he; omega

theorem mask_step_row (row : Nat → Bool) (t : Fin 28) (k : Nat) (hk : 3 ≤ k)
    (hsub : ∀ d, d < 5 → (w13Mask ⟨t.val, by omega⟩).testBit (encMSB row (k - 2 + d) 13) = true)
    (hnext : (w13Mask ⟨t.val, by omega⟩).testBit (encMSB (zrow row 2) k 13) = true) :
    (w13Mask ⟨t.val + 1, by omega⟩).testBit (encMSB row k 13) = true := by
  have hall := List.all_eq_true.mp step_sound_all t (List.mem_finRange t)
  have hc := allBelowPow2_spec 13 0 hall (encMSB row k 13) (Nat.zero_le _) (encMSB_lt_pow2 row k 13)
  have hcur := hsub 2 (by omega)
  rw [show k - 2 + 2 = k by omega] at hcur
  have hext : hasExt16 (w13Mask ⟨t.val, by omega⟩) (encMSB row k 13) = true := by
    let e := (row (k - 2)).toNat * 8 + (row (k - 1)).toNat * 4 + (row (k + 13)).toNat * 2 + (row (k + 14)).toNat
    have he_lt : e < 16 := by
      dsimp [e]; cases row (k - 2) <;> cases row (k - 1) <;> cases row (k + 13) <;> cases row (k + 14) <;> decide
    have hu : ext17 ((e >>> 3) &&& 1) ((e >>> 2) &&& 1) (encMSB row k 13) ((e >>> 1) &&& 1) (e &&& 1) =
        encMSB row (k - 2) 17 := by
      have h0 : (e &&& 1) = (row (k + 14)).toNat := by
        dsimp [e]; cases row (k - 2) <;> cases row (k - 1) <;> cases row (k + 13) <;> cases row (k + 14) <;> rfl
      have h1 : ((e >>> 1) &&& 1) = (row (k + 13)).toNat := by
        dsimp [e]; cases row (k - 2) <;> cases row (k - 1) <;> cases row (k + 13) <;> cases row (k + 14) <;> rfl
      have h2 : ((e >>> 2) &&& 1) = (row (k - 1)).toNat := by
        dsimp [e]; cases row (k - 2) <;> cases row (k - 1) <;> cases row (k + 13) <;> cases row (k + 14) <;> rfl
      have h3 : ((e >>> 3) &&& 1) = (row (k - 2)).toNat := by
        dsimp [e]; cases row (k - 2) <;> cases row (k - 1) <;> cases row (k + 13) <;> cases row (k + 14) <;> rfl
      rw [h0, h1, h2, h3]
      have heq := ext17_eq_encMSB row (k - 2)
      rw [show k - 2 + 1 = k - 1 by omega, show k - 2 + 2 = k by omega,
          show k - 2 + 15 = k + 13 by omega, show k - 2 + 16 = k + 14 by omega] at heq
      exact heq
    have hs4 : (encMSB row (k - 2) 17 >>> 4) &&& 8191 = encMSB row (k - 2) 13 := by
      simpa using encMSB_subword row (k - 2) 17 0 13 (by omega)
    have hs3 : (encMSB row (k - 2) 17 >>> 3) &&& 8191 = encMSB row (k - 1) 13 := by
      have := encMSB_subword row (k - 2) 17 1 13 (by omega)
      rw [show k - 2 + 1 = k - 1 by omega] at this
      simpa using this
    have hs1 : (encMSB row (k - 2) 17 >>> 1) &&& 8191 = encMSB row (k + 1) 13 := by
      have := encMSB_subword row (k - 2) 17 3 13 (by omega)
      rw [show k - 2 + 3 = k + 1 by omega] at this
      simpa using this
    have hs0 : encMSB row (k - 2) 17 &&& 8191 = encMSB row (k + 2) 13 := by
      have := encMSB_subword row (k - 2) 17 4 13 (by omega)
      rw [show k - 2 + 4 = k + 2 by omega] at this
      simpa using this
    have hf2 : fstep 15 (fstep 17 (encMSB row (k - 2) 17)) = encMSB (zrow row 2) k 13 := by
      have := fstep2_encMSB_zrow2 row (k - 2) (by omega)
      rw [show k - 2 + 2 = k by omega] at this
      exact this
    have hev : extValid (w13Mask ⟨t.val, by omega⟩) (encMSB row k 13) e = true := by
      unfold extValid
      dsimp only
      rw [hu, hs4, hs3, hs1, hs0, hf2]
      have a0 := hsub 0 (by omega)
      have a1 := hsub 1 (by omega)
      have a3 := hsub 3 (by omega)
      have a4 := hsub 4 (by omega)
      rw [show k - 2 + 0 = k - 2 by omega] at a0
      rw [show k - 2 + 1 = k - 1 by omega] at a1
      rw [show k - 2 + 3 = k + 1 by omega] at a3
      rw [show k - 2 + 4 = k + 2 by omega] at a4
      simp [a0, a1, a3, a4, hnext]
    exact hasExt16_of_extValid _ _ e he_lt hev
  simp [hcur, hext] at hc
  exact hc

/-- **Finite-Horizon `Z_odd` Collapse Theorem (Generic `zrow`)**:
If `L` avoids `010` in odd rows `2n + 1` (`0 ≤ n ≤ 28`) across the causal cone
`K + 2*n ≤ k ≤ K + 120 - 2*n` (`K ≥ 1`), then the central length-`13` window `L[K+56 .. K+68]`
must belong to the `76` words of `Z_odd` (`zodd13MaskFromCycles`)! -/
theorem finite_horizon_collapse_Z_odd (L : Nat → Bool) (K : Nat) (hK : 1 ≤ K)
    (hodd : ∀ n k, n ≤ 28 → K + 2 * n ≤ k → k ≤ K + 120 - 2 * n →
      is010 (zrow L (2 * n + 1) (k + 1)) (zrow L (2 * n + 1) (k + 2)) (zrow L (2 * n + 1) (k + 3)) = false) :
    zodd13MaskFromCycles.testBit (encMSB L (K + 56) 13) = true := by
  have hbase : ∀ n k, n ≤ 28 → K + 2 * n ≤ k → k ≤ K + 112 - 2 * n →
      (w13Mask 0).testBit (encMSB (zrow L (2 * n)) k 13) = true := by
    intro n k hn hk1 hk2
    apply row_noBAD5_implies_mask0
    intro j hj
    have h010 := hodd n (k + j) hn (by omega) (by omega)
    rw [zrow_succ_010_iff_BAD5] at h010
    exact h010
  have hind : ∀ t : Nat, (ht : t ≤ 28) → ∀ n k, n ≤ 28 - t → K + 2 * n + 2 * t ≤ k → k ≤ K + 112 - 2 * n - 2 * t →
      (w13Mask ⟨t, Nat.lt_succ_of_le ht⟩).testBit (encMSB (zrow L (2 * n)) k 13) = true := by
    intro t
    induction t with
    | zero =>
      intro _ n k hn hk1 hk2
      exact hbase n k (by omega) (by omega) (by omega)
    | succ t ih =>
      intro ht n k hn hk1 hk2
      have hstep := mask_step_row (zrow L (2 * n)) ⟨t, by omega⟩ k (by omega)
        (fun d hd => ih (by omega) n (k - 2 + d) (by omega) (by omega) (by omega))
        (by
          have h2 := ih (by omega) (n + 1) k (by omega) (by omega) (by omega)
          have hrow : zrow (zrow L (2 * n)) 2 = zrow L (2 * (n + 1)) := by
            funext m
            rw [← zrow_shift, show 2 * n + 2 = 2 * (n + 1) by omega]
          rw [hrow]
          exact h2)
      exact hstep
  have h28 := hind 28 (Nat.le_refl _) 0 (K + 56) (by omega) (by omega) (by omega)
  have hL : encMSB (zrow L 0) (K + 56) 13 = encMSB L (K + 56) 13 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_encMSB, testBit_encMSB]
    by_cases hi : i < 13
    · have hzp := zrow_zero_of_pos L (by omega : 1 ≤ K + 56 + 13 - 1 - i)
      simp only [decide_eq_true hi, Bool.true_and]
      exact hzp
    · simp [decide_eq_false hi]
  rw [hL] at h28
  have h28' : (w13Mask 28).testBit (encMSB L (K + 56) 13) = true := h28
  have hm := allBelowPow2_spec 13 0 mask28_eq_zodd13 (encMSB L (K + 56) 13)
    (Nat.zero_le _) (encMSB_lt_pow2 L (K + 56) 13)
  simp [h28'] at hm
  exact hm

/-- **Two-Step-Shift `Theta f` Corollary**:
If `29` consecutive shifts `f ∘ (+ n)` (`n = 0..28`) all avoid `010` in row 1 on the cone
`[K + 2*n .. K + 120 - 2*n]` (`K ≥ 1`), then `(Theta f)[K+56 .. K+68]` lies in `Z_odd` (`76` words). -/
theorem theta_shifts_collapse_Z_odd (f : Nat → Bool) (K : Nat) (hK : 1 ≤ K)
    (hshifts : ∀ n k, n ≤ 28 → K + 2 * n ≤ k → k ≤ K + 120 - 2 * n →
      is010 (zrow (Theta (fun s => f (s + n))) 1 (k + 1))
            (zrow (Theta (fun s => f (s + n))) 1 (k + 2))
            (zrow (Theta (fun s => f (s + n))) 1 (k + 3)) = false) :
    zodd13MaskFromCycles.testBit (encMSB (Theta f) (K + 56) 13) = true := by
  apply finite_horizon_collapse_Z_odd (Theta f) K hK
  intro n k hn hk1 hk2
  simp only [zrow_odd_Theta_eq]
  exact hshifts n k hn hk1 hk2

/-- Length-11 subword corollary: any `13`-word in `zodd13MaskFromCycles` has its three `11`-subwords
in `zodd11MaskFromCycles` (`76` words of `Z_odd`). -/
theorem theta_shifts_collapse_Z_odd_11 (f : Nat → Bool) (K : Nat) (hK : 1 ≤ K)
    (hshifts : ∀ n k, n ≤ 28 → K + 2 * n ≤ k → k ≤ K + 120 - 2 * n →
      is010 (zrow (Theta (fun s => f (s + n))) 1 (k + 1))
            (zrow (Theta (fun s => f (s + n))) 1 (k + 2))
            (zrow (Theta (fun s => f (s + n))) 1 (k + 3)) = false) :
    zodd11MaskFromCycles.testBit (encMSB (Theta f) (K + 56) 11) = true ∧
    zodd11MaskFromCycles.testBit (encMSB (Theta f) (K + 57) 11) = true ∧
    zodd11MaskFromCycles.testBit (encMSB (Theta f) (K + 58) 11) = true := by
  have h13 := theta_shifts_collapse_Z_odd f K hK hshifts
  have hs := allBelowPow2_spec 13 0 zodd13_sub11_sound (encMSB (Theta f) (K + 56) 13)
    (Nat.zero_le _) (encMSB_lt_pow2 (Theta f) (K + 56) 13)
  simp only [h13, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hs
  have s0 := encMSB_subword (Theta f) (K + 56) 13 0 11 (by omega)
  have s1 := encMSB_subword (Theta f) (K + 56) 13 1 11 (by omega)
  have s2 := encMSB_subword (Theta f) (K + 56) 13 2 11 (by omega)
  simp only [show 13 - (0 + 11) = 2 by omega, show 2 ^ 11 - 1 = 2047 by decide, Nat.add_zero] at s0
  simp only [show 13 - (1 + 11) = 1 by omega, show 2 ^ 11 - 1 = 2047 by decide,
             show K + 56 + 1 = K + 57 by omega] at s1
  simp only [show 13 - (2 + 11) = 0 by omega, show 2 ^ 11 - 1 = 2047 by decide,
             Nat.shiftRight_zero, show K + 56 + 2 = K + 58 by omega] at s2
  rw [s0, s1, s2] at hs
  exact ⟨hs.1.1, hs.1.2, hs.2⟩

#print axioms local_010_iff_inBAD5
#print axioms zrow_succ_010_iff_BAD5
#print axioms zrow_row1_010_iff_BAD5_pos
#print axioms recon_alt_row1_010_iff_BAD5
#print axioms Theta_f1000_eq
#print axioms f1000_avoids_010_row1_everywhere
#print axioms f1000_all_shifts_avoid_010_from_9
#print axioms zodd13_popcount_check
#print axioms finite_horizon_collapse_Z_odd
#print axioms theta_shifts_collapse_Z_odd
#print axioms theta_shifts_collapse_Z_odd_11

end SoficTransfer
end Ruliology.CellularAutomata
'''

lean_code = lean_template.replace("__COUNTS__", str(counts)).replace("__MASK_DEFS__", "\n".join(mask_defs))
(OUT / "SoficTransfer.lean").write_text(lean_code, encoding="utf-8")
print(f"Wrote SoficTransfer.lean ({len(lean_code.splitlines())} lines)")
