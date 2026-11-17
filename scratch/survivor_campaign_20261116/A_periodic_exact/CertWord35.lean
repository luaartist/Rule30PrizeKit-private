import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Exact 3A certificate for the periodic gap-law driver of word `[3, 5]`

Word `[3, 5]` has `v`-period `L = 8`, time period `P = 16`, transient `mu = 39`, and cycle `lam = 325`.
For `v35 s := (s % 8 == 0) || (s % 8 == 3)` and `d35 := alt (fun s => !v35 s)`, we prove:
* `d35_periodic`: `d35 (t + 16) = d35 t`
* `recon_d35_periodic`: `recon d35 k (t + 16) = recon d35 k t` (via `recon_shift`)
* `pair16_364_eq_39`: `pair16 364 = pair16 39` (by `decide +kernel`)
* `word35_satisfies_3A`: `∀ N, ∃ K ≥ N, recon d35 (K+1) 1 = false ∧ recon d35 (K+2) 1 = true ∧ recon d35 (K+3) 1 = false`
-/

namespace CertWord35

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways

def v35 (s : Nat) : Bool := (s % 8 == 0) || (s % 8 == 3)

def d35 : Nat → Bool := alt (fun s => !v35 s)

theorem d35_periodic (t : Nat) : d35 (t + 16) = d35 t := by
  unfold d35 alt v35
  have hm : (t + 16) % 2 = t % 2 := by omega
  rw [hm]
  split
  · rfl
  · dsimp only
    have hd : ((t + 16) / 2) % 8 = (t / 2) % 8 := by omega
    rw [hd]

theorem d35_mod16 (t : Nat) : d35 t = d35 (t % 16) := by
  unfold d35 alt v35
  have hm : (t % 16) % 2 = t % 2 := by omega
  rw [hm]
  split
  · rfl
  · dsimp only
    have hd : ((t % 16) / 2) % 8 = (t / 2) % 8 := by omega
    rw [hd]

theorem recon_d35_periodic (k t : Nat) : recon d35 k (t + 16) = recon d35 k t := by
  rw [recon_shift]
  have hd : (fun s => d35 (s + 16)) = d35 := funext d35_periodic
  rw [hd]

structure Row16 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b14 : Bool
  b15 : Bool
  deriving DecidableEq

def Row16.get (r : Row16) (i : Nat) : Bool :=
  match i with
  | 0 => r.b0  | 1 => r.b1  | 2 => r.b2  | 3 => r.b3
  | 4 => r.b4  | 5 => r.b5  | 6 => r.b6  | 7 => r.b7
  | 8 => r.b8  | 9 => r.b9  | 10 => r.b10 | 11 => r.b11
  | 12 => r.b12 | 13 => r.b13 | 14 => r.b14 | _ => r.b15

def row16Zero : Row16 :=
  ⟨false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false⟩

def row16D35 : Row16 :=
  ⟨d35 0, d35 1, d35 2, d35 3, d35 4, d35 5, d35 6, d35 7,
   d35 8, d35 9, d35 10, d35 11, d35 12, d35 13, d35 14, d35 15⟩

def row16Step (a b : Row16) : Row16 :=
  ⟨ xor b.b1  (b.b0  || a.b0)
  , xor b.b2  (b.b1  || a.b1)
  , xor b.b3  (b.b2  || a.b2)
  , xor b.b4  (b.b3  || a.b3)
  , xor b.b5  (b.b4  || a.b4)
  , xor b.b6  (b.b5  || a.b5)
  , xor b.b7  (b.b6  || a.b6)
  , xor b.b8  (b.b7  || a.b7)
  , xor b.b9  (b.b8  || a.b8)
  , xor b.b10 (b.b9  || a.b9)
  , xor b.b11 (b.b10 || a.b10)
  , xor b.b12 (b.b11 || a.b11)
  , xor b.b13 (b.b12 || a.b12)
  , xor b.b14 (b.b13 || a.b13)
  , xor b.b15 (b.b14 || a.b14)
  , xor b.b0  (b.b15 || a.b15) ⟩

def stepPair16 (p : Row16 × Row16) : Row16 × Row16 :=
  (p.2, row16Step p.1 p.2)

def pair16 : Nat → Row16 × Row16
  | 0 => (row16Zero, row16D35)
  | k + 1 => stepPair16 (pair16 k)

theorem pair16_succ (k : Nat) : pair16 (k + 1) = stepPair16 (pair16 k) := rfl

theorem row16Step_get (a b : Row16) (i : Nat) (hi : i < 16) :
    (row16Step a b).get i = xor (b.get ((i + 1) % 16)) (b.get i || a.get i) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem recon_eq_pair16_both :
    ∀ k : Nat, (∀ t, recon d35 k t = (pair16 k).1.get (t % 16)) ∧
      (∀ t, recon d35 (k + 1) t = (pair16 k).2.get (t % 16))
  | 0 => by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [recon]
      have ht : t % 16 < 16 := Nat.mod_lt t (by omega)
      rcases (show t % 16 = 0 ∨ t % 16 = 1 ∨ t % 16 = 2 ∨ t % 16 = 3 ∨
          t % 16 = 4 ∨ t % 16 = 5 ∨ t % 16 = 6 ∨ t % 16 = 7 ∨
          t % 16 = 8 ∨ t % 16 = 9 ∨ t % 16 = 10 ∨ t % 16 = 11 ∨
          t % 16 = 12 ∨ t % 16 = 13 ∨ t % 16 = 14 ∨ t % 16 = 15 by omega) with
        h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp [h, pair16, row16Zero, Row16.get]
    · rw [recon, d35_mod16 t]
      have ht : t % 16 < 16 := Nat.mod_lt t (by omega)
      rcases (show t % 16 = 0 ∨ t % 16 = 1 ∨ t % 16 = 2 ∨ t % 16 = 3 ∨
          t % 16 = 4 ∨ t % 16 = 5 ∨ t % 16 = 6 ∨ t % 16 = 7 ∨
          t % 16 = 8 ∨ t % 16 = 9 ∨ t % 16 = 10 ∨ t % 16 = 11 ∨
          t % 16 = 12 ∨ t % 16 = 13 ∨ t % 16 = 14 ∨ t % 16 = 15 by omega) with
        h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp [h, pair16, row16D35, Row16.get, d35, alt, v35]
  | k + 1 => by
    have ih := recon_eq_pair16_both k
    refine ⟨ih.2, fun t => ?_⟩
    rw [recon_two, ih.2 (t + 1), ih.2 t, ih.1 t]
    show _ = (row16Step (pair16 k).1 (pair16 k).2).get (t % 16)
    rw [row16Step_get _ _ (t % 16) (Nat.mod_lt t (by omega)),
      show (t % 16 + 1) % 16 = (t + 1) % 16 by omega]

theorem recon_eq_pair16 (k t : Nat) : recon d35 k t = (pair16 k).1.get (t % 16) :=
  (recon_eq_pair16_both k).1 t

theorem pair16_364_eq_39 : pair16 364 = pair16 39 := by decide +kernel

theorem pair16_add_325 (k : Nat) (hk : 39 ≤ k) : pair16 (k + 325) = pair16 k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 39 := ⟨k - 39, by omega⟩
  induction m with
  | zero => exact pair16_364_eq_39
  | succ m ih =>
    rw [show m + 39 + 1 + 325 = (m + 39 + 325) + 1 by omega, pair16_succ, ih (by omega), ← pair16_succ]

theorem pair16_add_mul_325 (k m : Nat) (hk : 39 ≤ k) : pair16 (k + m * 325) = pair16 k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) * 325 = (k + m * 325) + 325 by rw [Nat.succ_mul]; omega,
      pair16_add_325 (k + m * 325) (by omega), ih]

theorem pair16_witness_40_41_42 :
    (pair16 40).1.get 1 = false ∧ (pair16 41).1.get 1 = true ∧ (pair16 42).1.get 1 = false := by
  decide +kernel

theorem word35_satisfies_3A :
    ∀ N : Nat, ∃ K : Nat, N ≤ K ∧
      recon d35 (K + 1) 1 = false ∧
      recon d35 (K + 2) 1 = true ∧
      recon d35 (K + 3) 1 = false := by
  intro N
  refine ⟨39 + 325 * N, by omega, ?_, ?_, ?_⟩
  · rw [recon_eq_pair16, show 39 + 325 * N + 1 = 40 + N * 325 by omega,
      pair16_add_mul_325 40 N (by omega)]
    exact pair16_witness_40_41_42.1
  · rw [recon_eq_pair16, show 39 + 325 * N + 2 = 41 + N * 325 by omega,
      pair16_add_mul_325 41 N (by omega)]
    exact pair16_witness_40_41_42.2.1
  · rw [recon_eq_pair16, show 39 + 325 * N + 3 = 42 + N * 325 by omega,
      pair16_add_mul_325 42 N (by omega)]
    exact pair16_witness_40_41_42.2.2

#print axioms d35_periodic
#print axioms recon_d35_periodic
#print axioms pair16_364_eq_39
#print axioms word35_satisfies_3A

end CertWord35
