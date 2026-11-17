import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Exact 3A certificate for the periodic gap-law driver of word `[5]`

Word `[5]` has `v`-period `L = 5`, time period `P = 10`, transient `mu = 1`, and cycle `lam = 155`.
For `v5 s := (s % 5 == 0)` and `d5 := alt (fun s => !v5 s)`, we prove:
* `d5_periodic`: `d5 (t + 10) = d5 t`
* `recon_d5_periodic`: `recon d5 k (t + 10) = recon d5 k t` (via `recon_shift`)
* `pair10_156_eq_1`: `pair10 156 = pair10 1` (by `decide +kernel`)
* `word5_satisfies_3A`: `∀ N, ∃ K ≥ N, recon d5 (K+1) 1 = false ∧ recon d5 (K+2) 1 = true ∧ recon d5 (K+3) 1 = false`
-/

namespace CertWord5

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways

def v5 (s : Nat) : Bool := s % 5 == 0

def d5 : Nat → Bool := alt (fun s => !v5 s)

theorem d5_periodic (t : Nat) : d5 (t + 10) = d5 t := by
  unfold d5 alt v5
  have hm : (t + 10) % 2 = t % 2 := by omega
  rw [hm]
  split
  · rfl
  · dsimp only
    have hd : ((t + 10) / 2) % 5 = (t / 2) % 5 := by omega
    rw [hd]

theorem d5_mod10 (t : Nat) : d5 t = d5 (t % 10) := by
  unfold d5 alt v5
  have hm : (t % 10) % 2 = t % 2 := by omega
  rw [hm]
  split
  · rfl
  · dsimp only
    have hd : ((t % 10) / 2) % 5 = (t / 2) % 5 := by omega
    rw [hd]

theorem recon_d5_periodic (k t : Nat) : recon d5 k (t + 10) = recon d5 k t := by
  rw [recon_shift]
  have hd : (fun s => d5 (s + 10)) = d5 := funext d5_periodic
  rw [hd]

structure Row10 where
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
  deriving DecidableEq

def Row10.get (r : Row10) (i : Nat) : Bool :=
  match i with
  | 0 => r.b0
  | 1 => r.b1
  | 2 => r.b2
  | 3 => r.b3
  | 4 => r.b4
  | 5 => r.b5
  | 6 => r.b6
  | 7 => r.b7
  | 8 => r.b8
  | _ => r.b9

def row10Zero : Row10 :=
  ⟨false, false, false, false, false, false, false, false, false, false⟩

def row10D5 : Row10 :=
  ⟨d5 0, d5 1, d5 2, d5 3, d5 4, d5 5, d5 6, d5 7, d5 8, d5 9⟩

def row10Step (a b : Row10) : Row10 :=
  ⟨ xor b.b1 (b.b0 || a.b0)
  , xor b.b2 (b.b1 || a.b1)
  , xor b.b3 (b.b2 || a.b2)
  , xor b.b4 (b.b3 || a.b3)
  , xor b.b5 (b.b4 || a.b4)
  , xor b.b6 (b.b5 || a.b5)
  , xor b.b7 (b.b6 || a.b6)
  , xor b.b8 (b.b7 || a.b7)
  , xor b.b9 (b.b8 || a.b8)
  , xor b.b0 (b.b9 || a.b9) ⟩

def stepPair10 (p : Row10 × Row10) : Row10 × Row10 :=
  (p.2, row10Step p.1 p.2)

def pair10 : Nat → Row10 × Row10
  | 0 => (row10Zero, row10D5)
  | k + 1 => stepPair10 (pair10 k)

theorem pair10_succ (k : Nat) : pair10 (k + 1) = stepPair10 (pair10 k) := rfl

theorem row10Step_get (a b : Row10) (i : Nat) (hi : i < 10) :
    (row10Step a b).get i = xor (b.get ((i + 1) % 10)) (b.get i || a.get i) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem recon_eq_pair10_both :
    ∀ k : Nat, (∀ t, recon d5 k t = (pair10 k).1.get (t % 10)) ∧
      (∀ t, recon d5 (k + 1) t = (pair10 k).2.get (t % 10))
  | 0 => by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [recon]
      have ht : t % 10 < 10 := Nat.mod_lt t (by omega)
      rcases (show t % 10 = 0 ∨ t % 10 = 1 ∨ t % 10 = 2 ∨ t % 10 = 3 ∨ t % 10 = 4 ∨
          t % 10 = 5 ∨ t % 10 = 6 ∨ t % 10 = 7 ∨ t % 10 = 8 ∨ t % 10 = 9 by omega) with
        h | h | h | h | h | h | h | h | h | h <;> simp [h, pair10, row10Zero, Row10.get]
    · rw [recon, d5_mod10 t]
      have ht : t % 10 < 10 := Nat.mod_lt t (by omega)
      rcases (show t % 10 = 0 ∨ t % 10 = 1 ∨ t % 10 = 2 ∨ t % 10 = 3 ∨ t % 10 = 4 ∨
          t % 10 = 5 ∨ t % 10 = 6 ∨ t % 10 = 7 ∨ t % 10 = 8 ∨ t % 10 = 9 by omega) with
        h | h | h | h | h | h | h | h | h | h <;> simp [h, pair10, row10D5, Row10.get, d5, alt, v5]
  | k + 1 => by
    have ih := recon_eq_pair10_both k
    refine ⟨ih.2, fun t => ?_⟩
    rw [recon_two, ih.2 (t + 1), ih.2 t, ih.1 t]
    show _ = (row10Step (pair10 k).1 (pair10 k).2).get (t % 10)
    rw [row10Step_get _ _ (t % 10) (Nat.mod_lt t (by omega)),
      show (t % 10 + 1) % 10 = (t + 1) % 10 by omega]

theorem recon_eq_pair10 (k t : Nat) : recon d5 k t = (pair10 k).1.get (t % 10) :=
  (recon_eq_pair10_both k).1 t

theorem pair10_156_eq_1 : pair10 156 = pair10 1 := by decide +kernel

theorem pair10_add_155 (k : Nat) (hk : 1 ≤ k) : pair10 (k + 155) = pair10 k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => exact pair10_156_eq_1
  | succ m ih =>
    rw [show m + 1 + 1 + 155 = (m + 1 + 155) + 1 by omega, pair10_succ, ih (by omega), ← pair10_succ]

theorem pair10_add_mul_155 (k m : Nat) (hk : 1 ≤ k) : pair10 (k + m * 155) = pair10 k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) * 155 = (k + m * 155) + 155 by rw [Nat.succ_mul]; omega,
      pair10_add_155 (k + m * 155) (by omega), ih]

theorem pair10_witness_456 :
    (pair10 4).1.get 1 = false ∧ (pair10 5).1.get 1 = true ∧ (pair10 6).1.get 1 = false := by
  decide

theorem word5_satisfies_3A :
    ∀ N : Nat, ∃ K : Nat, N ≤ K ∧
      recon d5 (K + 1) 1 = false ∧
      recon d5 (K + 2) 1 = true ∧
      recon d5 (K + 3) 1 = false := by
  intro N
  refine ⟨3 + 155 * N, by omega, ?_, ?_, ?_⟩
  · rw [recon_eq_pair10, show 3 + 155 * N + 1 = 4 + N * 155 by omega,
      pair10_add_mul_155 4 N (by omega)]
    exact pair10_witness_456.1
  · rw [recon_eq_pair10, show 3 + 155 * N + 2 = 5 + N * 155 by omega,
      pair10_add_mul_155 5 N (by omega)]
    exact pair10_witness_456.2.1
  · rw [recon_eq_pair10, show 3 + 155 * N + 3 = 6 + N * 155 by omega,
      pair10_add_mul_155 6 N (by omega)]
    exact pair10_witness_456.2.2

#print axioms d5_periodic
#print axioms recon_d5_periodic
#print axioms pair10_156_eq_1
#print axioms word5_satisfies_3A

end CertWord5
