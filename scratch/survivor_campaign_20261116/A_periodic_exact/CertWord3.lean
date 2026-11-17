import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Exact 3A certificate for the periodic gap-law driver of word `[3]`

Word `[3]` has `v`-period `L = 3`, time period `P = 6`, transient `mu = 1`, and cycle `lam = 84`.
For `v3 s := (s % 3 == 0)` and `d3 := alt (fun s => !v3 s)`, we prove:
* `d3_periodic`: `d3 (t + 6) = d3 t`
* `recon_d3_periodic`: `recon d3 k (t + 6) = recon d3 k t` (via `recon_shift`)
* `pair6_85_eq_1`: `pair6 85 = pair6 1` (by `decide`)
* `word3_satisfies_3A`: `∀ N, ∃ K ≥ N, recon d3 (K+1) 1 = false ∧ recon d3 (K+2) 1 = true ∧ recon d3 (K+3) 1 = false`
-/

namespace CertWord3

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-- Periodic gap-3 indicator sequence (`1, 0, 0, 1, 0, 0, ...`). -/
def v3 (s : Nat) : Bool := s % 3 == 0

/-- Periodic gap-law driver `alt (!v3)` for word `[3]`, of time period `P = 6`. -/
def d3 : Nat → Bool := alt (fun s => !v3 s)

theorem d3_periodic (t : Nat) : d3 (t + 6) = d3 t := by
  unfold d3 alt v3
  have hm : (t + 6) % 2 = t % 2 := by omega
  rw [hm]
  split
  · rfl
  · dsimp only
    have hd : ((t + 6) / 2) % 3 = (t / 2) % 3 := by omega
    rw [hd]

theorem d3_mod6 (t : Nat) : d3 t = d3 (t % 6) := by
  unfold d3 alt v3
  have hm : (t % 6) % 2 = t % 2 := by omega
  rw [hm]
  split
  · rfl
  · dsimp only
    have hd : ((t % 6) / 2) % 3 = (t / 2) % 3 := by omega
    rw [hd]

/-- Shift periodicity of `recon d3 k` via `recon_shift`. -/
theorem recon_d3_periodic (k t : Nat) : recon d3 k (t + 6) = recon d3 k t := by
  rw [recon_shift]
  have hd : (fun s => d3 (s + 6)) = d3 := funext d3_periodic
  rw [hd]

/-- Compact 6-bit row representation for fast kernel `decide` evaluation. -/
structure Row6 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  deriving DecidableEq

def Row6.get (r : Row6) (i : Nat) : Bool :=
  match i with
  | 0 => r.b0
  | 1 => r.b1
  | 2 => r.b2
  | 3 => r.b3
  | 4 => r.b4
  | _ => r.b5

def row6Zero : Row6 := ⟨false, false, false, false, false, false⟩

def row6D3 : Row6 := ⟨d3 0, d3 1, d3 2, d3 3, d3 4, d3 5⟩

def row6Step (a b : Row6) : Row6 :=
  ⟨ xor b.b1 (b.b0 || a.b0)
  , xor b.b2 (b.b1 || a.b1)
  , xor b.b3 (b.b2 || a.b2)
  , xor b.b4 (b.b3 || a.b3)
  , xor b.b5 (b.b4 || a.b4)
  , xor b.b0 (b.b5 || a.b5) ⟩

def stepPair6 (p : Row6 × Row6) : Row6 × Row6 :=
  (p.2, row6Step p.1 p.2)

def pair6 : Nat → Row6 × Row6
  | 0 => (row6Zero, row6D3)
  | k + 1 => stepPair6 (pair6 k)

theorem pair6_succ (k : Nat) : pair6 (k + 1) = stepPair6 (pair6 k) := rfl

theorem row6Step_get (a b : Row6) (i : Nat) (hi : i < 6) :
    (row6Step a b).get i = xor (b.get ((i + 1) % 6)) (b.get i || a.get i) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem recon_eq_pair6_both :
    ∀ k : Nat, (∀ t, recon d3 k t = (pair6 k).1.get (t % 6)) ∧
      (∀ t, recon d3 (k + 1) t = (pair6 k).2.get (t % 6))
  | 0 => by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [recon]
      have ht : t % 6 < 6 := Nat.mod_lt t (by omega)
      rcases (show t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 by omega) with
        h | h | h | h | h | h <;> simp [h, pair6, row6Zero, Row6.get]
    · rw [recon, d3_mod6 t]
      have ht : t % 6 < 6 := Nat.mod_lt t (by omega)
      rcases (show t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 by omega) with
        h | h | h | h | h | h <;> simp [h, pair6, row6D3, Row6.get, d3, alt, v3]
  | k + 1 => by
    have ih := recon_eq_pair6_both k
    refine ⟨ih.2, fun t => ?_⟩
    rw [recon_two, ih.2 (t + 1), ih.2 t, ih.1 t]
    show _ = (row6Step (pair6 k).1 (pair6 k).2).get (t % 6)
    rw [row6Step_get _ _ (t % 6) (Nat.mod_lt t (by omega)),
      show (t % 6 + 1) % 6 = (t + 1) % 6 by omega]

theorem recon_eq_pair6 (k t : Nat) : recon d3 k t = (pair6 k).1.get (t % 6) :=
  (recon_eq_pair6_both k).1 t

/-- Kernel-checked cycle identity for word `[3]`: transient `mu = 1`, cycle `lam = 84`. -/
theorem pair6_85_eq_1 : pair6 85 = pair6 1 := by decide +kernel

theorem pair6_add_84 (k : Nat) (hk : 1 ≤ k) : pair6 (k + 84) = pair6 k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => exact pair6_85_eq_1
  | succ m ih =>
    rw [show m + 1 + 1 + 84 = (m + 1 + 84) + 1 by omega, pair6_succ, ih (by omega), ← pair6_succ]

theorem pair6_add_mul_84 (k m : Nat) (hk : 1 ≤ k) : pair6 (k + m * 84) = pair6 k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) * 84 = (k + m * 84) + 84 by rw [Nat.succ_mul]; omega,
      pair6_add_84 (k + m * 84) (by omega), ih]

theorem pair6_witness_456 :
    (pair6 4).1.get 1 = false ∧ (pair6 5).1.get 1 = true ∧ (pair6 6).1.get 1 = false := by
  decide

theorem recon_d3_4_5_6 :
    recon d3 4 1 = false ∧ recon d3 5 1 = true ∧ recon d3 6 1 = false := by
  rw [recon_eq_pair6 4 1, recon_eq_pair6 5 1, recon_eq_pair6 6 1]
  exact pair6_witness_456

/-- **Exact 3A certificate for periodic gap-law word `[3]`** (`P = 6`, `mu = 1`, `lam = 84`). -/
theorem word3_satisfies_3A :
    ∀ N : Nat, ∃ K : Nat, N ≤ K ∧
      recon d3 (K + 1) 1 = false ∧
      recon d3 (K + 2) 1 = true ∧
      recon d3 (K + 3) 1 = false := by
  intro N
  refine ⟨3 + 84 * N, by omega, ?_, ?_, ?_⟩
  · rw [recon_eq_pair6, show 3 + 84 * N + 1 = 4 + N * 84 by omega,
      pair6_add_mul_84 4 N (by omega)]
    exact pair6_witness_456.1
  · rw [recon_eq_pair6, show 3 + 84 * N + 2 = 5 + N * 84 by omega,
      pair6_add_mul_84 5 N (by omega)]
    exact pair6_witness_456.2.1
  · rw [recon_eq_pair6, show 3 + 84 * N + 3 = 6 + N * 84 by omega,
      pair6_add_mul_84 6 N (by omega)]
    exact pair6_witness_456.2.2

/-- All odd rows (`t = 1, 3, 5`) have `010` in the 84-cycle (certifying all rotations/phases). -/
theorem pair6_all_odd_rows_010 :
    ((pair6 4).1.get 1 = false ∧ (pair6 5).1.get 1 = true ∧ (pair6 6).1.get 1 = false) ∧
    ((pair6 2).1.get 3 = false ∧ (pair6 3).1.get 3 = true ∧ (pair6 4).1.get 3 = false) ∧
    ((pair6 6).1.get 5 = false ∧ (pair6 7).1.get 5 = true ∧ (pair6 8).1.get 5 = false) := by
  decide

#print axioms d3_periodic
#print axioms recon_d3_periodic
#print axioms pair6_85_eq_1
#print axioms word3_satisfies_3A
#print axioms pair6_all_odd_rows_010

end CertWord3
