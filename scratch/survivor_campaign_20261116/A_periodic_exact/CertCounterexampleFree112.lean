import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Exact 3A-avoidance certificate for B's skeleton-only candidate `[1, 1, 2]` (`law = free_1234`)

Candidate word `[1, 1, 2]` (`v112 s := s % 4 != 3`, i.e. `1, 1, 1, 0` periodic, time period `P = 8`)
satisfies the unconditional even-time skeleton `d112 (2 * s) = true`, while violating the `{3, 5}`
gap law (gaps `1, 1, 2`).

We prove by kernel `decide` and `recon`:
* `d112_even`: `∀ s, d112 (2 * s) = true`
* `d112_periodic`: `d112 (t + 8) = d112 t`
* `recon_d112_periodic`: `recon d112 k (t + 8) = recon d112 k t` (via `recon_shift`)
* `pair8_16_eq_9`: `pair8 16 = pair8 9` (transient `mu = 9`, cycle `lam = 7`)
* `free112_avoids_010_forever`: `∀ K ≥ 8, ¬ (recon d112 (K+1) 1 = false ∧ recon d112 (K+2) 1 = true ∧ recon d112 (K+3) 1 = false)`
* `free112_not_3A`: negation of 3A for `d112`, eliminating the hypothesis that the even-time
  skeleton `d (2 * s) = true` alone forces 3A.
-/

namespace CertCounterexampleFree112

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-- Periodic indicator for gap word `[1, 1, 2]`: `[1, 1, 1, 0]` repeating (`s % 4 != 3`). -/
def v112 (s : Nat) : Bool := s % 4 != 3

/-- Driver `alt (!v112)` of time period `P = 8`. -/
def d112 : Nat → Bool := alt (fun s => !v112 s)

theorem d112_even (s : Nat) : d112 (2 * s) = true := alt_even _ s

theorem d112_periodic (t : Nat) : d112 (t + 8) = d112 t := by
  unfold d112 alt v112
  have hm : (t + 8) % 2 = t % 2 := by omega
  rw [hm]
  split
  · rfl
  · dsimp only
    have hd : ((t + 8) / 2) % 4 = (t / 2) % 4 := by omega
    rw [hd]

theorem d112_mod8 (t : Nat) : d112 t = d112 (t % 8) := by
  unfold d112 alt v112
  have hm : (t % 8) % 2 = t % 2 := by omega
  rw [hm]
  split
  · rfl
  · dsimp only
    have hd : ((t % 8) / 2) % 4 = (t / 2) % 4 := by omega
    rw [hd]

theorem recon_d112_periodic (k t : Nat) : recon d112 k (t + 8) = recon d112 k t := by
  rw [recon_shift]
  have hd : (fun s => d112 (s + 8)) = d112 := funext d112_periodic
  rw [hd]

structure Row8 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  deriving DecidableEq

def Row8.get (r : Row8) (i : Nat) : Bool :=
  match i with
  | 0 => r.b0
  | 1 => r.b1
  | 2 => r.b2
  | 3 => r.b3
  | 4 => r.b4
  | 5 => r.b5
  | 6 => r.b6
  | _ => r.b7

def row8Zero : Row8 := ⟨false, false, false, false, false, false, false, false⟩

def row8D112 : Row8 := ⟨d112 0, d112 1, d112 2, d112 3, d112 4, d112 5, d112 6, d112 7⟩

def row8Step (a b : Row8) : Row8 :=
  ⟨ xor b.b1 (b.b0 || a.b0)
  , xor b.b2 (b.b1 || a.b1)
  , xor b.b3 (b.b2 || a.b2)
  , xor b.b4 (b.b3 || a.b3)
  , xor b.b5 (b.b4 || a.b4)
  , xor b.b6 (b.b5 || a.b5)
  , xor b.b7 (b.b6 || a.b6)
  , xor b.b0 (b.b7 || a.b7) ⟩

def stepPair8 (p : Row8 × Row8) : Row8 × Row8 :=
  (p.2, row8Step p.1 p.2)

def pair8 : Nat → Row8 × Row8
  | 0 => (row8Zero, row8D112)
  | k + 1 => stepPair8 (pair8 k)

theorem pair8_succ (k : Nat) : pair8 (k + 1) = stepPair8 (pair8 k) := rfl

theorem row8Step_get (a b : Row8) (i : Nat) (hi : i < 8) :
    (row8Step a b).get i = xor (b.get ((i + 1) % 8)) (b.get i || a.get i) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem recon_eq_pair8_both :
    ∀ k : Nat, (∀ t, recon d112 k t = (pair8 k).1.get (t % 8)) ∧
      (∀ t, recon d112 (k + 1) t = (pair8 k).2.get (t % 8))
  | 0 => by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [recon]
      have ht : t % 8 < 8 := Nat.mod_lt t (by omega)
      rcases (show t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨
          t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 by omega) with
        h | h | h | h | h | h | h | h <;> simp [h, pair8, row8Zero, Row8.get]
    · rw [recon, d112_mod8 t]
      have ht : t % 8 < 8 := Nat.mod_lt t (by omega)
      rcases (show t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨
          t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 by omega) with
        h | h | h | h | h | h | h | h <;> simp [h, pair8, row8D112, Row8.get, d112, alt, v112]
  | k + 1 => by
    have ih := recon_eq_pair8_both k
    refine ⟨ih.2, fun t => ?_⟩
    rw [recon_two, ih.2 (t + 1), ih.2 t, ih.1 t]
    show _ = (row8Step (pair8 k).1 (pair8 k).2).get (t % 8)
    rw [row8Step_get _ _ (t % 8) (Nat.mod_lt t (by omega)),
      show (t % 8 + 1) % 8 = (t + 1) % 8 by omega]

theorem recon_eq_pair8 (k t : Nat) : recon d112 k t = (pair8 k).1.get (t % 8) :=
  (recon_eq_pair8_both k).1 t

/-- Kernel-checked cycle entry for `[1, 1, 2]`: transient `mu = 9`, cycle `lam = 7`. -/
theorem pair8_16_eq_9 : pair8 16 = pair8 9 := by decide

theorem pair8_add_7 (k : Nat) (hk : 9 ≤ k) : pair8 (k + 7) = pair8 k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 9 := ⟨k - 9, by omega⟩
  induction m with
  | zero => exact pair8_16_eq_9
  | succ m ih =>
    rw [show m + 9 + 1 + 7 = (m + 9 + 7) + 1 by omega, pair8_succ, ih (by omega), ← pair8_succ]

theorem pair8_add_mul_7 (k m : Nat) (hk : 9 ≤ k) : pair8 (k + m * 7) = pair8 k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) * 7 = (k + m * 7) + 7 by rw [Nat.succ_mul]; omega,
      pair8_add_7 (k + m * 7) (by omega), ih]

def row1Has010From (k : Nat) : Bool :=
  !((pair8 k).1.get 1) && (pair8 (k + 1)).1.get 1 && !((pair8 (k + 2)).1.get 1)

theorem cycle_no_010_row1 :
    row1Has010From 9 = false ∧ row1Has010From 10 = false ∧
    row1Has010From 11 = false ∧ row1Has010From 12 = false ∧
    row1Has010From 13 = false ∧ row1Has010From 14 = false ∧
    row1Has010From 15 = false := by
  decide

theorem no_010_at_offset (r : Nat) (hr : r < 7) :
    ¬ ((pair8 (9 + r)).1.get 1 = false ∧
       (pair8 (9 + r + 1)).1.get 1 = true ∧
       (pair8 (9 + r + 2)).1.get 1 = false) := by
  intro ⟨h0, h1, h2⟩
  have hc : row1Has010From (9 + r) = true := by
    simp [row1Has010From, h0, h1, h2]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hc (by rw [cycle_no_010_row1.1]; decide)
  · exact absurd hc (by rw [cycle_no_010_row1.2.1]; decide)
  · exact absurd hc (by rw [cycle_no_010_row1.2.2.1]; decide)
  · exact absurd hc (by rw [cycle_no_010_row1.2.2.2.1]; decide)
  · exact absurd hc (by rw [cycle_no_010_row1.2.2.2.2.1]; decide)
  · exact absurd hc (by rw [cycle_no_010_row1.2.2.2.2.2.1]; decide)
  · exact absurd hc (by rw [cycle_no_010_row1.2.2.2.2.2.2]; decide)

/-- **For all `K ≥ 8`, row 1 of `recon d112` never contains `010`.** -/
theorem free112_avoids_010_forever :
    ∀ K : Nat, 8 ≤ K →
      ¬ (recon d112 (K + 1) 1 = false ∧
         recon d112 (K + 2) 1 = true ∧
         recon d112 (K + 3) 1 = false) := by
  intro K hK h
  let r := (K - 8) % 7
  let m := (K - 8) / 7
  have hr : r < 7 := Nat.mod_lt (K - 8) (by omega)
  have hdiv : (K - 8) = r + m * 7 := by omega
  have h1 : K + 1 = (9 + r) + m * 7 := by omega
  have h2 : K + 2 = (9 + r + 1) + m * 7 := by omega
  have h3 : K + 3 = (9 + r + 2) + m * 7 := by omega
  rw [recon_eq_pair8, recon_eq_pair8, recon_eq_pair8] at h
  rw [h1, pair8_add_mul_7 (9 + r) m (by omega)] at h
  rw [h2, pair8_add_mul_7 (9 + r + 1) m (by omega)] at h
  rw [h3, pair8_add_mul_7 (9 + r + 2) m (by omega)] at h
  exact no_010_at_offset r hr h

/-- **Skeleton-only 3A hypothesis refuted**: `d112` satisfies `∀ s, d112 (2*s) = true`, yet fails 3A. -/
theorem free112_not_3A :
    ¬ (∀ N : Nat, ∃ K : Nat, N ≤ K ∧
      recon d112 (K + 1) 1 = false ∧
      recon d112 (K + 2) 1 = true ∧
      recon d112 (K + 3) 1 = false) := by
  intro h
  obtain ⟨K, hK, hocc⟩ := h 8
  exact free112_avoids_010_forever K hK hocc

#print axioms d112_even
#print axioms d112_periodic
#print axioms recon_d112_periodic
#print axioms pair8_16_eq_9
#print axioms free112_avoids_010_forever
#print axioms free112_not_3A

end CertCounterexampleFree112
