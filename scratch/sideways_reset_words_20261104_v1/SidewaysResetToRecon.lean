import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Workstream 1: Universal Sideways Driver Reset Words (`010`, `0100`, `0101`) & `Rule30ZeroBoundary.recon` Bridge

Bridges the abstract 2-bit sideways state transducer (`SidewaysResetExperiment.lean`) directly to
`Rule30ZeroBoundary.recon`, `Rule30ZeroBoundary.Theta`, and `Rule30PeriodTwoSideways.Psi`:

1. **Universal `010` Black-Forcing Lemma (`recon_force_black_of_010`)**:
   In `recon a (k + 2) t = xor (recon a (k + 1) (t + 1)) (recon a (k + 1) t || recon a k t)`,
   if the upper row `recon a · (t + 1)` has `0, 1, 0` (`false, true, false`) at depths
   `K + 1, K + 2, K + 3`, then `recon a (K + 4) t = true` **unconditionally** (for all 4 possible
   state pairs `(recon a K t, recon a (K + 1) t)`).
2. **Universal `0100` & `0101` Full-State Reset Lemmas (`recon_reset_of_0100`, `recon_reset_of_0101`)**:
   - Upper driver word `0100` at depths `K + 1 .. K + 4` forces
     `(recon a (K + 4) t, recon a (K + 5) t) = (true, true)` unconditionally.
   - Upper driver word `0101` at depths `K + 1 .. K + 4` forces
     `(recon a (K + 4) t, recon a (K + 5) t) = (true, false)` unconditionally.
3. **Reduction of `CQ01Empty` to Unbounded `010` Reset Words on Row `t = 1` (`not_finSupp_Psi_of_unbounded_row1_010`)**:
   Whenever row `t = 1` of `recon (alt (fun s => !u R s))` contains `010` at infinitely many depths
   `K`, `Psi R` has infinitely many black cells (`¬ FinSupp (Psi R)`), without assuming any
   `728`-periodic control!
-/

namespace Ruliology.SidewaysResetWords

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-- Abstract 2-bit sideways step from `SidewaysResetExperiment.lean`:
    `(x0, x1) ↦ (x1, xor u (x1 || x0))`. -/
def step (s : Bool × Bool) (u : Bool) : Bool × Bool :=
  (s.2, xor u (s.2 || s.1))

def run : (Bool × Bool) → List Bool → Bool × Bool
  | s, [] => s
  | s, u :: us => run (step s u) us

theorem force_black_010 :
    ∀ b0 b1 : Bool, (run (b0, b1) [false, true, false]).2 = true := by
  decide

theorem reset_0100 :
    ∀ b0 b1 : Bool, run (b0, b1) [false, true, false, false] = (true, true) := by
  decide

theorem reset_0101 :
    ∀ b0 b1 : Bool, run (b0, b1) [false, true, false, true] = (true, false) := by
  decide

/-- The 2-bit depth state of row `t` at depths `(K, K + 1)`. -/
def reconPair (a : Nat → Bool) (K t : Nat) : Bool × Bool :=
  (recon a K t, recon a (K + 1) t)

/-- Stepping `reconPair a K t` with upper driver bit `recon a (K + 1) (t + 1)` yields
    `reconPair a (K + 1) t`. -/
theorem step_reconPair (a : Nat → Bool) (K t : Nat) :
    step (reconPair a K t) (recon a (K + 1) (t + 1)) = reconPair a (K + 1) t := by
  unfold step reconPair
  rw [← recon_two a K t]

/-- Universal `010` Black-Forcing Theorem on `Rule30ZeroBoundary.recon`:
    If row `t + 1` has `false, true, false` at depths `K + 1, K + 2, K + 3`, then
    row `t` is forced to `true` at depth `K + 4`, regardless of `(recon a K t, recon a (K + 1) t)`. -/
theorem recon_force_black_of_010 (a : Nat → Bool) (K t : Nat)
    (h1 : recon a (K + 1) (t + 1) = false)
    (h2 : recon a (K + 2) (t + 1) = true)
    (h3 : recon a (K + 3) (t + 1) = false) :
    recon a (K + 4) t = true := by
  have hstep1 : recon a (K + 2) t = xor (recon a (K + 1) (t + 1)) (recon a (K + 1) t || recon a K t) :=
    recon_two a K t
  have hstep2 : recon a (K + 3) t = xor (recon a (K + 2) (t + 1)) (recon a (K + 2) t || recon a (K + 1) t) :=
    recon_two a (K + 1) t
  have hstep3 : recon a (K + 4) t = xor (recon a (K + 3) (t + 1)) (recon a (K + 3) t || recon a (K + 2) t) :=
    recon_two a (K + 2) t
  rw [h1] at hstep1
  rw [h2, hstep1] at hstep2
  rw [h3, hstep2, hstep1] at hstep3
  rw [hstep3]
  cases recon a K t <;> cases recon a (K + 1) t <;> rfl

/-- Universal `0100` Full-State Reset Theorem on `Rule30ZeroBoundary.recon`:
    If row `t + 1` has `false, true, false, false` at depths `K + 1 .. K + 4`, then
    `(recon a (K + 4) t, recon a (K + 5) t) = (true, true)`. -/
theorem recon_reset_of_0100 (a : Nat → Bool) (K t : Nat)
    (h1 : recon a (K + 1) (t + 1) = false)
    (h2 : recon a (K + 2) (t + 1) = true)
    (h3 : recon a (K + 3) (t + 1) = false)
    (h4 : recon a (K + 4) (t + 1) = false) :
    recon a (K + 4) t = true ∧ recon a (K + 5) t = true := by
  have hk4 : recon a (K + 4) t = true := recon_force_black_of_010 a K t h1 h2 h3
  refine ⟨hk4, ?_⟩
  have hstep4 : recon a (K + 5) t = xor (recon a (K + 4) (t + 1)) (recon a (K + 4) t || recon a (K + 3) t) :=
    recon_two a (K + 3) t
  rw [h4, hk4] at hstep4
  rw [hstep4]
  cases recon a (K + 3) t <;> rfl

/-- Universal `0101` Full-State Reset Theorem on `Rule30ZeroBoundary.recon`:
    If row `t + 1` has `false, true, false, true` at depths `K + 1 .. K + 4`, then
    `(recon a (K + 4) t, recon a (K + 5) t) = (true, false)`. -/
theorem recon_reset_of_0101 (a : Nat → Bool) (K t : Nat)
    (h1 : recon a (K + 1) (t + 1) = false)
    (h2 : recon a (K + 2) (t + 1) = true)
    (h3 : recon a (K + 3) (t + 1) = false)
    (h4 : recon a (K + 4) (t + 1) = true) :
    recon a (K + 4) t = true ∧ recon a (K + 5) t = false := by
  have hk4 : recon a (K + 4) t = true := recon_force_black_of_010 a K t h1 h2 h3
  refine ⟨hk4, ?_⟩
  have hstep4 : recon a (K + 5) t = xor (recon a (K + 4) (t + 1)) (recon a (K + 4) t || recon a (K + 3) t) :=
    recon_two a (K + 3) t
  rw [h4, hk4] at hstep4
  rw [hstep4]
  cases recon a (K + 3) t <;> rfl

/-- Corollary: any `0100` or `0101` driver word on row `t + 1` where `a` and `b` agree on
    `[K + 1, K + 4]` synchronizes `(recon a · t, recon b · t)` at `(K + 4, K + 5)` in **4 steps**
    (compared to the 29-step worst-case bound over arbitrary periodic segments). -/
theorem recon_sync4_of_010x (a b : Nat → Bool) (K t : Nat)
    (h1a : recon a (K + 1) (t + 1) = false)
    (h2a : recon a (K + 2) (t + 1) = true)
    (h3a : recon a (K + 3) (t + 1) = false)
    (h1b : recon b (K + 1) (t + 1) = false)
    (h2b : recon b (K + 2) (t + 1) = true)
    (h3b : recon b (K + 3) (t + 1) = false)
    (h4 : recon a (K + 4) (t + 1) = recon b (K + 4) (t + 1)) :
    recon a (K + 4) t = recon b (K + 4) t ∧ recon a (K + 5) t = recon b (K + 5) t := by
  have hk4a : recon a (K + 4) t = true := recon_force_black_of_010 a K t h1a h2a h3a
  have hk4b : recon b (K + 4) t = true := recon_force_black_of_010 b K t h1b h2b h3b
  refine ⟨by rw [hk4a, hk4b], ?_⟩
  cases h4v : recon a (K + 4) (t + 1)
  · have h4bv : recon b (K + 4) (t + 1) = false := by rw [← h4, h4v]
    have ha5 := (recon_reset_of_0100 a K t h1a h2a h3a h4v).2
    have hb5 := (recon_reset_of_0100 b K t h1b h2b h3b h4bv).2
    rw [ha5, hb5]
  · have h4bv : recon b (K + 4) (t + 1) = true := by rw [← h4, h4v]
    have ha5 := (recon_reset_of_0101 a K t h1a h2a h3a h4v).2
    have hb5 := (recon_reset_of_0101 b K t h1b h2b h3b h4bv).2
    rw [ha5, hb5]

/-- Row-1 `010` witness predicate for a free-bit sequence `f`:
    `recon (alt f) · 1` exhibits `false, true, false` at `(K + 1, K + 2, K + 3)`. -/
def HasRow1Reset010 (f : Nat → Bool) (K : Nat) : Prop :=
  recon (alt f) (K + 1) 1 = false ∧
  recon (alt f) (K + 2) 1 = true ∧
  recon (alt f) (K + 3) 1 = false

/-- Every `010` occurrence on row `t = 1` of `recon (alt f)` forces `Theta f (K + 4) = true`. -/
theorem Theta_eq_true_of_hasRow1Reset010 (f : Nat → Bool) (K : Nat)
    (h : HasRow1Reset010 f K) :
    Theta f (K + 4) = true := by
  rcases h with ⟨h1, h2, h3⟩
  show recon (alt f) (K + 4) 0 = true
  exact recon_force_black_of_010 (alt f) K 0 h1 h2 h3

/-- Specializing to `Psi R = Theta (fun s => !u R s)`: every `010` occurrence on row `t = 1`
    forces `Psi R (K + 4) = true`. -/
theorem Psi_eq_true_of_hasRow1Reset010 (R : Nat → Bool) (K : Nat)
    (h : HasRow1Reset010 (fun s => !u R s) K) :
    Psi R (K + 4) = true :=
  Theta_eq_true_of_hasRow1Reset010 (fun s => !u R s) K h

/-- **Period-Free Reset-Word Route to `¬ FinSupp (Psi R)` (`CQ01Empty` when `R = empty`)**:
    If row `t = 1` of `recon (alt (fun s => !u R s))` contains `010` at arbitrarily large depths,
    then `Psi R` is not finitely supported (`¬ FinSupp (Psi R)`). -/
theorem not_finSupp_Psi_of_unbounded_row1_010 (R : Nat → Bool)
    (hunb : ∀ W : Nat, ∃ K : Nat, W ≤ K ∧ HasRow1Reset010 (fun s => !u R s) K) :
    ¬ FinSupp (Psi R) := by
  rintro ⟨W, hW⟩
  obtain ⟨K, hWK, h010⟩ := hunb W
  have htrue : Psi R (K + 4) = true := Psi_eq_true_of_hasRow1Reset010 R K h010
  have hfalse : Psi R (K + 4) = false := hW (K + 4) (by omega)
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- **Two-Row Universal Cascade Theorem (`010101` on row `t + 2` forces black on row `t`)**:
    If row `t + 2` has the 6-bit word `0, 1, 0, 1, 0, 1` (`false, true, false, true, false, true`)
    at depths `K + 1 .. K + 6`, then:
    1. Row `t + 1` is forced to `(false, true, false)` (`010`) at depths `(K + 5, K + 6, K + 7)`
       independently of `(recon a K (t + 1), recon a (K + 1) (t + 1))`.
    2. Consequently, row `t` is forced to `true` at depth `K + 8` independently of **both**
       `(recon a K (t + 1), recon a (K + 1) (t + 1))` and `(recon a (K + 4) t, recon a (K + 5) t)`! -/
theorem recon_two_row_force_black_of_010101 (a : Nat → Bool) (K t : Nat)
    (h1 : recon a (K + 1) (t + 2) = false)
    (h2 : recon a (K + 2) (t + 2) = true)
    (h3 : recon a (K + 3) (t + 2) = false)
    (h4 : recon a (K + 4) (t + 2) = true)
    (h5 : recon a (K + 5) (t + 2) = false)
    (h6 : recon a (K + 6) (t + 2) = true) :
    (recon a (K + 5) (t + 1) = false ∧
     recon a (K + 6) (t + 1) = true ∧
     recon a (K + 7) (t + 1) = false) ∧
    recon a (K + 8) t = true := by
  have hreset := recon_reset_of_0101 a K (t + 1) h1 h2 h3 h4
  rcases hreset with ⟨hk4, hk5⟩
  have hk6 : recon a (K + 6) (t + 1) = true := by
    have hstep5 := recon_two a (K + 4) (t + 1)
    rw [h5, hk5, hk4] at hstep5
    exact hstep5
  have hk7 : recon a (K + 7) (t + 1) = false := by
    have hstep6 := recon_two a (K + 5) (t + 1)
    rw [h6, hk6, hk5] at hstep6
    exact hstep6
  have hk8 : recon a (K + 8) t = true :=
    recon_force_black_of_010 a (K + 4) t hk5 hk6 hk7
  exact ⟨⟨hk5, hk6, hk7⟩, hk8⟩

/-! ## Section 4: All-Height Alternating Reset Cascade Induction (`3h -> 4h`) -/

/-- The alternating zero-first bit at 0-based offset `j`:
    `false` (`0`) for even `j`, `true` (`1`) for odd `j`. -/
def altBit : Nat → Bool
  | 0 => false
  | j + 1 => !(altBit j)

theorem altBit_zero : altBit 0 = false := rfl
theorem altBit_one : altBit 1 = true := rfl
theorem altBit_two : altBit 2 = false := rfl
theorem altBit_three : altBit 3 = true := rfl

theorem altBit_succ (j : Nat) : altBit (j + 1) = !(altBit j) := rfl

theorem altBit_add_two (j : Nat) : altBit (j + 2) = altBit j :=
  Bool.not_not (altBit j)

theorem altBit_add_four (j : Nat) : altBit (j + 4) = altBit j := by
  calc
    altBit (j + 4) = altBit ((j + 2) + 2) := rfl
    _ = altBit (j + 2) := altBit_add_two (j + 2)
    _ = altBit j := altBit_add_two j

/-- `HasAltZeroFirst a r K L` holds when row `r` of `recon a` contains the alternating
    zero-first word `0, 1, 0, 1, ...` of length `L` starting at depth `K + 1`:
    `∀ j < L, recon a (K + 1 + j) r = altBit j`. -/
def HasAltZeroFirst (a : Nat → Bool) (r K L : Nat) : Prop :=
  ∀ j : Nat, j < L → recon a (K + 1 + j) r = altBit j

/-- Base 1-row (`h = 1`, `L = 3`) equivalence: `HasAltZeroFirst a (t + 1) K 3` forces
    `recon a (K + 4) t = true`. -/
theorem recon_force_black_of_hasAltZeroFirst_len3 (a : Nat → Bool) (K t : Nat)
    (h : HasAltZeroFirst a (t + 1) K 3) :
    recon a (K + 4) t = true := by
  have h1 : recon a (K + 1) (t + 1) = false := by simpa [altBit] using h 0 (by omega)
  have h2 : recon a (K + 2) (t + 1) = true := by simpa [altBit] using h 1 (by omega)
  have h3 : recon a (K + 3) (t + 1) = false := by simpa [altBit] using h 2 (by omega)
  exact recon_force_black_of_010 a K t h1 h2 h3

/-- **Alternating Continuation Lemma**:
    For an alternating upper driver of length `L >= 4` on row `t + 1` starting at `K + 1`:
    - The prefix `0101` at `K + 1 .. K + 4` resets the lower pair at `(K + 4, K + 5)` to `(true, false)`.
    - Continuing the alternating upper driver keeps the lower adjacent pair alternating:
      `(recon a (K + 4 + j) t, recon a (K + 5 + j) t) = (!(altBit j), altBit j)` for all `j + 3 < L`. -/
theorem recon_alt_pair_of_hasAltZeroFirst (a : Nat → Bool) (K t L : Nat)
    (hL : 4 ≤ L) (hup : HasAltZeroFirst a (t + 1) K L) :
    ∀ j : Nat, j + 3 < L →
      recon a (K + 4 + j) t = !(altBit j) ∧
      recon a (K + 5 + j) t = altBit j
  | 0, _ => by
      have h1 : recon a (K + 1) (t + 1) = false := by simpa [altBit] using hup 0 (by omega)
      have h2 : recon a (K + 2) (t + 1) = true := by simpa [altBit] using hup 1 (by omega)
      have h3 : recon a (K + 3) (t + 1) = false := by simpa [altBit] using hup 2 (by omega)
      have h4 : recon a (K + 4) (t + 1) = true := by simpa [altBit] using hup 3 (by omega)
      simpa [altBit] using recon_reset_of_0101 a K t h1 h2 h3 h4
  | j + 1, hj => by
      have ih := recon_alt_pair_of_hasAltZeroFirst a K t L hL hup j (by omega)
      rcases ih with ⟨ih4, ih5⟩
      have hfirst : recon a (K + 4 + (j + 1)) t = !(altBit (j + 1)) := by
        have hk : K + 4 + (j + 1) = K + 5 + j := by omega
        rw [hk, ih5, altBit_succ, Bool.not_not]
      refine ⟨hfirst, ?_⟩
      have hstep := recon_two a (K + 4 + j) t
      have hk2 : K + 4 + j + 2 = K + 5 + (j + 1) := by omega
      have hk1 : K + 4 + j + 1 = K + 5 + j := by omega
      have hup_idx : K + 5 + j = K + 1 + (j + 4) := by omega
      have hup_val : recon a (K + 5 + j) (t + 1) = altBit j := by
        rw [hup_idx, hup (j + 4) (by omega), altBit_add_four]
      rw [hk2, hk1, hup_val, ih5, ih4] at hstep
      rw [hstep, altBit_succ]
      cases altBit j <;> rfl

/-- **Single-Row Alternating Reduction Step (`L ↦ L - 3`, `K ↦ K + 4`)**:
    An alternating zero-first word of length `L >= 4` on row `t + 1` starting at `K + 1`
    forces an alternating zero-first word of length `L - 3` on row `t` starting at `(K + 4) + 1 = K + 5`. -/
theorem hasAltZeroFirst_step (a : Nat → Bool) (K t L : Nat)
    (hL : 4 ≤ L) (hup : HasAltZeroFirst a (t + 1) K L) :
    HasAltZeroFirst a t (K + 4) (L - 3) := by
  intro j hj
  have hpair := recon_alt_pair_of_hasAltZeroFirst a K t L hL hup j (by omega)
  have hk : (K + 4) + 1 + j = K + 5 + j := by omega
  rw [hk]
  exact hpair.2

/-- **All-Height Induction (`m = h - 1`, so height is `m + 1`)**:
    For every `m : Nat`, an alternating zero-first word of length `3 * (m + 1)` on row
    `t + (m + 1)` starting at depth `K + 1` forces `recon a (K + 4 * (m + 1)) t = true`. -/
theorem recon_force_black_of_hasAltZeroFirst_succ (a : Nat → Bool) (t : Nat) :
    ∀ (m K : Nat),
      HasAltZeroFirst a (t + (m + 1)) K (3 * (m + 1)) →
      recon a (K + 4 * (m + 1)) t = true
  | 0, K, h => by
      simpa using recon_force_black_of_hasAltZeroFirst_len3 a K t h
  | m + 1, K, h => by
      have ht : t + (m + 1 + 1) = (t + (m + 1)) + 1 := by omega
      have hup : HasAltZeroFirst a ((t + (m + 1)) + 1) K (3 * (m + 2)) := by
        simpa [ht] using h
      have hstep := hasAltZeroFirst_step a K (t + (m + 1)) (3 * (m + 2)) (by omega) hup
      have hlen : 3 * (m + 2) - 3 = 3 * (m + 1) := by omega
      rw [hlen] at hstep
      have ih := recon_force_black_of_hasAltZeroFirst_succ a t m (K + 4) hstep
      have hk : (K + 4) + 4 * (m + 1) = K + 4 * (m + 2) := by omega
      rw [← hk]
      exact ih

/-- **All-Height Alternating Reset Cascade Theorem (`3h -> 4h` for all `h >= 1`)**:
    For every height `h >= 1`, an alternating zero-first driver of length `3 * h` on row `t + h`
    at depths `K + 1 .. K + 3 * h` forces `recon a (K + 4 * h) t = true`, regardless of the
    initial two-bit states of all `h` lower rows. -/
theorem recon_force_black_of_hasAltZeroFirst (a : Nat → Bool) (K t h : Nat)
    (hh : 1 ≤ h) (halt : HasAltZeroFirst a (t + h) K (3 * h)) :
    recon a (K + 4 * h) t = true := by
  have hm : (h - 1) + 1 = h := by omega
  have halt' : HasAltZeroFirst a (t + ((h - 1) + 1)) K (3 * ((h - 1) + 1)) := by
    simpa [hm] using halt
  have hres := recon_force_black_of_hasAltZeroFirst_succ a t (h - 1) K halt'
  simpa [hm] using hres

/-- Specializing `recon_force_black_of_hasAltZeroFirst` to `t = 0` (`Theta`):
    an alternating word of length `3 * h` on row `h` forces `Theta f (K + 4 * h) = true`. -/
theorem Theta_eq_true_of_hasAltZeroFirst (f : Nat → Bool) (K h : Nat)
    (hh : 1 ≤ h) (halt : HasAltZeroFirst (alt f) h K (3 * h)) :
    Theta f (K + 4 * h) = true := by
  show recon (alt f) (K + 4 * h) 0 = true
  have halt0 : HasAltZeroFirst (alt f) (0 + h) K (3 * h) := by simpa using halt
  exact recon_force_black_of_hasAltZeroFirst (alt f) K 0 h hh halt0

/-- Specializing to `Psi R = Theta (fun s => !u R s)`:
    an alternating word of length `3 * h` on row `h` forces `Psi R (K + 4 * h) = true`. -/
theorem Psi_eq_true_of_hasAltZeroFirst (R : Nat → Bool) (K h : Nat)
    (hh : 1 ≤ h) (halt : HasAltZeroFirst (alt (fun s => !u R s)) h K (3 * h)) :
    Psi R (K + 4 * h) = true :=
  Theta_eq_true_of_hasAltZeroFirst (fun s => !u R s) K h hh halt

/-- **Multi-Row Unbounded Alternating Cascade Criterion for `¬ FinSupp (Psi R)`**:
    If for every `W : Nat` there exist a height `h >= 1` and depth `K` with `W <= K + 4 * h`
    such that row `h` has an alternating zero-first word of length `3 * h` at `K + 1 .. K + 3 * h`,
    then `Psi R` is not finitely supported (`¬ FinSupp (Psi R)`). -/
theorem not_finSupp_Psi_of_unbounded_multirow_alt_cascade (R : Nat → Bool)
    (hunb : ∀ W : Nat, ∃ h K : Nat,
      1 ≤ h ∧ W ≤ K + 4 * h ∧ HasAltZeroFirst (alt (fun s => !u R s)) h K (3 * h)) :
    ¬ FinSupp (Psi R) := by
  rintro ⟨W, hW⟩
  obtain ⟨h, K, hh, hWK, halt⟩ := hunb (W + 1)
  have htrue : Psi R (K + 4 * h) = true := Psi_eq_true_of_hasAltZeroFirst R K h hh halt
  have hfalse : Psi R (K + 4 * h) = false := hW (K + 4 * h) (by omega)
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-! ## Section 5: The Second Infinite Reset Family (`0 1^{3m + 1} 0`) -/

/-- After upper driver prefix `0, 1` (`false, true`) at `(K + 1, K + 2)` on row `t + 1`,
    the lower pair `(recon a (K + 2) t, recon a (K + 3) t)` always consists of two opposite
    bits (`xor (recon a (K + 2) t) (recon a (K + 3) t) = true`). -/
theorem recon_opp_after_01 (a : Nat → Bool) (K t : Nat)
    (h1 : recon a (K + 1) (t + 1) = false)
    (h2 : recon a (K + 2) (t + 1) = true) :
    xor (recon a (K + 2) t) (recon a (K + 3) t) = true := by
  have hstep1 := recon_two a K t
  have hstep2 := recon_two a (K + 1) t
  rw [h1] at hstep1
  rw [h2, hstep1] at hstep2
  rw [hstep1, hstep2]
  cases recon a K t <;> cases recon a (K + 1) t <;> rfl

/-- Three consecutive `1`s (`true, true, true`) on row `t + 1` at `(k + 1, k + 2, k + 3)`
    preserve opposite-bit parity `xor (recon a k t) (recon a (k + 1) t) = true` at `(k + 3, k + 4)`
    (because `111` acts as the exact 3-cycle `(1,0) -> (0,0) -> (0,1) -> (1,0)`). -/
theorem recon_step_111_preserves_opp (a : Nat → Bool) (k t : Nat)
    (hopp : xor (recon a k t) (recon a (k + 1) t) = true)
    (hu1 : recon a (k + 1) (t + 1) = true)
    (hu2 : recon a (k + 2) (t + 1) = true)
    (hu3 : recon a (k + 3) (t + 1) = true) :
    xor (recon a (k + 3) t) (recon a (k + 4) t) = true := by
  have hs1 := recon_two a k t
  have hs2 := recon_two a (k + 1) t
  have hs3 := recon_two a (k + 2) t
  rw [hu1] at hs1
  rw [hu2, hs1] at hs2
  rw [hu3, hs2, hs1] at hs3
  rw [hs2, hs3]
  cases h0 : recon a k t <;> cases h1 : recon a (k + 1) t <;> simp_all

/-- Predicate for the reset word `0 1^{3m + 1} 0` on row `t + 1` starting at `K + 1`:
    - `recon a (K + 1) (t + 1) = false`,
    - `recon a (K + 2 + j) (t + 1) = true` for all `j < 3 * m + 1`,
    - `recon a (K + 3 * m + 3) (t + 1) = false`. -/
def HasZeroOnes3m1Zero (a : Nat → Bool) (r K m : Nat) : Prop :=
  recon a (K + 1) r = false ∧
  (∀ j : Nat, j < 3 * m + 1 → recon a (K + 2 + j) r = true) ∧
  recon a (K + 3 * m + 3) r = false

theorem recon_opp_after_01_and_3m_ones (a : Nat → Bool) (K t : Nat)
    (h0 : recon a (K + 1) (t + 1) = false) :
    ∀ m : Nat,
      (∀ j : Nat, j < 3 * m + 1 → recon a (K + 2 + j) (t + 1) = true) →
      xor (recon a (K + 3 * m + 2) t) (recon a (K + 3 * m + 3) t) = true
  | 0, hones => by
      have h1 : recon a (K + 2) (t + 1) = true := hones 0 (by omega)
      simpa using recon_opp_after_01 a K t h0 h1
  | m + 1, hones => by
      have ih := recon_opp_after_01_and_3m_ones a K t h0 m (fun j hj => hones j (by omega))
      have hu1 : recon a ((K + 3 * m + 2) + 1) (t + 1) = true := by
        have hk : (K + 3 * m + 2) + 1 = K + 2 + (3 * m + 1) := by omega
        rw [hk]
        exact hones (3 * m + 1) (by omega)
      have hu2 : recon a ((K + 3 * m + 2) + 2) (t + 1) = true := by
        have hk : (K + 3 * m + 2) + 2 = K + 2 + (3 * m + 2) := by omega
        rw [hk]
        exact hones (3 * m + 2) (by omega)
      have hu3 : recon a ((K + 3 * m + 2) + 3) (t + 1) = true := by
        have hk : (K + 3 * m + 2) + 3 = K + 2 + (3 * m + 3) := by omega
        rw [hk]
        exact hones (3 * m + 3) (by omega)
      have hstep := recon_step_111_preserves_opp a (K + 3 * m + 2) t ih hu1 hu2 hu3
      have hk3 : (K + 3 * m + 2) + 3 = K + 3 * (m + 1) + 2 := by omega
      have hk4 : (K + 3 * m + 2) + 4 = K + 3 * (m + 1) + 3 := by omega
      rw [hk3, hk4] at hstep
      exact hstep

/-- **Universal `0 1^{3m + 1} 0` Black-Forcing Theorem (`m = 0` is `010`, `m = 1` is `011110`, etc.)**:
    For every `m : Nat`, if row `t + 1` has `0 1^{3m + 1} 0` starting at `K + 1`, then
    `recon a (K + 3 * m + 4) t = true` unconditionally. -/
theorem recon_force_black_of_0_ones3m1_0 (a : Nat → Bool) (K t m : Nat)
    (hw : HasZeroOnes3m1Zero a (t + 1) K m) :
    recon a (K + 3 * m + 4) t = true := by
  rcases hw with ⟨h0, hones, hlast⟩
  have hopp := recon_opp_after_01_and_3m_ones a K t h0 m hones
  have hstep := recon_two a (K + 3 * m + 2) t
  have hk2 : (K + 3 * m + 2) + 2 = K + 3 * m + 4 := by omega
  have hk1 : (K + 3 * m + 2) + 1 = K + 3 * m + 3 := by omega
  rw [hk2, hk1, hlast] at hstep
  rw [hstep]
  cases hA : recon a (K + 3 * m + 2) t <;> cases hB : recon a (K + 3 * m + 3) t <;> simp_all

/-! ## Section 6: Generic Full-State Reset Corollary from Any Black-Forcing Depth -/

/-- **Generic One-Step Reset Identity (`x_next = u XOR 1 = !u` whenever `x_curr = 1`)**:
    Whenever `recon a (k + 1) t = true`, the very next cell `recon a (k + 2) t` equals
    `!(recon a (k + 1) (t + 1))` unconditionally (independently of `recon a k t`). -/
theorem recon_next_eq_not_driver_of_black (a : Nat → Bool) (k t : Nat)
    (hblack : recon a (k + 1) t = true) :
    recon a (k + 2) t = !(recon a (k + 1) (t + 1)) := by
  have hstep := recon_two a k t
  rw [hblack] at hstep
  rw [hstep]
  cases recon a (k + 1) (t + 1) <;> cases recon a k t <;> rfl

/-- Composing `recon_force_black_of_0_ones3m1_0` with `recon_next_eq_not_driver_of_black` yields
    the all-`m` full-state reset theorem for `0 1^{3m + 1} 0 u`:
    appending driver bit `u = recon a (K + 3 * m + 4) (t + 1)` forces the lower pair at
    `(K + 3 * m + 4, K + 3 * m + 5)` to `(true, !u)`. -/
theorem recon_reset_pair_of_0_ones3m1_0 (a : Nat → Bool) (K t m : Nat)
    (hw : HasZeroOnes3m1Zero a (t + 1) K m) :
    recon a (K + 3 * m + 4) t = true ∧
    recon a (K + 3 * m + 5) t = !(recon a (K + 3 * m + 4) (t + 1)) := by
  have hblack := recon_force_black_of_0_ones3m1_0 a K t m hw
  have hblack' : recon a ((K + 3 * m + 3) + 1) t = true := by
    have hk : (K + 3 * m + 3) + 1 = K + 3 * m + 4 := by omega
    rw [hk]
    exact hblack
  have hnext := recon_next_eq_not_driver_of_black a (K + 3 * m + 3) t hblack'
  have hk2 : (K + 3 * m + 3) + 2 = K + 3 * m + 5 := by omega
  have hk1 : (K + 3 * m + 3) + 1 = K + 3 * m + 4 := by omega
  rw [hk2, hk1] at hnext
  exact ⟨hblack, hnext⟩

/-- Composing `recon_force_black_of_hasAltZeroFirst` with `recon_next_eq_not_driver_of_black` yields
    the all-height `h >= 1` full-state reset corollary at `(K + 4 * h, K + 4 * h + 1)`. -/
theorem recon_reset_pair_of_hasAltZeroFirst (a : Nat → Bool) (K t h : Nat)
    (hh : 1 ≤ h) (halt : HasAltZeroFirst a (t + h) K (3 * h)) :
    recon a (K + 4 * h) t = true ∧
    recon a (K + 4 * h + 1) t = !(recon a (K + 4 * h) (t + 1)) := by
  have hblack := recon_force_black_of_hasAltZeroFirst a K t h hh halt
  have hblack' : recon a ((K + 4 * h - 1) + 1) t = true := by
    have hk : (K + 4 * h - 1) + 1 = K + 4 * h := by omega
    rw [hk]
    exact hblack
  have hnext := recon_next_eq_not_driver_of_black a (K + 4 * h - 1) t hblack'
  have hk2 : (K + 4 * h - 1) + 2 = K + 4 * h + 1 := by omega
  have hk1 : (K + 4 * h - 1) + 1 = K + 4 * h := by omega
  rw [hk2, hk1] at hnext
  exact ⟨hblack, hnext⟩

/-! ## Section 7: The Complete 12-State Sideways Uncertainty Automaton -/

/-- Bit position (0..3) of a 2-bit pair `(x0, x1)` inside a 4-bit uncertainty mask `0..15`:
    `(false, false) ↦ 0` (mask 1), `(false, true) ↦ 1` (mask 2),
    `(true, false) ↦ 2` (mask 4), `(true, true) ↦ 3` (mask 8). -/
def pairBitIndex : Bool × Bool → Nat
  | (false, false) => 0
  | (false, true)  => 1
  | (true, false)  => 2
  | (true, true)   => 3

/-- Membership of a 2-bit pair `p` in a 4-bit uncertainty mask `m`. -/
def inMask (m : Nat) (p : Bool × Bool) : Bool :=
  ((m >>> pairBitIndex p) &&& 1) == 1

/-- Exact set-image transition of a 4-bit uncertainty mask `m` under driver bit `u`. -/
def stepMask (m : Nat) (u : Bool) : Nat :=
  let b00 := if inMask m (false, false) then (1 <<< pairBitIndex (step (false, false) u)) else 0
  let b01 := if inMask m (false, true)  then (1 <<< pairBitIndex (step (false, true) u))  else 0
  let b10 := if inMask m (true, false)  then (1 <<< pairBitIndex (step (true, false) u))  else 0
  let b11 := if inMask m (true, true)   then (1 <<< pairBitIndex (step (true, true) u))   else 0
  b00 ||| b01 ||| b10 ||| b11

/-- Multi-step uncertainty automaton transition over a driver word `us : List Bool`. -/
def runMask : Nat → List Bool → Nat
  | m, [] => m
  | m, u :: us => runMask (stepMask m u) us

/-- A non-empty mask forces the final bit `p.2 = true` iff it contains neither `(false, false)`
    nor `(true, false)` (which on `reachableMasks12` holds iff `m ∈ {10, 8, 2}`). -/
def maskForcesBlack (m : Nat) : Bool :=
  !(inMask m (false, false)) && !(inMask m (true, false))

/-- A mask represents a complete full-state reset iff it is a singleton (`1`, `2`, `4`, or `8`). -/
def maskIsFullReset (m : Nat) : Bool :=
  m == 1 || m == 2 || m == 4 || m == 8

/-- The 12 reachable uncertainty masks from `sideways_driver_image_automaton_states.csv`,
    paired with `(mask, shortest_driver_word, full_reset, forces_final_black)`. -/
def reachableAutomatonStates12 : List (Nat × List Bool × Bool × Bool) :=
  [ (15, [],                               false, false),
    (11, [false],                          false, false),
    (7,  [true],                           false, false),
    (9,  [false, false],                   false, false),
    (6,  [false, true],                    false, false),
    (10, [false, true, false],             false, true),
    (5,  [false, true, true],              false, false),
    (8,  [false, true, false, false],      true,  true),
    (4,  [false, true, false, true],       true,  false),
    (3,  [false, true, true, false],       false, false),
    (2,  [false, true, false, true, false], true, true),
    (1,  [false, true, false, true, true],  true, false) ]

/-- The 24 transitions `(mask, driver, next_mask)` from `sideways_driver_image_automaton_edges.csv`. -/
def reachableAutomatonEdges24 : List (Nat × Bool × Nat) :=
  [ (15, false, 11), (15, true, 7),
    (11, false, 9),  (11, true, 6),
    (7,  false, 11), (7,  true, 7),
    (9,  false, 9),  (9,  true, 6),
    (6,  false, 10), (6,  true, 5),
    (10, false, 8),  (10, true, 4),
    (5,  false, 3),  (5,  true, 3),
    (8,  false, 8),  (8,  true, 4),
    (4,  false, 2),  (4,  true, 1),
    (3,  false, 9),  (3,  true, 6),
    (2,  false, 8),  (2,  true, 4),
    (1,  false, 1),  (1,  true, 2) ]

def reachableMasks12 : List Nat :=
  [15, 11, 7, 9, 6, 10, 5, 8, 4, 3, 2, 1]

/-- **Certified 12-State & 24-Edge Uncertainty Automaton Table (`0 axioms`)**:
    1. Every entry `(m, w, reset, black)` in `reachableAutomatonStates12` satisfies
       `runMask 15 w = m`, `maskIsFullReset m = reset`, and `maskForcesBlack m = black`.
    2. Every edge `(m, u, m')` in `reachableAutomatonEdges24` satisfies `stepMask m u = m'`.
    3. `reachableMasks12` is closed under `stepMask · false` and `stepMask · true`. -/
theorem certified_uncertainty_automaton_12_states_24_edges :
    (reachableAutomatonStates12.all (fun (m, w, r, b) =>
      runMask 15 w == m && maskIsFullReset m == r && maskForcesBlack m == b)) = true ∧
    (reachableAutomatonEdges24.all (fun (m, u, m') =>
      stepMask m u == m')) = true ∧
    (reachableMasks12.all (fun m =>
      reachableMasks12.contains (stepMask m false) &&
      reachableMasks12.contains (stepMask m true))) = true := by
  decide

/-- Single-step image soundness of `stepMask` for all 4-bit masks `m`:
    since `inMask m p` only depends on bits `0..3` of `m`, for any `m : Nat`, `p : Bool × Bool`,
    and `u : Bool`, if `inMask m p = true` then `inMask (stepMask m u) (step p u) = true`. -/
theorem inMask_stepMask_of_inMask (m : Nat) (p : Bool × Bool) (u : Bool)
    (hp : inMask m p = true) :
    inMask (stepMask m u) (step p u) = true := by
  rcases p with ⟨b0, b1⟩
  cases b0 <;> cases b1 <;> cases u <;>
    revert hp <;>
    generalize h00 : inMask m (false, false) = i00 <;>
    generalize h01 : inMask m (false, true)  = i01 <;>
    generalize h10 : inMask m (true, false)  = i10 <;>
    generalize h11 : inMask m (true, true)   = i11 <;>
    unfold stepMask <;>
    rw [h00, h01, h10, h11] <;>
    cases i00 <;> cases i01 <;> cases i10 <;> cases i11 <;>
    decide

/-- **All-Length Uncertainty Automaton Soundness (`0 sorryAx`, `0 Classical.choice`)**:
    For every driver word `us : List Bool`, mask `m : Nat`, and initial pair `p : Bool × Bool`,
    if `inMask m p = true`, then `inMask (runMask m us) (run p us) = true`. -/
theorem inMask_runMask_of_inMask :
    ∀ (us : List Bool) (m : Nat) (p : Bool × Bool),
      inMask m p = true →
      inMask (runMask m us) (run p us) = true
  | [], _, _, hp => hp
  | u :: us, m, p, hp =>
      inMask_runMask_of_inMask us (stepMask m u) (step p u) (inMask_stepMask_of_inMask m p u hp)

/-- Starting from full uncertainty `m = 15`, `run p us` is always in `runMask 15 us`. -/
theorem inMask_runMask_15 (us : List Bool) (p : Bool × Bool) :
    inMask (runMask 15 us) (run p us) = true := by
  have hp15 : inMask 15 p = true := by
    rcases p with ⟨b0, b1⟩
    cases b0 <;> cases b1 <;> rfl
  exact inMask_runMask_of_inMask us 15 p hp15

/-- For any `m` and `p`, if `maskForcesBlack m = true` and `inMask m p = true`, then `p.2 = true`. -/
theorem snd_eq_true_of_maskForcesBlack (m : Nat) (p : Bool × Bool)
    (hblack : maskForcesBlack m = true) (hin : inMask m p = true) :
    p.2 = true := by
  rcases p with ⟨b0, b1⟩
  cases b0 <;> cases b1
  · unfold maskForcesBlack at hblack
    rw [hin] at hblack
    simp at hblack
  · rfl
  · unfold maskForcesBlack at hblack
    rw [hin] at hblack
    simp at hblack
  · rfl

/-- **Universal Recognizer Theorem on `run`**:
    For any finite driver word `us : List Bool`, if `maskForcesBlack (runMask 15 us) = true`,
    then `(run p us).2 = true` for all 4 initial pairs `p : Bool × Bool`. -/
theorem run_forces_black_of_runMask (us : List Bool)
    (hmask : maskForcesBlack (runMask 15 us) = true) (p : Bool × Bool) :
    (run p us).2 = true :=
  snd_eq_true_of_maskForcesBlack (runMask 15 us) (run p us) hmask (inMask_runMask_15 us p)

/-- Extract the driver word `[recon a (K + 1) r, ..., recon a (K + L) r]` of length `L` from row `r`. -/
def extractDriverWord (a : Nat → Bool) (r : Nat) : Nat → Nat → List Bool
  | _, 0 => []
  | K, L + 1 => recon a (K + 1) r :: extractDriverWord a r (K + 1) L

/-- Running `run` from `reconPair a K t` along `extractDriverWord a (t + 1) K L` produces
    `reconPair a (K + L) t`. -/
theorem run_reconPair_extractDriverWord (a : Nat → Bool) (t : Nat) :
    ∀ (L K : Nat),
      run (reconPair a K t) (extractDriverWord a (t + 1) K L) = reconPair a (K + L) t
  | 0, K => by simp [extractDriverWord, run]
  | L + 1, K => by
      unfold extractDriverWord run
      rw [step_reconPair a K t, run_reconPair_extractDriverWord a t L (K + 1)]
      have hk : K + 1 + L = K + (L + 1) := by omega
      rw [hk]

/-- **Universal 12-State Automaton Black-Forcing Theorem on `Rule30ZeroBoundary.recon`**:
    For ANY depth `K`, row `t`, and word length `L`, if running the 12-state uncertainty automaton
    `runMask 15` on `extractDriverWord a (t + 1) K L` reaches a black-forcing mask (`10`, `8`, or `2`),
    then `recon a (K + L + 1) t = true` unconditionally! -/
theorem recon_force_black_of_runMask (a : Nat → Bool) (K t L : Nat)
    (hmask : maskForcesBlack (runMask 15 (extractDriverWord a (t + 1) K L)) = true) :
    recon a (K + L + 1) t = true := by
  have hrun := run_forces_black_of_runMask (extractDriverWord a (t + 1) K L) hmask (reconPair a K t)
  rw [run_reconPair_extractDriverWord a t L K] at hrun
  exact hrun

/-- A mask `m` forces the exact 2-bit pair `target` iff none of the other 3 pairs is in `m`
    (which holds on `reachableMasks12` for `(8, (true, true))`, `(4, (true, false))`,
    `(2, (false, true))`, and `(1, (false, false))`). -/
def maskForcesPair (m : Nat) (target : Bool × Bool) : Bool :=
  ((target == (false, false)) || !(inMask m (false, false))) &&
  ((target == (false, true))  || !(inMask m (false, true)))  &&
  ((target == (true, false))  || !(inMask m (true, false)))  &&
  ((target == (true, true))   || !(inMask m (true, true)))

theorem eq_of_maskForcesPair (m : Nat) (p target : Bool × Bool)
    (hforce : maskForcesPair m target = true) (hin : inMask m p = true) :
    p = target := by
  rcases p with ⟨b0, b1⟩
  rcases target with ⟨t0, t1⟩
  unfold maskForcesPair at hforce
  cases b0 <;> cases b1 <;> cases t0 <;> cases t1 <;>
    first
    | rfl
    | (rw [hin] at hforce; simp at hforce)

theorem run_eq_of_runMask (us : List Bool) (target : Bool × Bool)
    (hmask : maskForcesPair (runMask 15 us) target = true) (p : Bool × Bool) :
    run p us = target :=
  eq_of_maskForcesPair (runMask 15 us) (run p us) target hmask (inMask_runMask_15 us p)

/-- **Universal 12-State Automaton Full-State Reset Theorem on `Rule30ZeroBoundary.recon`**:
    For ANY depth `K`, row `t`, and word length `L`, if `runMask 15` on
    `extractDriverWord a (t + 1) K L` reaches a singleton mask (`8 ↦ (true, true)`,
    `4 ↦ (true, false)`, `2 ↦ (false, true)`, `1 ↦ (false, false)`), then
    `reconPair a (K + L) t = target` unconditionally! -/
theorem reconPair_eq_of_runMask (a : Nat → Bool) (K t L : Nat) (target : Bool × Bool)
    (hmask : maskForcesPair (runMask 15 (extractDriverWord a (t + 1) K L)) target = true) :
    reconPair a (K + L) t = target := by
  have hrun := run_eq_of_runMask (extractDriverWord a (t + 1) K L) target hmask (reconPair a K t)
  rw [run_reconPair_extractDriverWord a t L K] at hrun
  exact hrun

/-! ## Section 7b: Short WS1-to-WS2 Synchronization Interface (`recon_sync_of_runMask_fullReset`) -/

/-- If two reconstructions `a` and `b` agree on row `r` at depths `K + 1 .. K + L`,
    then their extracted driver words of length `L` at `(r, K)` are identical. -/
theorem extractDriverWord_congr (a b : Nat → Bool) (r : Nat) :
    ∀ (L K : Nat),
      (∀ j : Nat, j < L → recon a (K + 1 + j) r = recon b (K + 1 + j) r) →
      extractDriverWord a r K L = extractDriverWord b r K L
  | 0, _, _ => rfl
  | L + 1, K, h => by
      unfold extractDriverWord
      have h0 : recon a (K + 1) r = recon b (K + 1) r := by
        simpa using h 0 (by omega)
      have htail := extractDriverWord_congr a b r L (K + 1) (fun j hj => by
        have hj1 := h (j + 1) (by omega)
        rwa [show K + 1 + (j + 1) = (K + 1) + 1 + j by omega] at hj1)
      rw [h0, htail]

/-- **Short Interface Theorem (`recon_sync_of_runMask_fullReset`)**:
    If `recon a` and `recon b` read the same length-`L` upper driver word on row `t + 1`
    at depths `K + 1 .. K + L` and that word reaches a singleton mask `target` in the
    12-state uncertainty automaton (`maskForcesPair (runMask 15 ...) target = true`),
    then both lower-row endpoint pairs at `(K + L, K + L + 1)` are equal to `target`
    and therefore agree with each other.
    (Note: this synchronizes the endpoint `(K + L, K + L + 1)`; continued agreement at
    larger depths requires continued upper-row agreement.) -/
theorem recon_sync_of_runMask_fullReset (a b : Nat → Bool) (K t L : Nat) (target : Bool × Bool)
    (hagree : ∀ j : Nat, j < L → recon a (K + 1 + j) (t + 1) = recon b (K + 1 + j) (t + 1))
    (hmask : maskForcesPair (runMask 15 (extractDriverWord b (t + 1) K L)) target = true) :
    recon a (K + L) t = recon b (K + L) t ∧
    recon a (K + L + 1) t = recon b (K + L + 1) t := by
  have hword : extractDriverWord a (t + 1) K L = extractDriverWord b (t + 1) K L :=
    extractDriverWord_congr a b (t + 1) L K hagree
  have ha : reconPair a (K + L) t = target := by
    apply reconPair_eq_of_runMask a K t L target
    rwa [hword]
  have hb : reconPair b (K + L) t = target :=
    reconPair_eq_of_runMask b K t L target hmask
  have hab : reconPair a (K + L) t = reconPair b (K + L) t := ha.trans hb.symm
  exact ⟨congrArg Prod.fst hab, congrArg Prod.snd hab⟩

/-! ## Section 8: Zero-Output Rigidity & Window Black-Forcing on `Rule30ZeroBoundary.recon`

What property of the upper driver `recon a · (t + 1)` prevents all sufficiently late
lower outputs `recon a · t` from being zero?
We formalize the exact hierarchy of local zero-blocking conditions and the complete
characterization of zero-output continuations:

1. **1-Bit Driver `1` vs 3-Cell Lower Window (`recon_upper_false_of_three_false`, `recon_three_window_black_of_upper_true`)**:
   Three consecutive white cells on row `t` at `(K, K + 1, K + 2)` force the upper driver bit
   `recon a (K + 1) (t + 1) = false`. Contrapositively, every single `true` at
   `recon a (K + 1) (t + 1)` forces at least one black cell in `{K, K + 1, K + 2}` on row `t`,
   so `¬ FinSupp (fun k => recon a k (t + 1)) → ¬ FinSupp (fun k => recon a k t)`.
2. **Even Masks `{6, 10, 8, 4, 2}` (`inMask m (false, false) = false`) vs 2-Cell Endpoint Window (`recon_pair_nonzero_of_runMask`)**:
   Whenever `inMask (runMask 15 w) (false, false) = false` (starting at length 2 with `w = 01`,
   `mask = 6 = {01, 10}`), `(recon a (K + L) t || recon a (K + L + 1) t) = true` for all 4
   initial states at `(K, K + 1)`.
3. **Exact 3-Output Zero Rigidity (`recon_zero_output_three_iff` & `recon_three_output_black_of_five_words`)**:
   For the three generated outputs at `(K + 2, K + 3, K + 4)` on row `t` to be `(false, false, false)`,
   the 3-bit upper driver word `(u₁, u₂, u₃)` at `(K + 1, K + 2, K + 3)` is uniquely pinned by the
   initial pair `(x, y) = (recon a K t, recon a (K + 1) t)` to `(x || y, y, false) ∈ {000, 100, 110}`
   (and the lower state at `(K + 3, K + 4)` is then pinned to `(false, false)`).
   Consequently, the 5 remaining 3-bit driver words `{001, 010, 011, 101, 111}` (characterized by
   `u₃ = true || (!u₁ && u₂) = true`) universally force at least one black cell among the three
   generated outputs `{K + 2, K + 3, K + 4}` across all 4 initial states `(x, y)`! -/

/-- Three consecutive `false` cells on row `t` at `(K, K + 1, K + 2)` force the upper driver bit
    `recon a (K + 1) (t + 1)` to be `false`. -/
theorem recon_upper_false_of_three_false (a : Nat → Bool) (K t : Nat)
    (h0 : recon a K t = false)
    (h1 : recon a (K + 1) t = false)
    (h2 : recon a (K + 2) t = false) :
    recon a (K + 1) (t + 1) = false := by
  have hstep := recon_two a K t
  rw [h0, h1, h2] at hstep
  revert hstep
  cases recon a (K + 1) (t + 1) <;> decide

/-- Contrapositive of `recon_upper_false_of_three_false`: every `true` bit on row `t + 1` at
    `K + 1` forces at least one of the three cells `(K, K + 1, K + 2)` on row `t` to be `true`. -/
theorem recon_three_window_black_of_upper_true (a : Nat → Bool) (K t : Nat)
    (hup : recon a (K + 1) (t + 1) = true) :
    (recon a K t || recon a (K + 1) t || recon a (K + 2) t) = true := by
  have hstep := recon_two a K t
  rw [hup] at hstep
  revert hstep
  cases recon a K t <;> cases recon a (K + 1) t <;> cases recon a (K + 2) t <;> decide

/-- Upward non-finite-support transfer: if the upper driver row `t + 1` has infinitely many
    black cells (`¬ FinSupp`), then the lower row `t` also has infinitely many black cells. -/
theorem not_finSupp_lower_of_not_finSupp_upper (a : Nat → Bool) (t : Nat)
    (hup : ¬ FinSupp (fun k => recon a k (t + 1))) :
    ¬ FinSupp (fun k => recon a k t) := by
  rintro ⟨W, hW⟩
  apply hup
  refine ⟨W + 1, fun k hk => ?_⟩
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  exact recon_upper_false_of_three_false a K t
    (hW K (by omega)) (hW (K + 1) (by omega)) (hW (K + 2) (by omega))

/-- If `(false, false)` is excluded from mask `m` (`inMask m (false, false) = false`, which holds
    for the 5 even masks `6, 10, 8, 4, 2`), then every pair `p` in `m` has `p.1 || p.2 = true`. -/
theorem or_eq_true_of_not_inMask_false_false (m : Nat) (p : Bool × Bool)
    (hnot00 : inMask m (false, false) = false) (hin : inMask m p = true) :
    (p.1 || p.2) = true := by
  rcases p with ⟨b0, b1⟩
  cases b0 <;> cases b1
  · rw [hnot00] at hin
    contradiction
  · rfl
  · rfl
  · rfl

/-- Universal 2-cell endpoint nonzero theorem on `Rule30ZeroBoundary.recon`:
    Whenever `inMask (runMask 15 (extractDriverWord a (t + 1) K L)) (false, false) = false`
    (for example after the 2-bit driver word `01`, where `runMask 15 [false, true] = 6`),
    at least one of `recon a (K + L) t` or `recon a (K + L + 1) t` is `true`. -/
theorem recon_pair_nonzero_of_runMask (a : Nat → Bool) (K t L : Nat)
    (hnot00 : inMask (runMask 15 (extractDriverWord a (t + 1) K L)) (false, false) = false) :
    (recon a (K + L) t || recon a (K + L + 1) t) = true := by
  have hin := inMask_runMask_15 (extractDriverWord a (t + 1) K L) (reconPair a K t)
  rw [run_reconPair_extractDriverWord a t L K] at hin
  exact or_eq_true_of_not_inMask_false_false
    (runMask 15 (extractDriverWord a (t + 1) K L)) (reconPair a (K + L) t) hnot00 hin

/-- **Exact 3-Output Zero Rigidity Theorem (`recon_zero_output_three_iff`)**:
    For any initial state `(recon a K t, recon a (K + 1) t)` on row `t`, the next three
    generated cells `(recon a (K + 2) t, recon a (K + 3) t, recon a (K + 4) t)` are all `false`
    if and only if the 3-bit upper driver word at `(K + 1, K + 2, K + 3)` on row `t + 1` is
    uniquely given by:
    - `recon a (K + 1) (t + 1) = (recon a K t || recon a (K + 1) t)`
    - `recon a (K + 2) (t + 1) = recon a (K + 1) t`
    - `recon a (K + 3) (t + 1) = false`. -/
theorem recon_zero_output_three_iff (a : Nat → Bool) (K t : Nat) :
    (recon a (K + 2) t = false ∧ recon a (K + 3) t = false ∧ recon a (K + 4) t = false) ↔
    (recon a (K + 1) (t + 1) = (recon a K t || recon a (K + 1) t) ∧
     recon a (K + 2) (t + 1) = recon a (K + 1) t ∧
     recon a (K + 3) (t + 1) = false) := by
  have h2 : recon a (K + 2) t =
      xor (recon a (K + 1) (t + 1)) (recon a (K + 1) t || recon a K t) :=
    recon_two a K t
  have h3 : recon a (K + 3) t =
      xor (recon a (K + 2) (t + 1)) (recon a (K + 2) t || recon a (K + 1) t) := by
    simpa [Nat.add_assoc] using recon_two a (K + 1) t
  have h4 : recon a (K + 4) t =
      xor (recon a (K + 3) (t + 1)) (recon a (K + 3) t || recon a (K + 2) t) := by
    simpa [Nat.add_assoc] using recon_two a (K + 2) t
  rw [h4, h3, h2]
  generalize recon a K t = x0
  generalize recon a (K + 1) t = x1
  generalize recon a (K + 1) (t + 1) = u1
  generalize recon a (K + 2) (t + 1) = u2
  generalize recon a (K + 3) (t + 1) = u3
  cases x0 <;> cases x1 <;> cases u1 <;> cases u2 <;> cases u3 <;> decide

/-- **Universal 3-Output Window Black-Forcing Theorem (`recon_three_output_black_of_five_words`)**:
    Among all 8 three-bit upper driver words `(u₁, u₂, u₃)` at `(K + 1, K + 2, K + 3)` on row `t + 1`,
    only `{000, 100, 110}` can ever produce three white outputs `(false, false, false)` at
    `(K + 2, K + 3, K + 4)`. The remaining 5 three-bit words `{001, 010, 011, 101, 111}`
    (i.e. whenever `u₃ = true` or `(u₁ = false ∧ u₂ = true)`) universally force at least one
    black cell among `{recon a (K + 2) t, recon a (K + 3) t, recon a (K + 4) t}` for all 4
    initial states `(recon a K t, recon a (K + 1) t)`. -/
theorem recon_three_output_black_of_five_words (a : Nat → Bool) (K t : Nat)
    (hfive : (recon a (K + 3) (t + 1) || (!recon a (K + 1) (t + 1) && recon a (K + 2) (t + 1))) = true) :
    (recon a (K + 2) t || recon a (K + 3) t || recon a (K + 4) t) = true := by
  have h2 : recon a (K + 2) t =
      xor (recon a (K + 1) (t + 1)) (recon a (K + 1) t || recon a K t) :=
    recon_two a K t
  have h3 : recon a (K + 3) t =
      xor (recon a (K + 2) (t + 1)) (recon a (K + 2) t || recon a (K + 1) t) := by
    simpa [Nat.add_assoc] using recon_two a (K + 1) t
  have h4 : recon a (K + 4) t =
      xor (recon a (K + 3) (t + 1)) (recon a (K + 3) t || recon a (K + 2) t) := by
    simpa [Nat.add_assoc] using recon_two a (K + 2) t
  rw [h4, h3, h2]
  revert hfive
  generalize recon a K t = x0
  generalize recon a (K + 1) t = x1
  generalize recon a (K + 1) (t + 1) = u1
  generalize recon a (K + 2) (t + 1) = u2
  generalize recon a (K + 3) (t + 1) = u3
  cases x0 <;> cases x1 <;> cases u1 <;> cases u2 <;> cases u3 <;> decide

/-! ## Section 9: Zero-Tail Interface Lemmas (short corollaries, not new mechanisms)

These restate forward finite-support propagation (`Rule30ZeroBoundary.zrow_fin`, `zrow_edge`)
in the row-indexed `recon` coordinates, starting from an arbitrary row `t` and onset `K0`.

* `recon_zero_tail_iff`: row `t` is white on `[K0, ∞)` **iff** the lower pair at `(K0, K0 + 1)` is
  `(false, false)` **and** the upper driver row `t + 1` is white on `[K0 + 1, ∞)`.
  So an upper zero tail is necessary but not sufficient for a lower zero tail: the lower pair must
  also have reached `00` (an upper zero driver keeps `11 ↦ 11`, i.e. a permanently black lower row).
* `recon_upper_zero_cone_of_lower_zero_tail`: iterating the `→` direction, a zero tail of row `t`
  from `K0` gives a zero tail of row `t + h` from `K0 + h`. -/

/-- Exact two-sided characterization of a zero tail on row `t` from depth `K0`. -/
theorem recon_zero_tail_iff (a : Nat → Bool) (t K0 : Nat) :
    (∀ k, K0 ≤ k → recon a k t = false) ↔
    (recon a K0 t = false ∧ recon a (K0 + 1) t = false ∧
      ∀ k, K0 + 1 ≤ k → recon a k (t + 1) = false) := by
  constructor
  · intro h
    refine ⟨h K0 (Nat.le_refl _), h (K0 + 1) (by omega), fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact recon_upper_false_of_three_false a j t
      (h j (by omega)) (h (j + 1) (by omega)) (h (j + 2) (by omega))
  · rintro ⟨h0, h1, hup⟩
    have key : ∀ n, recon a (K0 + n) t = false ∧ recon a (K0 + n + 1) t = false := by
      intro n
      induction n with
      | zero => exact ⟨by simpa using h0, by simpa using h1⟩
      | succ n ih =>
        refine ⟨by rw [show K0 + (n + 1) = K0 + n + 1 by omega]; exact ih.2, ?_⟩
        have hs := recon_two a (K0 + n) t
        rw [show K0 + n + 2 = K0 + (n + 1) + 1 by omega] at hs
        rw [hs, hup (K0 + n + 1) (by omega), ih.1, ih.2]
        all_goals rfl
    intro k hk
    have := (key (k - K0)).1
    rwa [show K0 + (k - K0) = k by omega] at this

/-- **Iterated upward zero-transfer (zero cone)**: if row `t` is white on `[K0, ∞)`, then for every
    `h`, row `t + h` is white on `[K0 + h, ∞)`. The bound is attained whenever the last black cell of
    row `t` is at depth `K0 - 1 ≥ 1` (`Rule30ZeroBoundary.zrow_edge`). -/
theorem recon_upper_zero_cone_of_lower_zero_tail (a : Nat → Bool) (t K0 : Nat)
    (h0 : ∀ k, K0 ≤ k → recon a k t = false) :
    ∀ h k, K0 + h ≤ k → recon a k (t + h) = false
  | 0, k, hk => by simpa using h0 k (by omega)
  | h + 1, k, hk => by
      have ih := recon_upper_zero_cone_of_lower_zero_tail a t K0 h0 h
      have hup := ((recon_zero_tail_iff a (t + h) (K0 + h)).1 ih).2.2
      rw [show t + (h + 1) = t + h + 1 by omega]
      exact hup k (by omega)

/-- **Growing-Cone Zero-Boundary Pair Lemma** (corollary of `recon_upper_zero_cone_of_lower_zero_tail`):
    If the bottom row `t = 0` (`lam a`) vanishes on `[K0, ∞)`, then at every height `h`, the
    pair at depth `h + K0` (`(h + K0, h + K0 + 1)`) on row `h` is pinned to `(false, false)`.
    Note on coordinates: the driver boundary of `recon` is vertical at depth `k = 1`
    (`recon a 0 h = false`, `recon a 1 h = a h`), NOT on the diagonal `k = h`
    (see `recon_diag_two` and `recon_diag_false` below). Thus the active cone between
    depth `k = 1` and the zero cone `k = h + K0` has linearly growing width `h + K0 - 1`
    (`Rule30ZeroBoundary.zrow_edge`), which is why `FinSupp (Psi R)` forces `¬ EventuallyPeriodic (u R)`
    (`Rule30ZeroBoundary.free_not_eventuallyPeriodic`). -/
theorem recon_strip_zero_boundary_of_zero_tail (a : Nat → Bool) (K0 : Nat)
    (h0 : ∀ k, K0 ≤ k → recon a k 0 = false) (h : Nat) :
    reconPair a (h + K0) h = (false, false) := by
  have hcone := recon_upper_zero_cone_of_lower_zero_tail a 0 K0 h0 h
  have h1 : recon a (h + K0) h = false := by
    simpa using hcone (h + K0) (by omega)
  have h2 : recon a (h + K0 + 1) h = false := by
    simpa using hcone (h + K0 + 1) (by omega)
  exact Prod.ext h1 h2

/-- At depth `k = 2` and time `t = 2`, `recon a 2 2 = xor (a 3) (a 2)` (the input boundary is at
    depth `k = 1`, `recon a 1 t = a t`, not on the diagonal `k = t`). -/
theorem recon_diag_two (a : Nat → Bool) :
    recon a 2 2 = xor (a 3) (a 2) := by
  simp [recon]

/-- Explicit refutation of the false diagonal identity `recon a k k = a k` at `k = 2`. -/
theorem recon_diag_false : ∃ a : Nat → Bool, recon a 2 2 ≠ a 2 := by
  refine ⟨fun _ => true, ?_⟩
  decide

/-- **Direct `Psi R` Contrapositive of the Upward Zero Cone**:
    If at any height `h` and depth `k ≥ K0 + h` the right-driven sideways array has
    `recon (alt (fun s => !u R s)) k h = true`, then `Psi R` cannot vanish on `[K0, ∞)`. -/
theorem Psi_not_zero_from_of_upper_cone_witness (R : Nat → Bool) (K0 h k : Nat)
    (hk : K0 + h ≤ k)
    (hwit : recon (alt (fun s => !u R s)) k h = true) :
    ¬ (∀ m, K0 ≤ m → Psi R m = false) := by
  intro hzero
  have hcone := recon_upper_zero_cone_of_lower_zero_tail (alt (fun s => !u R s)) 0 K0 hzero h k hk
  have hfalse : recon (alt (fun s => !u R s)) k h = false := by
    simpa using hcone
  rw [hfalse] at hwit
  exact Bool.noConfusion hwit

#print axioms force_black_010
#print axioms reset_0100
#print axioms reset_0101
#print axioms step_reconPair
#print axioms recon_force_black_of_010
#print axioms recon_reset_of_0100
#print axioms recon_reset_of_0101
#print axioms recon_sync4_of_010x
#print axioms Theta_eq_true_of_hasRow1Reset010
#print axioms Psi_eq_true_of_hasRow1Reset010
#print axioms not_finSupp_Psi_of_unbounded_row1_010
#print axioms recon_two_row_force_black_of_010101
#print axioms recon_alt_pair_of_hasAltZeroFirst
#print axioms hasAltZeroFirst_step
#print axioms recon_force_black_of_hasAltZeroFirst
#print axioms Theta_eq_true_of_hasAltZeroFirst
#print axioms Psi_eq_true_of_hasAltZeroFirst
#print axioms not_finSupp_Psi_of_unbounded_multirow_alt_cascade
#print axioms recon_force_black_of_0_ones3m1_0
#print axioms recon_next_eq_not_driver_of_black
#print axioms recon_reset_pair_of_0_ones3m1_0
#print axioms recon_reset_pair_of_hasAltZeroFirst
#print axioms certified_uncertainty_automaton_12_states_24_edges
#print axioms inMask_stepMask_of_inMask
#print axioms inMask_runMask_of_inMask
#print axioms run_forces_black_of_runMask
#print axioms recon_force_black_of_runMask
#print axioms reconPair_eq_of_runMask
#print axioms recon_sync_of_runMask_fullReset
#print axioms recon_upper_false_of_three_false
#print axioms recon_three_window_black_of_upper_true
#print axioms not_finSupp_lower_of_not_finSupp_upper
#print axioms recon_pair_nonzero_of_runMask
#print axioms recon_zero_output_three_iff
#print axioms recon_three_output_black_of_five_words
#print axioms recon_zero_tail_iff
#print axioms recon_upper_zero_cone_of_lower_zero_tail
#print axioms recon_strip_zero_boundary_of_zero_tail
#print axioms recon_diag_two
#print axioms recon_diag_false
#print axioms Psi_not_zero_from_of_upper_cone_witness

end Ruliology.SidewaysResetWords
