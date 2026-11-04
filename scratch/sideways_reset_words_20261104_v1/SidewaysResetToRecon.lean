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

end Ruliology.SidewaysResetWords
