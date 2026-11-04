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

end Ruliology.SidewaysResetWords
