import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Kernel-Checked 3A Certificates for Periodic `{3, 5}`-Gap Drivers

This file proves, with zero `sorry`, zero `native_decide`, and zero custom axioms,
that representative purely periodic `{3, 5}`-gap-law drivers `d = alt (!v)` satisfy
**3A** (`∀ N : Nat, ∃ K ≥ N, Occurs010Row1 d K`) and consequently `¬ FinSupp (Theta (fun s => !v s))`:

- `word_3_cert` (`w = [3]`, `L = 3`, `P = 6`, `mu = 1`, `lam = 84`, witness `k0 = 4`)
- `word_5_cert` (`w = [5]`, `L = 5`, `P = 10`, `mu = 1`, `lam = 155`, witness `k0 = 4`)
- `word_3_5_cert` (`w = [3, 5]`, `L = 8`, `P = 16`, `mu = 39`, `lam = 325`, witness `k0 = 40`)

Each proof uses an exact `P`-bit cyclic state-machine model `cycIter` proved sound against
`Rule30ZeroBoundary.recon` (`cycIter_sound`), plus finite kernel `decide` checks of the cycle
equation `cycIter P dBits (mu + lam) = cycIter P dBits mu` and an in-cycle `010` at depth `k0`.
-/

namespace APeriodicExact
namespace Periodic3ACertificate

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-- Row-1 (`t = 1`) occurrence of `010` at depths `K + 1, K + 2, K + 3`. -/
def Occurs010Row1 (a : Nat → Bool) (K : Nat) : Prop :=
  recon a (K + 1) 1 = false ∧
  recon a (K + 2) 1 = true ∧
  recon a (K + 3) 1 = false

/-- Target **3A**: row-1 `010` occurs at arbitrarily large depths. -/
def Satisfies3A (a : Nat → Bool) : Prop :=
  ∀ N : Nat, ∃ K : Nat, N ≤ K ∧ Occurs010Row1 a K

/-- The `{3, 5}`-gap law on `v`: `v 0 = true` and every black cell is followed by a black cell
    at distance `3` or `5` (with intermediate cells white). -/
def GapLaw35 (v : Nat → Bool) : Prop :=
  v 0 = true ∧
  ∀ s : Nat, v s = true →
    (v (s + 1) = false ∧ v (s + 2) = false ∧ v (s + 3) = true) ∨
    (v (s + 1) = false ∧ v (s + 2) = false ∧ v (s + 3) = false ∧
     v (s + 4) = false ∧ v (s + 5) = true)

/-- Packed `L`-periodic `v` sequence. -/
def perV (L vBits : Nat) (s : Nat) : Bool :=
  vBits.testBit (s % L)

/-- Packed `P`-periodic driver sequence `d`. -/
def perDriver (P dBits : Nat) (t : Nat) : Bool :=
  dBits.testBit (t % P)

/-- One cyclic step on `P`-bit packed vectors `(W_k, W_{k+1})`. -/
def cycStep (P : Nat) (st : Nat × Nat) : Nat × Nat :=
  let a := st.1
  let b := st.2
  let rotb := (b >>> 1) ||| (if b.testBit 0 then 2 ^ (P - 1) else 0)
  (b, rotb ^^^ (b ||| a))

/-- `k`-step iteration from `(W_0, W_1) = (0, dBits % 2^P)`. -/
def cycIter (P dBits : Nat) : Nat → Nat × Nat
  | 0 => (0, dBits % 2 ^ P)
  | k + 1 => cycStep P (cycIter P dBits k)

private theorem cycStep_bound (P : Nat) (hP : 1 ≤ P) (a b : Nat)
    (ha : ∀ j : Nat, P ≤ j → a.testBit j = false)
    (hb : ∀ j : Nat, P ≤ j → b.testBit j = false) :
    ∀ j : Nat, P ≤ j → (cycStep P (a, b)).2.testBit j = false := by
  intro j hj
  simp only [cycStep, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
  have h1 : b.testBit (1 + j) = false := hb (1 + j) (by omega)
  have h2 : (if b.testBit 0 then 2 ^ (P - 1) else 0).testBit j = false := by
    cases h0 : b.testBit 0
    · simp
    · simp only [ite_true]; rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
  have h3 : b.testBit j = false := hb j hj
  have h4 : a.testBit j = false := ha j hj
  rw [h1, h2, h3, h4]
  rfl

private theorem cycStep_testBit_lt (P : Nat) (hP : 1 ≤ P) (a b : Nat)
    (hb : ∀ j : Nat, P ≤ j → b.testBit j = false)
    (j : Nat) (hj : j < P) :
    (cycStep P (a, b)).2.testBit j =
      xor (b.testBit ((j + 1) % P)) (b.testBit j || a.testBit j) := by
  simp only [cycStep, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
  have hrot : (b.testBit (1 + j) || (if b.testBit 0 then 2 ^ (P - 1) else 0).testBit j) =
      b.testBit ((j + 1) % P) := by
    by_cases hlast : j = P - 1
    · subst hlast
      have h1 : b.testBit (1 + (P - 1)) = false := hb (1 + (P - 1)) (by omega)
      have hmod : (P - 1 + 1) % P = 0 := by
        rw [show P - 1 + 1 = P by omega, Nat.mod_self]
      rw [h1, hmod]
      cases h0 : b.testBit 0
      · simp
      · simp
    · have hlt : j + 1 < P := by omega
      have hmod : (j + 1) % P = j + 1 := Nat.mod_eq_of_lt hlt
      have h2 : (if b.testBit 0 then 2 ^ (P - 1) else 0).testBit j = false := by
        cases h0 : b.testBit 0
        · simp
        · simp only [ite_true]; rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      rw [h2, Bool.or_false, hmod, show 1 + j = j + 1 by omega]
  rw [hrot]

private theorem cycIter_invariant (P dBits : Nat) (hP : 1 ≤ P) :
    ∀ k : Nat,
      (∀ j : Nat, P ≤ j → (cycIter P dBits k).1.testBit j = false) ∧
      (∀ j : Nat, P ≤ j → (cycIter P dBits k).2.testBit j = false) ∧
      (∀ t : Nat, (cycIter P dBits k).1.testBit (t % P) = recon (perDriver P dBits) k t) ∧
      (∀ t : Nat, (cycIter P dBits k).2.testBit (t % P) = recon (perDriver P dBits) (k + 1) t) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j _; simp [cycIter]
    · intro j hj
      simp only [cycIter]
      rw [Nat.testBit_mod_two_pow]
      simp [show ¬(j < P) by omega]
    · intro t
      simp [cycIter, recon]
    · intro t
      have ht : t % P < P := Nat.mod_lt t (by omega)
      simp only [cycIter, recon, perDriver]
      rw [Nat.testBit_mod_two_pow]
      simp [ht]
  | succ k ih =>
    rcases ih with ⟨ha, hb, hrec1, hrec2⟩
    refine ⟨hb, cycStep_bound P hP _ _ ha hb, hrec2, fun t => ?_⟩
    have ht : t % P < P := Nat.mod_lt t (by omega)
    show (cycStep P (cycIter P dBits k)).2.testBit (t % P) =
      recon (perDriver P dBits) (k + 2) t
    rw [cycStep_testBit_lt P hP _ _ hb (t % P) ht, recon_two]
    have hmod1 : (t % P + 1) % P = (t + 1) % P := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod1, hrec2 (t + 1), hrec2 t, hrec1 t]

/-- **Soundness of the cyclic bit-packed machine**: bit `t % P` of `(cycIter P dBits k).1`
    equals `recon (perDriver P dBits) k t` for all `k` and `t`. -/
theorem cycIter_sound (P dBits : Nat) (hP : 1 ≤ P) (k t : Nat) :
    (cycIter P dBits k).1.testBit (t % P) = recon (perDriver P dBits) k t :=
  (cycIter_invariant P dBits hP k).2.2.1 t

private theorem cycIter_period_add (P dBits mu lam : Nat)
    (hcyc : cycIter P dBits (mu + lam) = cycIter P dBits mu) :
    ∀ q k : Nat, mu ≤ k → cycIter P dBits (k + q * lam) = cycIter P dBits k := by
  intro q
  induction q with
  | zero =>
    intro k _
    simp
  | succ q ih =>
    intro k hk
    have hstep : ∀ d : Nat, cycIter P dBits (mu + d + lam) = cycIter P dBits (mu + d) := by
      intro d
      induction d with
      | zero => simpa using hcyc
      | succ d ihd =>
        rw [show mu + (d + 1) + lam = (mu + d + lam) + 1 by omega,
            show mu + (d + 1) = (mu + d) + 1 by omega]
        change cycStep P (cycIter P dBits (mu + d + lam)) = cycStep P (cycIter P dBits (mu + d))
        rw [ihd]
    obtain ⟨d, rfl⟩ : ∃ d : Nat, k = mu + d := ⟨k - mu, by omega⟩
    rw [show mu + d + (q + 1) * lam = (mu + d + q * lam) + lam by
      rw [Nat.add_mul, Nat.one_mul]; omega]
    have h2 : cycIter P dBits ((mu + d + q * lam) + lam) =
        cycIter P dBits (mu + (d + q * lam)) := by
      rw [show mu + d + q * lam + lam = mu + (d + q * lam) + lam by omega]
      exact hstep (d + q * lam)
    rw [h2, show mu + (d + q * lam) = mu + d + q * lam by omega]
    exact ih (mu + d) (by omega)

/-- **Finite-certificate 3A theorem**: if `cycIter P dBits (mu + lam) = cycIter P dBits mu`
    with `1 ≤ P`, `1 ≤ lam`, `mu ≤ k0`, and `cycIter` shows `010` at `k0 + 1, k0 + 2, k0 + 3`
    on row 1, then `Satisfies3A (perDriver P dBits)`. -/
theorem satisfies3A_of_cert (P dBits mu lam k0 : Nat)
    (hP : 2 ≤ P) (hlam : 1 ≤ lam) (hk0 : mu ≤ k0)
    (hcyc : cycIter P dBits (mu + lam) = cycIter P dBits mu)
    (hb1 : (cycIter P dBits (k0 + 1)).1.testBit 1 = false)
    (hb2 : (cycIter P dBits (k0 + 2)).1.testBit 1 = true)
    (hb3 : (cycIter P dBits (k0 + 3)).1.testBit 1 = false) :
    Satisfies3A (perDriver P dBits) := by
  intro N
  refine ⟨k0 + N * lam, ?_, ?_⟩
  · have : N ≤ N * lam := Nat.le_mul_of_pos_right N hlam
    omega
  · have hmod1 : 1 % P = 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : recon (perDriver P dBits) (k0 + N * lam + 1) 1 = false := by
      rw [← cycIter_sound P dBits (by omega), hmod1,
          show k0 + N * lam + 1 = (k0 + 1) + N * lam by omega,
          cycIter_period_add P dBits mu lam hcyc N (k0 + 1) (by omega)]
      exact hb1
    have h2 : recon (perDriver P dBits) (k0 + N * lam + 2) 1 = true := by
      rw [← cycIter_sound P dBits (by omega), hmod1,
          show k0 + N * lam + 2 = (k0 + 2) + N * lam by omega,
          cycIter_period_add P dBits mu lam hcyc N (k0 + 2) (by omega)]
      exact hb2
    have h3 : recon (perDriver P dBits) (k0 + N * lam + 3) 1 = false := by
      rw [← cycIter_sound P dBits (by omega), hmod1,
          show k0 + N * lam + 3 = (k0 + 3) + N * lam by omega,
          cycIter_period_add P dBits mu lam hcyc N (k0 + 3) (by omega)]
      exact hb3
    exact ⟨h1, h2, h3⟩

/-- `Satisfies3A` implies row 0 (`lam d`) has infinitely many black cells (`¬ FinSupp (lam d)`).
    Uses a local copy of the 3-step `010` forcing identity on `recon`. -/
private theorem bool_010_forces_black (a b c d e : Bool)
    (h0 : xor c (b || a) = false)
    (h1 : xor d (c || b) = true)
    (h2 : xor e (d || c) = false) :
    e = true := by
  revert h0 h1 h2
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem xor_cancel_right (x y : Bool) : xor (xor x y) y = x := by
  cases x <;> cases y <;> rfl

theorem occurs010Row1_forces_row0_black (a : Nat → Bool) (K : Nat)
    (hocc : Occurs010Row1 a K) : recon a (K + 4) 0 = true := by
  obtain ⟨h0, h1, h2⟩ := hocc
  have e0 : recon a (K + 1) 1 = xor (recon a (K + 2) 0) (recon a (K + 1) 0 || recon a K 0) := by
    rw [recon_two a K 0, xor_cancel_right]
  have e1 : recon a (K + 2) 1 = xor (recon a (K + 3) 0) (recon a (K + 2) 0 || recon a (K + 1) 0) := by
    rw [recon_two a (K + 1) 0, xor_cancel_right]
  have e2 : recon a (K + 3) 1 = xor (recon a (K + 4) 0) (recon a (K + 3) 0 || recon a (K + 2) 0) := by
    rw [recon_two a (K + 2) 0, xor_cancel_right]
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
  exact bool_010_forces_black _ _ _ _ _ h0 h1 h2

theorem not_finSupp_of_satisfies3A (a : Nat → Bool) (h3A : Satisfies3A a) :
    ¬ FinSupp (lam a) := by
  rintro ⟨W, hW⟩
  obtain ⟨K, hK, hocc⟩ := h3A W
  have hblack : recon a (K + 4) 0 = true := occurs010Row1_forces_row0_black a K hocc
  have hwhite : recon a (K + 4) 0 = false := hW (K + 4) (by omega)
  rw [hwhite] at hblack
  exact Bool.noConfusion hblack

/-- Reduce `perDriver (2 * L) dBits = alt (fun s => !perV L vBits s)` to checking `r < 2 * L`. -/
theorem perDriver_eq_alt_of_check (L vBits dBits : Nat) (hL : 1 ≤ L)
    (hchk : ∀ r : Nat, r < 2 * L →
      dBits.testBit r = alt (fun s => !(vBits.testBit (s % L))) r) :
    perDriver (2 * L) dBits = alt (fun s => !(perV L vBits s)) := by
  funext t
  have hrt : t % (2 * L) < 2 * L := Nat.mod_lt t (by omega)
  have h1 : perDriver (2 * L) dBits t = dBits.testBit (t % (2 * L)) := rfl
  have hmod2 : (t % (2 * L)) % 2 = t % 2 := by
    have hdiv : (2 * L) * (t / (2 * L)) + t % (2 * L) = t := Nat.div_add_mod t (2 * L)
    rw [Nat.mul_assoc] at hdiv
    generalize t / (2 * L) = q at hdiv
    omega
  have hdivL : ((t % (2 * L)) / 2) % L = (t / 2) % L := by
    have hdiv : (2 * L) * (t / (2 * L)) + t % (2 * L) = t := Nat.div_add_mod t (2 * L)
    rw [Nat.mul_assoc] at hdiv
    generalize t / (2 * L) = q at hdiv
    have ht : t / 2 = L * q + (t % (2 * L)) / 2 := by omega
    rw [ht, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  rw [h1, hchk (t % (2 * L)) hrt]
  simp only [alt, perV, hmod2, hdivL]

/-- Reduce `GapLaw35 (perV L vBits)` to checking `r < L`. -/
theorem gapLaw35_of_check (L vBits : Nat) (hL : 1 ≤ L)
    (hv0 : vBits.testBit 0 = true)
    (hchk : ∀ r : Nat, r < L → vBits.testBit r = true →
      (vBits.testBit ((r + 1) % L) = false ∧ vBits.testBit ((r + 2) % L) = false ∧
       vBits.testBit ((r + 3) % L) = true) ∨
      (vBits.testBit ((r + 1) % L) = false ∧ vBits.testBit ((r + 2) % L) = false ∧
       vBits.testBit ((r + 3) % L) = false ∧ vBits.testBit ((r + 4) % L) = false ∧
       vBits.testBit ((r + 5) % L) = true)) :
    GapLaw35 (perV L vBits) := by
  refine ⟨by simp [perV, Nat.zero_mod, hv0], fun s hs => ?_⟩
  have hrs : s % L < L := Nat.mod_lt s (by omega)
  have hadd : ∀ j : Nat, (s + j) % L = (s % L + j) % L := fun j => by
    rw [Nat.add_mod s j L, Nat.add_mod (s % L) j L, Nat.mod_mod]
  simp only [perV, hadd]
  exact hchk (s % L) hrs hs

/-! ## Concrete Certified Periodic Drivers -/

/-- Check helper for `decide` over bounded `Fin n`. -/
def checkDriverAlt (L vBits dBits : Nat) : Bool :=
  (List.range (2 * L)).all fun r =>
    dBits.testBit r == alt (fun s => !(vBits.testBit (s % L))) r

private theorem checkDriverAlt_sound (L vBits dBits : Nat) (hL : 1 ≤ L)
    (h : checkDriverAlt L vBits dBits = true) :
    perDriver (2 * L) dBits = alt (fun s => !(perV L vBits s)) := by
  apply perDriver_eq_alt_of_check L vBits dBits hL
  intro r hr
  simp only [checkDriverAlt, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h r hr

def checkGap35 (L vBits : Nat) : Bool :=
  vBits.testBit 0 &&
  (List.range L).all fun r =>
    !(vBits.testBit r) ||
      ((!vBits.testBit ((r + 1) % L) && !vBits.testBit ((r + 2) % L) &&
        vBits.testBit ((r + 3) % L)) ||
       (!vBits.testBit ((r + 1) % L) && !vBits.testBit ((r + 2) % L) &&
        !vBits.testBit ((r + 3) % L) && !vBits.testBit ((r + 4) % L) &&
        vBits.testBit ((r + 5) % L)))

private theorem checkGap35_sound (L vBits : Nat) (hL : 1 ≤ L)
    (h : checkGap35 L vBits = true) : GapLaw35 (perV L vBits) := by
  simp only [checkGap35, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  apply gapLaw35_of_check L vBits hL h.1
  intro r hr hrt
  have hitem := h.2 r hr
  rw [hrt] at hitem
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true'] at hitem
  rcases hitem with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h2, h3, h4, h5⟩

/-- **Certificate 1: word `[3]`** (`L = 3`, `P = 6`, `mu = 1`, `lam = 84`, `k0 = 3`). -/
theorem word_3_cert :
    let v := perV 3 1
    let d := alt (fun s => !v s)
    GapLaw35 v ∧ Satisfies3A d ∧ ¬ FinSupp (Theta (fun s => !v s)) := by
  have hv : GapLaw35 (perV 3 1) := checkGap35_sound 3 1 (by omega) (by decide +kernel)
  have hd : perDriver 6 61 = alt (fun s => !(perV 3 1 s)) :=
    checkDriverAlt_sound 3 1 61 (by omega) (by decide +kernel)
  have h3A : Satisfies3A (perDriver 6 61) :=
    satisfies3A_of_cert 6 61 1 84 3 (by omega) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hd] at h3A
  exact ⟨hv, h3A, not_finSupp_of_satisfies3A _ h3A⟩

/-- **Certificate 2: word `[5]`** (`L = 5`, `P = 10`, `mu = 1`, `lam = 155`, `k0 = 3`). -/
theorem word_5_cert :
    let v := perV 5 1
    let d := alt (fun s => !v s)
    GapLaw35 v ∧ Satisfies3A d ∧ ¬ FinSupp (Theta (fun s => !v s)) := by
  have hv : GapLaw35 (perV 5 1) := checkGap35_sound 5 1 (by omega) (by decide +kernel)
  have hd : perDriver 10 1021 = alt (fun s => !(perV 5 1 s)) :=
    checkDriverAlt_sound 5 1 1021 (by omega) (by decide +kernel)
  have h3A : Satisfies3A (perDriver 10 1021) :=
    satisfies3A_of_cert 10 1021 1 155 3 (by omega) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hd] at h3A
  exact ⟨hv, h3A, not_finSupp_of_satisfies3A _ h3A⟩

/-- **Certificate 3: word `[3, 5]`** (`L = 8`, `P = 16`, `mu = 39`, `lam = 325`, `k0 = 39`). -/
theorem word_3_5_cert :
    let v := perV 8 9
    let d := alt (fun s => !v s)
    GapLaw35 v ∧ Satisfies3A d ∧ ¬ FinSupp (Theta (fun s => !v s)) := by
  have hv : GapLaw35 (perV 8 9) := checkGap35_sound 8 9 (by omega) (by decide +kernel)
  have hd : perDriver 16 65405 = alt (fun s => !(perV 8 9 s)) :=
    checkDriverAlt_sound 8 9 65405 (by omega) (by decide +kernel)
  have h3A : Satisfies3A (perDriver 16 65405) :=
    satisfies3A_of_cert 16 65405 39 325 39 (by omega) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hd] at h3A
  exact ⟨hv, h3A, not_finSupp_of_satisfies3A _ h3A⟩

#print axioms word_3_cert
#print axioms word_5_cert
#print axioms word_3_5_cert

end Periodic3ACertificate
end APeriodicExact
