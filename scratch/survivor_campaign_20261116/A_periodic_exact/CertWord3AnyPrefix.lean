import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Exact Lean 4 certificate: EVERY eventually-`[3]` periodic-tail driver satisfies 3A (for ANY finite prefix)

Earlier `CertWord3.lean` proved 3A for the purely periodic gap-3 driver `d3 := alt (!v3)` (`v3 s := s % 3 == 0`).
Here we remove the zero-prefix assumption completely and prove the **infinite-family theorem**
`word3_eventually_periodic_any_prefix_satisfies_3A`:

  For **ANY** driver `d : Nat → Bool`, **ANY** finite prefix cutoff `T0 : Nat`, **ANY** phase shift `sh : Nat`,
  if `∀ t, T0 ≤ t → d t = d3 (t + sh)` (with **no restriction whatsoever** on the finite prefix `d 0 .. d (T0 - 1)`),
  then `d` satisfies Property 3A:
    `∀ N, ∃ K ≥ N, recon d (K + 1) 1 = false ∧ recon d (K + 2) 1 = true ∧ recon d (K + 3) 1 = false`.

Proof architecture:
1. All 6 columns of `recon d3 k t` (`k ≥ 1`) are phase-shifts `14 * (t % 6)` of a single 84-bit cycle `cyc84`
   (`pair6_col_eq_cyc84`, checked by `decide +kernel`).
2. The 336-vertex finite-state transducer graph `(ph : Fin 84, a : Bool, b : Bool)` of `next_col` driven by `cyc84`
   contracts EVERY one of its 336 states onto the **exact same unique 84-cycle** within 20 steps
   (`all336_converge_20`, checked by `decide +kernel`).
3. By induction descending from column `T0 + 1` down to column `1`, `fun k => recon d k 1` eventually agrees
   with some phase shift of `cyc84`, and all 84 rotations of `cyc84` contain `010` (`cyc84_has_010_all_shifts`,
   checked by `decide`).
-/

namespace CertWord3AnyPrefix

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways

def v3 (s : Nat) : Bool := s % 3 == 0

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

def stepPair6 (p : Row6 × Row6) : Row6 × Row6 := (p.2, row6Step p.1 p.2)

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

/-! ## Explicit 84-cycle and 336-state transducer contraction -/

/-- Exact 84-bit cycle of word `[3]` (`110001111011100110100010001110101101110100101001000101111011111011000010000010011001`). -/
def cyc84Lit : List Bool :=
  [ true,  true,  false, false, false, true,  true,  true,  true,  false, true,  true,
    true,  false, false, true,  true,  false, true,  false, false, false, true,  false,
    false, false, true,  true,  true,  false, true,  false, true,  true,  false, true,
    true,  true,  false, true,  false, false, true,  false, true,  false, false, true,
    false, false, false, true,  false, true,  true,  true,  true,  false, true,  true,
    true,  true,  true,  false, true,  true,  false, false, false, false, true,  false,
    false, false, false, false, true,  false, false, true,  true,  false, false, true ]

def cyc84 (i : Nat) : Bool := cyc84Lit.getD (i % 84) false

theorem cyc84_mod (i : Nat) : cyc84 (i % 84) = cyc84 i := by
  simp [cyc84]

theorem cyc84_add_mul (i m : Nat) : cyc84 (i + m * 84) = cyc84 i := by
  simp [cyc84, Nat.add_mul_mod_self_right]

theorem pair6_col_eq_cyc84 :
    ∀ (t : Fin 6) (k : Fin 84), (pair6 (1 + k.val)).1.get t.val = cyc84 (k.val + 14 * t.val) := by
  decide +kernel

theorem recon_d3_eq_cyc84 (k t : Nat) (hk : 1 ≤ k) :
    recon d3 k t = cyc84 (k + 83 + 14 * (t % 6)) := by
  rw [recon_eq_pair6]
  let r := (k - 1) % 84
  let m := (k - 1) / 84
  have hr : r < 84 := Nat.mod_lt _ (by omega)
  have hdiv : k - 1 = r + m * 84 := by
    dsimp only [r, m]
    have hdm := Nat.div_add_mod (k - 1) 84
    rw [Nat.mul_comm] at hdm
    omega
  have hk_eq : k = (1 + r) + m * 84 := by omega
  rw [hk_eq, pair6_add_mul_84 (1 + r) m (by omega)]
  have ht : t % 6 < 6 := Nat.mod_lt t (by omega)
  have hcol := pair6_col_eq_cyc84 ⟨t % 6, ht⟩ ⟨r, hr⟩
  dsimp only at hcol
  rw [hcol]
  have heq : (1 + r + m * 84) + 83 + 14 * (t % 6) = (r + 14 * (t % 6)) + (m + 1) * 84 := by
    rw [Nat.succ_mul]
    omega
  rw [heq, cyc84_add_mul]

def step336 (s : Nat × Bool × Bool) : Nat × Bool × Bool :=
  ((s.1 + 1) % 84, s.2.2, xor (cyc84 s.1) (s.2.2 || s.2.1))

def iter336 : Nat → Nat × Bool × Bool → Nat × Bool × Bool
  | 0, s => s
  | n + 1, s => iter336 n (step336 s)

theorem iter336_add (m n : Nat) (s : Nat × Bool × Bool) :
    iter336 (m + n) s = iter336 n (iter336 m s) := by
  induction m generalizing s with
  | zero => simp [iter336]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, iter336, iter336, ih]

theorem cyc84_step_cycle :
    ∀ ph : Fin 84,
      step336 (ph.val, cyc84 (ph.val + 69), cyc84 (ph.val + 70)) =
        ((ph.val + 1) % 84, cyc84 (ph.val + 1 + 69), cyc84 (ph.val + 1 + 70)) := by
  decide

theorem iter336_cycle (n ph : Nat) :
    iter336 n (ph % 84, cyc84 (ph + 69), cyc84 (ph + 70)) =
      ((ph + n) % 84, cyc84 (ph + n + 69), cyc84 (ph + n + 70)) := by
  induction n generalizing ph with
  | zero => simp [iter336]
  | succ n ih =>
    rw [iter336]
    have hst := cyc84_step_cycle ⟨ph % 84, Nat.mod_lt ph (by omega)⟩
    dsimp only at hst
    have h69 : cyc84 (ph % 84 + 69) = cyc84 (ph + 69) := by
      simp [cyc84, Nat.add_mod]
    have h70 : cyc84 (ph % 84 + 70) = cyc84 (ph + 70) := by
      simp [cyc84, Nat.add_mod]
    have h169 : cyc84 (ph + 70) = cyc84 (ph + 1 + 69) := rfl
    have h170 : cyc84 (ph % 84 + 1 + 70) = cyc84 (ph + 1 + 70) := by
      simp [cyc84, Nat.add_mod]
    have hmod1 : (ph % 84 + 1) % 84 = (ph + 1) % 84 := by
      have h := Nat.add_mod (ph % 84) 1 84
      rw [Nat.mod_mod, ← Nat.add_mod] at h
      exact h
    rw [h69, h70, h169, h170, hmod1] at hst
    rw [hst, ih (ph + 1)]
    simp [show ph + 1 + n = ph + (n + 1) by omega]

theorem all336_converge_20 :
    ∀ (ph : Fin 84) (a b : Bool),
      iter336 20 (ph.val, a, b) =
        ((ph.val + 20) % 84, cyc84 (ph.val + 20 + 69), cyc84 (ph.val + 20 + 70)) := by
  decide

theorem iter336_any_ge20 (ph0 m : Nat) (a b : Bool) :
    iter336 (20 + m) (ph0 % 84, a, b) =
      ((ph0 + 20 + m) % 84, cyc84 (ph0 + 20 + m + 69), cyc84 (ph0 + 20 + m + 70)) := by
  rw [iter336_add 20 m]
  have h20 := all336_converge_20 ⟨ph0 % 84, Nat.mod_lt ph0 (by omega)⟩ a b
  dsimp only at h20
  have hmod20 : (ph0 % 84 + 20) % 84 = (ph0 + 20) % 84 := by
    have h := Nat.add_mod (ph0 % 84) 20 84
    rw [Nat.mod_mod, ← Nat.add_mod] at h
    exact h
  have h69 : cyc84 (ph0 % 84 + 20 + 69) = cyc84 (ph0 + 20 + 69) := by
    simp [cyc84, Nat.add_mod]
  have h70 : cyc84 (ph0 % 84 + 20 + 70) = cyc84 (ph0 + 20 + 70) := by
    simp [cyc84, Nat.add_mod]
  rw [hmod20, h69, h70] at h20
  rw [h20, iter336_cycle m (ph0 + 20)]

theorem iter336_step_right (n : Nat) (s : Nat × Bool × Bool) :
    iter336 (n + 1) s = step336 (iter336 n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (step336 s)

theorem col_step_preserves_cyc84 (f g : Nat → Bool)
    (hf : ∀ k, f (k + 2) = xor (g (k + 1)) (f (k + 1) || f k))
    (N0 r0 : Nat) (hg : ∀ k, N0 ≤ k → g k = cyc84 (k + r0)) :
    ∃ N1 r1 : Nat, ∀ k, N1 ≤ k → f k = cyc84 (k + r1) := by
  let ph0 := N0 + r0 + 1
  have htrace : ∀ j : Nat,
      iter336 j (ph0 % 84, f N0, f (N0 + 1)) = ((ph0 + j) % 84, f (N0 + j), f (N0 + j + 1)) := by
    intro j
    induction j with
    | zero => simp [iter336]
    | succ j ih =>
      rw [iter336_step_right, ih, step336]
      have hmod : ((ph0 + j) % 84 + 1) % 84 = (ph0 + (j + 1)) % 84 := by
        have h := Nat.add_mod ((ph0 + j) % 84) 1 84
        rw [Nat.mod_mod, ← Nat.add_mod] at h
        rw [h, Nat.add_assoc]
      have hgp : cyc84 ((ph0 + j) % 84) = g (N0 + j + 1) := by
        rw [cyc84_mod, hg (N0 + j + 1) (by omega)]
        congr 1; dsimp only [ph0]; omega
      rw [hmod, hgp, ← hf (N0 + j)]
      dsimp only
      rw [show N0 + (j + 1) = N0 + j + 1 by omega]
  refine ⟨N0 + 20, r0 + 70, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = N0 + 20 + m := ⟨k - (N0 + 20), by omega⟩
  have hL := htrace (20 + m)
  have hR := iter336_any_ge20 ph0 m (f N0) (f (N0 + 1))
  rw [hL] at hR
  have hbit := congrArg (fun x => x.2.1) hR
  dsimp only at hbit
  rw [show N0 + (20 + m) = N0 + 20 + m by omega] at hbit
  rw [hbit]
  dsimp only [ph0]
  congr 1
  omega

theorem recon_eq_of_ge (d1 d2 : Nat → Bool) (t0 : Nat)
    (h : ∀ s, t0 ≤ s → d1 s = d2 s) :
    ∀ k t : Nat, t0 ≤ t → recon d1 k t = recon d2 k t ∧ recon d1 (k + 1) t = recon d2 (k + 1) t
  | 0, t, ht => by
    refine ⟨by simp [recon], by simp [recon, h t ht]⟩
  | k + 1, t, ht => by
    have ih1 := recon_eq_of_ge d1 d2 t0 h k (t + 1) (by omega)
    have ih0 := recon_eq_of_ge d1 d2 t0 h k t ht
    refine ⟨ih0.2, ?_⟩
    rw [recon_two, recon_two, ih1.2, ih0.2, ih0.1]

def okAll010 : Bool :=
  (List.range 84).all fun r =>
    (List.range 84).any fun j =>
      !cyc84 (j + r) && cyc84 (j + 1 + r) && !cyc84 (j + 2 + r)

theorem okAll010_eq_true : okAll010 = true := by decide +kernel

theorem cyc84_has_010_all_shifts (r : Nat) (hr : r < 84) :
    ∃ j : Nat, j < 84 ∧
      cyc84 (j + r) = false ∧
      cyc84 (j + 1 + r) = true ∧
      cyc84 (j + 2 + r) = false := by
  have hall := okAll010_eq_true
  simp only [okAll010, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hall
  obtain ⟨j, hj, ⟨⟨h0, h1⟩, h2⟩⟩ := hall r hr
  refine ⟨j, hj, by simpa using h0, h1, by simpa using h2⟩

theorem word3_eventually_periodic_any_prefix_satisfies_3A
    (d : Nat → Bool) (T0 sh : Nat)
    (htail : ∀ t, T0 ≤ t → d t = d3 (t + sh)) :
    ∀ N : Nat, ∃ K : Nat, N ≤ K ∧
      recon d (K + 1) 1 = false ∧
      recon d (K + 2) 1 = true ∧
      recon d (K + 3) 1 = false := by
  have hcolT : ∀ k, 1 ≤ k → recon d k (1 + T0) = cyc84 (k + (83 + 14 * ((1 + T0 + sh) % 6))) := by
    intro k hk
    rw [recon_shift]
    have hloc := (recon_eq_of_ge (fun s => d (s + T0)) (fun s => d3 (s + (T0 + sh))) 1
      (fun s hs => by rw [htail (s + T0) (by omega)]; congr 1; omega) k 1 (by omega)).1
    rw [hloc]
    rw [show recon (fun s => d3 (s + (T0 + sh))) k 1 = recon d3 k (1 + (T0 + sh)) from (recon_shift d3 (T0 + sh) k 1).symm]
    rw [show 1 + (T0 + sh) = 1 + T0 + sh by omega]
    simpa [Nat.add_assoc] using recon_d3_eq_cyc84 k (1 + T0 + sh) hk
  have hprop : ∀ m : Nat, m ≤ T0 →
      ∃ N0 r0 : Nat, ∀ k, N0 ≤ k → recon d k (1 + T0 - m) = cyc84 (k + r0) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨1, 83 + 14 * ((1 + T0 + sh) % 6), fun k hk => ?_⟩
      simpa using hcolT k hk
    | succ m ih =>
      obtain ⟨N0, r0, hg⟩ := ih (by omega)
      have ht_eq : 1 + T0 - m = (1 + T0 - (m + 1)) + 1 := by omega
      have hf : ∀ k, recon d (k + 2) (1 + T0 - (m + 1)) =
          xor (recon d (k + 1) (1 + T0 - m))
              (recon d (k + 1) (1 + T0 - (m + 1)) || recon d k (1 + T0 - (m + 1))) := by
        intro k
        rw [recon_two, ht_eq]
      exact col_step_preserves_cyc84
        (fun k => recon d k (1 + T0 - (m + 1)))
        (fun k => recon d k (1 + T0 - m))
        hf N0 r0 hg
  obtain ⟨N1, r1, hrow1⟩ := hprop T0 (Nat.le_refl T0)
  rw [show 1 + T0 - T0 = 1 by omega] at hrow1
  intro N
  let m := max N1 (N + 1)
  have hm1 : N1 ≤ m := Nat.le_max_left _ _
  have hmN : N + 1 ≤ m := Nat.le_max_right _ _
  obtain ⟨j, hj, hj0, hj1, hj2⟩ := cyc84_has_010_all_shifts ((m + r1) % 84) (Nat.mod_lt _ (by omega))
  refine ⟨m - 1 + j, by omega, ?_, ?_, ?_⟩
  · rw [hrow1 (m - 1 + j + 1) (by omega)]
    have hmod : (m - 1 + j + 1 + r1) % 84 = (j + (m + r1) % 84) % 84 := by
      have h := Nat.add_mod j ((m + r1) % 84) 84
      rw [Nat.mod_mod, ← Nat.add_mod] at h
      rw [h]
      congr 1; omega
    simp only [cyc84, hmod]; exact hj0
  · rw [hrow1 (m - 1 + j + 2) (by omega)]
    have hmod : (m - 1 + j + 2 + r1) % 84 = (j + 1 + (m + r1) % 84) % 84 := by
      have h := Nat.add_mod (j + 1) ((m + r1) % 84) 84
      rw [Nat.mod_mod, ← Nat.add_mod] at h
      rw [h]
      congr 1; omega
    simp only [cyc84, hmod]; exact hj1
  · rw [hrow1 (m - 1 + j + 3) (by omega)]
    have hmod : (m - 1 + j + 3 + r1) % 84 = (j + 2 + (m + r1) % 84) % 84 := by
      have h := Nat.add_mod (j + 2) ((m + r1) % 84) 84
      rw [Nat.mod_mod, ← Nat.add_mod] at h
      rw [h]
      congr 1; omega
    simp only [cyc84, hmod]; exact hj2

#print axioms all336_converge_20
#print axioms cyc84_has_010_all_shifts
#print axioms col_step_preserves_cyc84
#print axioms word3_eventually_periodic_any_prefix_satisfies_3A

end CertWord3AnyPrefix
