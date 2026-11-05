import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
  FrontierSelectability.lean -- locality and newest-bit cancellation for `recon`.

  Both statements are subtraction-free and indexed the way the review specified:

    locality              `∀ i < k, a (t+i) = b (t+i)  →  recon a k t = recon b k t`
    newest-bit cancellation `∀ i < n, a (t+i) = b (t+i)  →`
                            `xor (recon a (n+1) t) (a (t+n)) = xor (recon b (n+1) t) (b (t+n))`

  Locality is proved first by strong induction on depth; cancellation is then an ORDINARY induction on
  `n`, and its step needs only that the two OR terms are EQUAL -- they are never simplified.  That is
  the whole point of proving locality separately.
-/

namespace Rule30FrontierSelectability

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary

/-- **Locality.** `recon a k t` reads only boundary bits `t, …, t+k-1`. Strong induction on depth. -/
theorem recon_locality (a b : Nat → Bool) :
    ∀ (k t : Nat), (∀ i, i < k → a (t + i) = b (t + i)) → recon a k t = recon b k t := by
  have key : ∀ k,
      (∀ t, (∀ i, i < k → a (t + i) = b (t + i)) → recon a k t = recon b k t) ∧
      (∀ t, (∀ i, i < k + 1 → a (t + i) = b (t + i)) → recon a (k + 1) t = recon b (k + 1) t) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro t _; show recon a 0 t = recon b 0 t; rw [recon, recon]
      · intro t h
        show a t = b t
        simpa using h 0 (by omega)
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      intro t h
      show recon a (k + 2) t = recon b (k + 2) t
      rw [recon_two, recon_two]
      have hA : recon a (k + 1) (t + 1) = recon b (k + 1) (t + 1) := by
        apply ih.2
        intro i hi
        rw [show t + 1 + i = t + (i + 1) by omega]
        exact h (i + 1) (by omega)
      have hB : recon a (k + 1) t = recon b (k + 1) t := ih.2 t (fun i hi => h i (by omega))
      have hC : recon a k t = recon b k t := ih.1 t (fun i hi => h i (by omega))
      rw [hA, hB, hC]
  intro k t h
  exact (key k).1 t h

/-- The Boolean step, isolated so the induction above never has to reason about `||`.
    If the two OR terms agree and the induction hypothesis gives `ra ⊕ A = rb ⊕ B`, then the
    recurrence's two sides agree. Verified over all assignments by `decide`. -/
private theorem xor_step (ra rb qa qb A B : Bool) (hQ : qa = qb)
    (hIH : xor ra A = xor rb B) :
    xor (xor ra qa) A = xor (xor rb qb) B := by
  subst hQ
  cases ra <;> cases rb <;> cases qa <;> cases A <;> cases B <;>
    first | rfl | exact absurd hIH (by decide) | exact absurd rfl (by decide)

/-- **Newest-bit cancellation.** Changing only the newest boundary bit `t+n` changes
    `recon · (n+1) t` by exactly that bit. Ordinary induction on `n`; `n = 0` is `a t ⊕ a t = b t ⊕ b t`. -/
theorem recon_newest_cancel (a b : Nat → Bool) :
    ∀ (n t : Nat), (∀ i, i < n → a (t + i) = b (t + i)) →
      xor (recon a (n + 1) t) (a (t + n)) = xor (recon b (n + 1) t) (b (t + n)) := by
  intro n
  induction n with
  | zero =>
    intro t _
    show xor (recon a 1 t) (a (t + 0)) = xor (recon b 1 t) (b (t + 0))
    rw [recon, recon]
    simp only [Nat.add_zero]
    cases a t <;> cases b t <;> decide
  | succ n ih =>
    intro t h
    show xor (recon a (n + 2) t) (a (t + (n + 1))) = xor (recon b (n + 2) t) (b (t + (n + 1)))
    rw [recon_two, recon_two]
    have hQ : (recon a (n + 1) t || recon a n t) = (recon b (n + 1) t || recon b n t) := by
      rw [recon_locality a b (n + 1) t (fun i hi => h i (by omega)),
          recon_locality a b n t (fun i hi => h i (by omega))]
    have hIH : xor (recon a (n + 1) (t + 1)) (a (t + 1 + n))
              = xor (recon b (n + 1) (t + 1)) (b (t + 1 + n)) := by
      apply ih (t + 1)
      intro i hi
      rw [show t + 1 + i = t + (i + 1) by omega]
      exact h (i + 1) (by omega)
    rw [show t + 1 + n = t + (n + 1) by omega] at hIH
    exact xor_step _ _ _ _ _ _ hQ hIH

/-- The interleaved boundary: even indices are white (the wall), odd indices carry the free bits.
    This is the ONLY definition of the boundary used in this file. -/
def boundaryOfFree (x : Nat → Bool) (t : Nat) : Bool :=
  if t % 2 = 0 then true else x (t / 2)

/-- **The isolated arithmetic fact.** An odd boundary index `j ≤ 2n` has free-bit index below `n`.
    Stated with `<` (not `≤ n - 1`) so `n = 0` needs no truncated subtraction.
    Quotient–remainder identity exposed explicitly so the rest is linear arithmetic. -/
theorem odd_index_div_lt (j n : Nat) (hbound : j ≤ 2 * n) (hodd : j % 2 ≠ 0) : j / 2 < n := by
  have hmod : j % 2 < 2 := Nat.mod_lt j (by decide)
  have hdecomp : j % 2 + 2 * (j / 2) = j := Nat.mod_add_div j 2
  omega

/-- Free-bit agreement below `n` gives boundary agreement on `0 … 2n`. -/
theorem boundaryOfFree_eq_upto (x y : Nat → Bool) (n : Nat)
    (hxy : ∀ i, i < n → x i = y i) (j : Nat) (hj : j ≤ 2 * n) :
    boundaryOfFree x j = boundaryOfFree y j := by
  unfold boundaryOfFree
  by_cases he : j % 2 = 0
  · simp only [he, if_true]
  · simp only [he, if_false]
    exact hxy (j / 2) (odd_index_div_lt j n hj he)

/-- **L1.** A prefix of `n` free bits fixes every reconstruction depth `k ≤ 2n` at time 1. -/
theorem recon_free_preserved (x y : Nat → Bool) (n : Nat)
    (hxy : ∀ i, i < n → x i = y i) (k : Nat) (hk : k ≤ 2 * n) :
    recon (boundaryOfFree x) k 1 = recon (boundaryOfFree y) k 1 := by
  apply recon_locality
  intro i hi
  apply boundaryOfFree_eq_upto x y n hxy
  omega

/-- Boolean rearrangement, kept separate from the arithmetic as `xor_step` was. -/
theorem xor_rearrange (Rx Ry A B : Bool) (h : xor Rx A = xor Ry B) : xor Rx Ry = xor A B := by
  cases Rx <;> cases Ry <;> cases A <;> cases B <;>
    first | rfl | exact absurd h (by decide)

theorem two_n_plus_one_mod (n : Nat) : (2 * n + 1) % 2 = 1 := by omega

theorem two_n_plus_one_div (n : Nat) : (2 * n + 1) / 2 = n := by omega

/-- **L2.** Changing only free bit `n` changes depth `2n+1` (time 1) by exactly `x n ⊕ y n`. -/
theorem recon_free_cancel (x y : Nat → Bool) (n : Nat)
    (hxy : ∀ i, i < n → x i = y i) :
    xor (recon (boundaryOfFree x) (2 * n + 1) 1) (recon (boundaryOfFree y) (2 * n + 1) 1)
      = xor (x n) (y n) := by
  have hagree : ∀ i, i < 2 * n → boundaryOfFree x (1 + i) = boundaryOfFree y (1 + i) := by
    intro i hi
    apply boundaryOfFree_eq_upto x y n hxy (1 + i)
    omega
  have h := recon_newest_cancel (boundaryOfFree x) (boundaryOfFree y) (2 * n) 1 hagree
  rw [Nat.add_comm 1 (2 * n)] at h
  have hx : boundaryOfFree x (2 * n + 1) = x n := by
    unfold boundaryOfFree
    simp only [two_n_plus_one_mod, two_n_plus_one_div]
    rfl
  have hy : boundaryOfFree y (2 * n + 1) = y n := by
    unfold boundaryOfFree
    simp only [two_n_plus_one_mod, two_n_plus_one_div]
    rfl
  rw [hx, hy] at h
  exact xor_rearrange _ _ _ _ h

/-- Single-coordinate update of the free-bit sequence. -/
def setFree (x : Nat → Bool) (n : Nat) (b : Bool) : Nat → Bool :=
  fun i => if i = n then b else x i

theorem setFree_self (x : Nat → Bool) (n : Nat) (b : Bool) : setFree x n b n = b := by
  simp [setFree]

theorem setFree_of_ne (x : Nat → Bool) (n : Nat) (b : Bool) {i : Nat} (h : i ≠ n) :
    setFree x n b i = x i := by
  simp [setFree, h]

/-- Left cancellation for `xor`, kept separate from the arithmetic. -/
theorem xor_left_cancel (a b c : Bool) (h : xor a b = xor a c) : b = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact absurd h (by decide)

-- (the existential `select_next_output` is now DERIVED from `selectOutput_spec` below, not proved
--  separately; the earlier standalone proof was removed to avoid a duplicate declaration)

/-- The canonical selector. Realises `target` at depth `2n+1` (time 1) by CORRECTING the boundary bit
    with the provisional output `R0`; it does NOT write `target` into the boundary directly. -/
def selectOutput (x : Nat → Bool) (n : Nat) (target : Bool) : Nat → Bool :=
  let x0 := setFree x n false
  let R0 := recon (boundaryOfFree x0) (2 * n + 1) 1
  setFree x n (xor R0 target)

/-- Specification of the canonical selector: agreement off coordinate `n`, preservation of every
    depth `≤ 2n`, and realisation of `target` at depth `2n+1`. -/
theorem selectOutput_spec (x : Nat → Bool) (n : Nat) (target : Bool) :
    (∀ i, i ≠ n → selectOutput x n target i = x i) ∧
    (∀ k, k ≤ 2 * n →
      recon (boundaryOfFree (selectOutput x n target)) k 1 = recon (boundaryOfFree x) k 1) ∧
    recon (boundaryOfFree (selectOutput x n target)) (2 * n + 1) 1 = target := by
  let x0 : Nat → Bool := setFree x n false
  let R0 : Bool := recon (boundaryOfFree x0) (2 * n + 1) 1
  let b : Bool := xor R0 target
  have hS : selectOutput x n target = setFree x n b := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [hS]
    exact setFree_of_ne x n b hi
  · intro k hk
    rw [hS]
    exact recon_free_preserved (setFree x n b) x n
      (fun i hi => setFree_of_ne x n b (by omega)) k hk
  · have hagree : ∀ i, i < n → x0 i = (setFree x n b) i := by
      intro i hi
      exact (setFree_of_ne x n false (by omega)).trans (setFree_of_ne x n b (by omega)).symm
    have h := recon_free_cancel x0 (setFree x n b) n hagree
    have hx0n : x0 n = false := setFree_self x n false
    have hyn : setFree x n b n = b := setFree_self x n b
    rw [hx0n, hyn] at h
    have hfb : xor false b = b := by cases b <;> rfl
    rw [hfb] at h
    rw [hS]
    exact xor_left_cancel R0 _ target h

/-- Existential form, derived from the specification rather than proved separately. -/
theorem select_next_output (x : Nat → Bool) (n : Nat) (target : Bool) :
    ∃ y : Nat → Bool,
      (∀ i, i ≠ n → y i = x i) ∧
      (∀ k, k ≤ 2 * n → recon (boundaryOfFree y) k 1 = recon (boundaryOfFree x) k 1) ∧
      recon (boundaryOfFree y) (2 * n + 1) 1 = target :=
  ⟨selectOutput x n target, selectOutput_spec x n target⟩

/-- The zero-cutoff safety invariant. Triple start `j` runs from `1`, matching the original
    `Occurs010` offset: index `0` is never the start of a checked window. -/
def Safe (n : Nat) (x : Nat → Bool) : Prop :=
  ∀ j, 1 ≤ j → j + 2 ≤ 2 * n →
    (recon (boundaryOfFree x) j 1, recon (boundaryOfFree x) (j + 1) 1,
      recon (boundaryOfFree x) (j + 2) 1) ≠ (false, true, false)

theorem safe_one (x : Nat → Bool) : Safe 1 x := by
  intro j hj h2
  omega

/-- Row-1 `010` at offset `K`, depth `K+1, K+2, K+3` at time 1.
    Mirrors `ConnectionLinks.lean:45` / `Local010Forcing:120` verbatim. -/
def Occurs010 (a : Nat → Bool) (K : Nat) : Prop :=
  recon a (K + 1) 1 = false ∧ recon a (K + 2) 1 = true ∧ recon a (K + 3) 1 = false

/-- The canonical extension: choose the OUTPUT `(¬B) ∧ C`, then realise it via `selectOutput`,
    which applies the XOR correction. Writing `(¬B) ∧ C` straight into the boundary is WRONG —
    e.g. `n = 2, x = (1,0)`: preservation gives `B = 0, C = 0`, so the target is `0`, but setting
    boundary bit `x 2 = 0` yields `r(5) = 1`. The provisional output there is `R0 = 1`, so the
    corrected bit is `1 ⊕ 0 = 1`, giving `r(5) = 0`. -/
def step (x : Nat → Bool) (n : Nat) : Nat → Bool :=
  let B := recon (boundaryOfFree x) (2 * n - 1) 1
  let C := recon (boundaryOfFree x) (2 * n) 1
  selectOutput x n ((!B) && C)

/-- From three component equalities to the triple equality. -/
theorem mk_triple_eq {a b c : Bool} (h1 : a = false) (h2 : b = true) (h3 : c = false) :
    (a, b, c) = (false, true, false) := by
  subst h1; subst h2; subst h3; rfl

/-- From the triple equality to the three component equalities. -/
theorem triple_eq_components {a b c : Bool} (h : (a, b, c) = (false, true, false)) :
    a = false ∧ b = true ∧ c = false := by
  injection h with h1 hrest
  injection hrest with h2 h3
  exact ⟨h1, h2, h3⟩

/-- **The `Safe`–`Occurs010` correspondence.** Pure index shift `j = K + 1`, plus the triple
    conversion. No `zrow_lam` or `history_eq_recon` is required for this direction. -/
theorem safe_iff_no_occurs (n : Nat) (x : Nat → Bool) :
    Safe n x ↔ ∀ K, K + 3 ≤ 2 * n → ¬ Occurs010 (boundaryOfFree x) K := by
  constructor
  · intro hs K hK hocc
    obtain ⟨h1, h2, h3⟩ := hocc
    exact hs (K + 1) (by omega) (by omega) (mk_triple_eq h1 h2 h3)
  · intro h
    intro j hj h2 htri
    obtain ⟨h1, h2', h3⟩ := triple_eq_components htri
    have hj1 : j - 1 + 1 = j := by omega
    have hj2 : j - 1 + 2 = j + 1 := by omega
    have hj3 : j - 1 + 3 = j + 2 := by omega
    refine h (j - 1) (by omega) ?_
    simp only [Occurs010]
    rw [hj1, hj2, hj3]
    exact ⟨h1, h2', h3⟩

/-- The output-selection rule forbids `010` in the window it closes AND in the next window, whatever
    the not-yet-determined following bit `e` is.

    Same statement as `FrontierSelection.choose_output_avoids_two_windows`, re-proved here because
    `FrontierSelection.lean` is not in this file's import graph. If that file is ever imported,
    delete this copy and use the other. -/
theorem output_rule_avoids (b c e : Bool) :
    ¬ (b = false ∧ c = true ∧ ((!b) && c) = false) ∧
    ¬ (c = false ∧ ((!b) && c) = true ∧ e = false) := by
  cases b <;> cases c <;> cases e <;> decide

/-- **The canonical extension preserves `Safe`.** Stronger than prefix preservation: `step x n`
    agrees with `x` at EVERY coordinate except `n`, which is what makes coordinate stability during
    iteration immediate.

    `hsafe` is needed only for the preserved windows (`j + 2 ≤ 2n`). Both new window starts,
    `j = 2n-1` and `j = 2n`, are protected UNCONDITIONALLY by the output rule: it gives `(B,C,D) ≠ 010`
    and `(C,D,E) ≠ 010` for every `E`. Note `E` is NOT rewritten back to an output of `x` — preservation
    does not reach depth `2n+2`, and the proof does not need it. -/
theorem safe_step (n : Nat) (hn : 1 ≤ n) (x : Nat → Bool) (hsafe : Safe n x) :
    (∀ i, i ≠ n → step x n i = x i) ∧ Safe (n + 1) (step x n) := by
  let B : Bool := recon (boundaryOfFree x) (2 * n - 1) 1
  let C : Bool := recon (boundaryOfFree x) (2 * n) 1
  let target : Bool := (!B) && C
  have hstep : step x n = selectOutput x n target := rfl
  obtain ⟨hag, hpres, hnew⟩ := selectOutput_spec x n target
  constructor
  · intro i hi
    rw [hstep]
    exact hag i hi
  · intro j hj h2
    by_cases hA : j + 2 ≤ 2 * n
    · -- preserved window
      intro htri
      obtain ⟨e1, e2, e3⟩ := triple_eq_components htri
      rw [hstep] at e1 e2 e3
      rw [hpres j (by omega)] at e1
      rw [hpres (j + 1) (by omega)] at e2
      rw [hpres (j + 2) hA] at e3
      exact hsafe j hj hA (mk_triple_eq e1 e2 e3)
    · have hsplit : j = 2 * n - 1 ∨ j = 2 * n := by omega
      rcases hsplit with hEq | hEq
      · -- window (B, C, D)
        subst hEq
        intro htri
        obtain ⟨e1, e2, e3⟩ := triple_eq_components htri
        rw [hstep] at e1 e2 e3
        have hix1 : 2 * n - 1 + 1 = 2 * n := by omega
        have hix2 : 2 * n - 1 + 2 = 2 * n + 1 := by omega
        rw [hix1] at e2
        rw [hix2] at e3
        have hBv : B = false := by
          show recon (boundaryOfFree x) (2 * n - 1) 1 = false
          rw [← hpres (2 * n - 1) (by omega)]
          exact e1
        have hCv : C = true := by
          show recon (boundaryOfFree x) (2 * n) 1 = true
          rw [← hpres (2 * n) (by omega)]
          exact e2
        have hDv : target = false := by
          rw [← hnew]
          exact e3
        exact (output_rule_avoids B C
          (recon (boundaryOfFree (selectOutput x n target)) (2 * n + 2) 1)).1 ⟨hBv, hCv, hDv⟩
      · -- window (C, D, E)
        subst hEq
        intro htri
        obtain ⟨e1, e2, e3⟩ := triple_eq_components htri
        rw [hstep] at e1 e2 e3
        have hCv : C = false := by
          show recon (boundaryOfFree x) (2 * n) 1 = false
          rw [← hpres (2 * n) (by omega)]
          exact e1
        have hDv : target = true := by
          rw [← hnew]
          exact e2
        have hEv : recon (boundaryOfFree (selectOutput x n target)) (2 * n + 2) 1 = false := e3
        exact (output_rule_avoids B C
          (recon (boundaryOfFree (selectOutput x n target)) (2 * n + 2) 1)).2 ⟨hCv, hDv, hEv⟩

/-- Weaker prefix-preserving form, derived from `safe_step`. -/
theorem safe_extend (n : Nat) (hn : 1 ≤ n) (x : Nat → Bool) (hsafe : Safe n x) :
    ∃ y : Nat → Bool, (∀ i, i < n → y i = x i) ∧ Safe (n + 1) y :=
  ⟨step x n, fun i hi => (safe_step n hn x hsafe).1 i (by omega),
    (safe_step n hn x hsafe).2⟩

/-- Stages: the first update is at free-bit index `1`; index `0` stays the seed bit.
    `stages seed (m+1) = step (stages seed m) (m+1)`. -/
def stages (seed : Nat → Bool) : Nat → Nat → Bool
  | 0 => seed
  | m + 1 => step (stages seed m) (m + 1)

/-- Every stage is `Safe`. Base: `Safe 1` is vacuous. Step: `safe_step` at `n = m+1`. -/
theorem stages_safe (seed : Nat → Bool) : ∀ m, Safe (m + 1) (stages seed m) := by
  intro m
  induction m with
  | zero => exact safe_one seed
  | succ m ih => exact (safe_step (m + 1) (by omega) (stages seed m) ih).2

/-- One-step stability: stage `m+1` agrees with stage `m` at every coordinate `≤ m`.
    Immediate from the strong coordinate guarantee of `safe_step`, since `i ≤ m` gives `i ≠ m+1`. -/
theorem stages_stable_one (seed : Nat → Bool) (m i : Nat) (hi : i ≤ m) :
    stages seed (m + 1) i = stages seed m i :=
  (safe_step (m + 1) (by omega) (stages seed m) (stages_safe seed m)).1 i (by omega)

/-- Stability: coordinate `i` is fixed from stage `i` onward. Finite-stage induction. -/
theorem stages_stable (seed : Nat → Bool) : ∀ m i, i ≤ m → stages seed m i = stages seed i i := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | succ m ih =>
    intro i hi
    by_cases h : i ≤ m
    · rw [stages_stable_one seed m i h]
      exact ih i h
    · have hie : i = m + 1 := by omega
      subst hie
      rfl

/-- The limiting free-bit sequence, defined on the stable diagonal. -/
def limitFree (seed : Nat → Bool) (i : Nat) : Bool := stages seed i i

/-- The limit agrees with stage `m` at every coordinate below `m+1`. -/
theorem limitFree_agrees (seed : Nat → Bool) (m i : Nat) (hi : i < m + 1) :
    limitFree seed i = stages seed m i :=
  (stages_stable seed m i (by omega)).symm

/-- `Occurs010` is invariant under pointwise agreement of the three reconstruction depths it reads. -/
theorem occurs010_congr (a b : Nat → Bool) (K : Nat)
    (h1 : recon a (K + 1) 1 = recon b (K + 1) 1)
    (h2 : recon a (K + 2) 1 = recon b (K + 2) 1)
    (h3 : recon a (K + 3) 1 = recon b (K + 3) 1) :
    Occurs010 a K ↔ Occurs010 b K := by
  unfold Occurs010
  rw [h1, h2, h3]

/-- **Universal avoidance at the limit.** For each `K`, take stage `m = K+2`. Then
    `K+3 ≤ 2*(m+1)`, so `Safe (m+1) (stages seed m)` covers offset `K`; L1 at prefix length `m+1`
    transfers it to the limit, since the limit agrees with stage `m` below `m+1`. -/
theorem limitFree_avoids (seed : Nat → Bool) (K : Nat) :
    ¬ Occurs010 (boundaryOfFree (limitFree seed)) K := by
  have hs : Safe (K + 2 + 1) (stages seed (K + 2)) := stages_safe seed (K + 2)
  have hno : ¬ Occurs010 (boundaryOfFree (stages seed (K + 2))) K :=
    ((safe_iff_no_occurs (K + 2 + 1) (stages seed (K + 2))).1 hs) K (by omega)
  intro hocc
  apply hno
  have hpres : ∀ k, k ≤ 2 * (K + 2 + 1) →
      recon (boundaryOfFree (limitFree seed)) k 1
        = recon (boundaryOfFree (stages seed (K + 2))) k 1 :=
    fun k hk => recon_free_preserved (limitFree seed) (stages seed (K + 2)) (K + 2 + 1)
      (fun i hi => limitFree_agrees seed (K + 2) i hi) k hk
  exact (occurs010_congr (boundaryOfFree (limitFree seed))
    (boundaryOfFree (stages seed (K + 2))) K
    (hpres (K + 1) (by omega)) (hpres (K + 2) (by omega)) (hpres (K + 3) (by omega))).1 hocc

/-- **The rigidity-only counterexample.** There exists a free-bit sequence whose reconstruction
    column (time 1) contains no `010` at ANY depth.

    SCOPE, stated exactly: this is a member of the rigidity-only class. It exhibits a free-bit
    sequence avoiding `010` entirely. It does NOT identify that sequence with the actual survivor,
    and it does NOT settle `CQ01Empty`. -/
theorem rigidity_only_avoiding_boundary :
    ∃ x : Nat → Bool, ∀ K, ¬ Occurs010 (boundaryOfFree x) K :=
  ⟨limitFree (fun _ => false), fun K => limitFree_avoids (fun _ => false) K⟩

/-- **The negative result, stated directly.** Not every even-black boundary has unbounded depthwise
    `010` in its reconstruction column at time 1.

    `Unbounded010` is spelled out inline (`∀ W, ∃ K, W ≤ K ∧ Occurs010 a K`) rather than mirrored
    from `ConnectionLinks.lean:49`, so this file introduces no second definition of it.

    This is the explicit negation of universal rigidity-only recurrence. It does NOT establish
    finite support of the reconstructed initial row: absence of this sufficient black-cell-forcing
    pattern is not absence of black cells. -/
theorem not_universal_rigidity_recurrence :
    ¬ ∀ x : Nat → Bool, ∀ W : Nat, ∃ K : Nat, W ≤ K ∧ Occurs010 (boundaryOfFree x) K := by
  intro h
  obtain ⟨K, _, hocc⟩ := h (limitFree (fun _ => false)) 0
  exact limitFree_avoids (fun _ => false) K hocc

/-- Reference sequence agreeing with the survivor's first three free bits.
    `x(0..2) = ¬u(empty)(0..2) = (0, 1, 1)`. -/
def surv3 (i : Nat) : Bool :=
  if i = 0 then false else if i = 1 then true else if i = 2 then true else false

/-- The concrete reconstruction for that prefix: depths `4, 5, 6` are `0, 1, 0`. -/
theorem surv3_occurs : Occurs010 (boundaryOfFree surv3) 3 := by
  unfold Occurs010 boundaryOfFree surv3 recon
  decide

/-- **A finite prefix of the actual survivor ALREADY forbids everywhere-avoidance.**

    Any free-bit sequence with `x 0 = false`, `x 1 = true`, `x 2 = true` has `010` at offset `3`,
    because by L1 (`recon_free_preserved`, `n = 3`) agreement below `3` fixes every output through
    depth `6`, and the fixed outputs there are `(0,1,1,0,1,0)`.

    This REFUTES an earlier claim of mine, that for every finite bound `B` there is an
    everywhere-avoiding sequence agreeing with the survivor below `B`. That claim contradicted L1:
    `limitFree` preserves only the seed bit, so arbitrary finite-prefix agreement with avoidance
    retained was never available. -/
theorem survivor_prefix_forces_occurs (x : Nat → Bool)
    (h0 : x 0 = false) (h1 : x 1 = true) (h2 : x 2 = true) :
    Occurs010 (boundaryOfFree x) 3 := by
  have hxy : ∀ i, i < 3 → x i = surv3 i := by
    intro i hi
    have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h3 with rfl | rfl | rfl <;> simp [surv3, h0, h1, h2]
  have hpres : ∀ k, k ≤ 2 * 3 →
      recon (boundaryOfFree x) k 1 = recon (boundaryOfFree surv3) k 1 :=
    fun k hk => recon_free_preserved x surv3 3 hxy k hk
  exact (occurs010_congr (boundaryOfFree x) (boundaryOfFree surv3) 3
    (hpres 4 (by omega)) (hpres 5 (by omega)) (hpres 6 (by omega))).2 surv3_occurs

/-- The survivor-shaped prefix is NOT everywhere-avoiding. The everywhere-avoiding
    `limitFree` witness is a DIFFERENT member of the rigidity-only class. -/
theorem survivor_prefix_not_everywhere_avoiding (x : Nat → Bool)
    (h0 : x 0 = false) (h1 : x 1 = true) (h2 : x 2 = true) :
    ¬ ∀ K, ¬ Occurs010 (boundaryOfFree x) K := by
  intro h
  exact h 3 (survivor_prefix_forces_occurs x h0 h1 h2)

/-- **Tail periodicity is inherited at every reconstruction depth, with the SAME cutoff `T` and
    period `P`.** If the boundary satisfies `a (t+P) = a t` for all `t ≥ T`, then for every depth `k`
    and every `t ≥ T`, `recon a k (t+P) = recon a k t`.

    This is the enabling lemma for the finite-state representation: it says `R_k` is determined by its
    `T+P` values at indices `0 … T+P-1`, so the depth state `(R_k, R_{k+1})` lives in a finite set.

    Induction on depth. Depth 0 is constantly false; depth 1 is the boundary itself; the `k+2` step
    reads only `R_{k+1}` at times `t+1` and `t`, and `R_k` at time `t`, all of which inherit the same
    tail identity. The shift `(t+P)+1 = (t+1)+P` is the only arithmetic. -/
theorem recon_tail_periodic (a : Nat → Bool) (T P : Nat)
    (hper : ∀ t, T ≤ t → a (t + P) = a t) :
    ∀ k t, T ≤ t → recon a k (t + P) = recon a k t := by
  have key : ∀ k,
      (∀ t, T ≤ t → recon a k (t + P) = recon a k t) ∧
      (∀ t, T ≤ t → recon a (k + 1) (t + P) = recon a (k + 1) t) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro t _; rfl
      · intro t ht
        show a (t + P) = a t
        exact hper t ht
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      intro t ht
      show recon a (k + 2) (t + P) = recon a (k + 2) t
      rw [recon_two, recon_two]
      have h1 : recon a (k + 1) (t + P + 1) = recon a (k + 1) (t + 1) := by
        rw [show t + P + 1 = (t + 1) + P by omega]
        exact ih.2 (t + 1) (by omega)
      have h2 : recon a (k + 1) (t + P) = recon a (k + 1) t := ih.2 t ht
      have h3 : recon a k (t + P) = recon a k t := ih.1 t ht
      rw [h1, h2, h3]
  intro k
  exact (key k).1

/-- Boundary of an eventually periodic `v`: cutoff `2S`, period `2p`.
    Even positions are white, odd positions carry `¬v`, so a period `p` in `v` from `S` becomes a
    period `2p` in the boundary from `2S`. -/
theorem boundaryOfFree_eventually (v : Nat → Bool) (S p : Nat) (hp : 0 < p)
    (hv : ∀ s, S ≤ s → v (s + p) = v s) :
    ∀ t, 2 * S ≤ t → boundaryOfFree (fun i => !v i) (t + 2 * p)
      = boundaryOfFree (fun i => !v i) t := by
  intro t ht
  unfold boundaryOfFree
  have hpar : (t + 2 * p) % 2 = t % 2 := by omega
  rw [hpar]
  by_cases he : t % 2 = 0
  · rw [if_pos he, if_pos he]
  · rw [if_neg he, if_neg he]
    have hdiv : (t + 2 * p) / 2 = t / 2 + p := by omega
    rw [hdiv]
    exact congrArg (fun b => !b) (hv (t / 2) (by omega))

/-! ### Implementation-facing state space

`Word T P` is the sampled data of one reconstruction column on `0 … T+P-1`; `State T P` is two adjacent
columns. The depth transition `stepState` is the map `F` of the specification.

The acceptance statement is exactly `F (S_k) = S_{k+1}`. Its proof has two substantive sample cases: an
interior index uses the reconstruction recurrence directly; the last sample `i = T+P-1` uses the
recurrence plus the periodic wrap, replacing `R (T+P)` by `R T`. No pigeonhole, no collision witness, no
recurrence-of-pattern claim, and no genuine-driver conclusion belongs in that theorem.

Assumption roles are distinct and must not be conflated:
* `0 < P` — nonempty sample domain and a valid wrap index (`T < T+P`);
* common temporal periodicity from `T` — justifies replacing `R (T+P)` by `R T`;
* reconstruction recurrence — identifies the computed second word with `R_{k+2}`.
-/

/-- Sampled data of one reconstruction column on `0 … T+P-1`. -/
abbrev Word (T P : Nat) := Fin (T + P) → Bool

/-- Two adjacent sampled columns. Two are necessary: the depth recurrence reads both `R_k` and `R_{k+1}`. -/
abbrev ColState (T P : Nat) := Word T P × Word T P

/-- Successor on sample indices. The wrap goes to `T`, **not** to `0`, unless `T = 0`.
    `hP : 0 < P` is what makes the wrap target `T` a valid index. -/
def sigma (T P : Nat) (hP : 0 < P) (i : Fin (T + P)) : Fin (T + P) :=
  if h : i.val + 1 < T + P then ⟨i.val + 1, h⟩ else ⟨T, by omega⟩

/-- The sample domain is nonempty when `P > 0`. -/
theorem N_pos (T P : Nat) (hP : 0 < P) : 0 < T + P := by omega

/-- The wrap target is a valid index when `P > 0`. -/
theorem T_lt_N (T P : Nat) (hP : 0 < P) : T < T + P := by omega

/-- Interior step. -/
theorem sigma_interior (T P : Nat) (hP : 0 < P) (i : Fin (T + P)) (h : i.val + 1 < T + P) :
    (sigma T P hP i).val = i.val + 1 := by
  unfold sigma
  rw [dif_pos h]

/-- The last sample wraps to `T`. -/
theorem sigma_last (T P : Nat) (hP : 0 < P) (i : Fin (T + P)) (h : ¬ i.val + 1 < T + P) :
    (sigma T P hP i).val = T := by
  unfold sigma
  rw [dif_neg h]

/-- The depth transition `F (u, v) = (v, w)` with `w i = v (σ i) ⊕ (v i ∨ u i)`. -/
def stepState (T P : Nat) (hP : 0 < P) (S : ColState T P) : ColState T P :=
  (S.2, fun i => xor (S.2 (sigma T P hP i)) (S.2 i || S.1 i))

/-- The sampled state extracted from a real reconstruction orbit. -/
def colStateOf (a : Nat → Bool) (T P : Nat) (k : Nat) : ColState T P :=
  (fun i => recon a k i.val, fun i => recon a (k + 1) i.val)

/-- **Sampled correspondence `stepState (S_k) = S_{k+1}`.**

Pointwise on the stored indices; the all-time decoder is NOT needed for this. The first component is
immediate. The second requires

    R_{k+1} (σ i) ⊕ (R_{k+1} i ∨ R_k i) = R_{k+2} i

* interior index: `sigma_interior` gives `σ i = i+1`, so this is the recurrence `recon_two`;
* last index: `sigma_last` gives `σ i = T`; from `¬ i+1 < T+P` and `i < T+P` we get `i+1 = T+P`, and
  the common tail-period hypothesis replaces `R (T+P)` by `R T`, after which the same recurrence applies.

Uses `hP` only through `sigma`; the periodicity hypothesis only in the last case. -/
theorem stepState_corresponds (T P : Nat) (hP : 0 < P) (a : Nat → Bool)
    (hper : ∀ t, T ≤ t → a (t + P) = a t) (k : Nat) :
    stepState T P hP (colStateOf a T P k) = colStateOf a T P (k + 1) := by
  refine Prod.ext ?_ ?_
  · rfl
  · funext i
    show xor (recon a (k + 1) (sigma T P hP i).val)
          (recon a (k + 1) i.val || recon a k i.val)
        = recon a (k + 2) i.val
    rw [recon_two]
    by_cases h : i.val + 1 < T + P
    · rw [sigma_interior T P hP i h]
    · rw [sigma_last T P hP i h]
      have hlast : i.val + 1 = T + P := by
        have hi := i.isLt
        omega
      have hT : recon a (k + 1) (T + P) = recon a (k + 1) T :=
        recon_tail_periodic a T P hper (k + 1) T (by omega)
      rw [hlast, hT]

/-- **Generic collision propagation.** Deterministic evolution alone: no injectivity, no choice, no
    finite state space, no reconstruction.

    The induction step is exactly `S (μ+q+1) = F (S (μ+q)) = F (S (ν+q)) = S (ν+q+1)`.

    Note `μ < ν` is NOT required. That becomes necessary only when turning a collision into a
    *positive* depth period. -/
theorem collision_propagates {α : Type} (F : α → α) (S : Nat → α)
    (hstep : ∀ k, F (S k) = S (k + 1))
    {μ ν : Nat} (hcollision : S μ = S ν) :
    ∀ q, S (μ + q) = S (ν + q) := by
  intro q
  induction q with
  | zero => simpa using hcollision
  | succ q ih =>
      simpa only [Nat.add_succ] using
        ((hstep (μ + q)).symm.trans
          ((congrArg F ih).trans (hstep (ν + q))))

/-- Specialisation to the reconstruction orbit. All reconstruction-specific reasoning is discharged by
    `stepState_corresponds`; the propagation itself stays generic. -/
theorem stepState_collision_propagates (T P : Nat) (hP : 0 < P) (a : Nat → Bool)
    (hper : ∀ t, T ≤ t → a (t + P) = a t)
    {μ ν : Nat} (h : colStateOf a T P μ = colStateOf a T P ν) :
    ∀ q, colStateOf a T P (μ + q) = colStateOf a T P (ν + q) :=
  collision_propagates (stepState T P hP) (colStateOf a T P)
    (stepState_corresponds T P hP a hper) h

/-- Positive depth period from a collision with `μ < ν`. `d = ν - μ > 0`. -/
theorem stepState_periodic_tail (T P : Nat) (hP : 0 < P) (a : Nat → Bool)
    (hper : ∀ t, T ≤ t → a (t + P) = a t)
    {μ ν : Nat} (hμν : μ < ν) (h : colStateOf a T P μ = colStateOf a T P ν) :
    ∃ d, 0 < d ∧ ∀ k, μ ≤ k → colStateOf a T P (k + d) = colStateOf a T P k := by
  refine ⟨ν - μ, by omega, ?_⟩
  intro k hk
  have hk' : k = μ + (k - μ) := by omega
  have hd : μ + (k - μ) + (ν - μ) = ν + (k - μ) := by omega
  rw [hk', hd]
  exact (stepState_collision_propagates T P hP a hper h (k - μ)).symm

end Rule30FrontierSelectability

#check @Rule30FrontierSelectability.collision_propagates
#check @Rule30FrontierSelectability.stepState_collision_propagates
#check @Rule30FrontierSelectability.stepState_periodic_tail
#print axioms Rule30FrontierSelectability.collision_propagates
#print axioms Rule30FrontierSelectability.stepState_collision_propagates
#print axioms Rule30FrontierSelectability.stepState_periodic_tail