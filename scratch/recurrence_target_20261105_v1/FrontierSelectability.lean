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

/-- **Selection.** Any desired output at depth `2n+1` (time 1) is realised by changing only free bit
    `n`, while every output at depth `≤ 2n` is preserved.

    Construction: provisional `x0 = x[n := 0]` gives `R0`; set `b := R0 ⊕ target`;
    `y = x[n := b]`. Then L2 gives `R0 ⊕ R_y = 0 ⊕ b = R0 ⊕ target`, and left cancellation
    yields `R_y = target`. Preservation is L1 for `k ≤ 2n`, and `y` agrees with `x` below `n`. -/
theorem select_next_output (x : Nat → Bool) (n : Nat) (target : Bool) :
    ∃ y : Nat → Bool,
      (∀ i, i ≠ n → y i = x i) ∧
      (∀ k, k ≤ 2 * n → recon (boundaryOfFree y) k 1 = recon (boundaryOfFree x) k 1) ∧
      recon (boundaryOfFree y) (2 * n + 1) 1 = target := by
  let x0 : Nat → Bool := setFree x n false
  let R0 : Bool := recon (boundaryOfFree x0) (2 * n + 1) 1
  let b : Bool := xor R0 target
  let y : Nat → Bool := setFree x n b
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i hi
    exact setFree_of_ne x n b hi
  · intro k hk
    exact recon_free_preserved y x n (fun i hi => setFree_of_ne x n b (by omega)) k hk
  · have hagree : ∀ i, i < n → x0 i = y i := by
      intro i hi
      exact (setFree_of_ne x n false (by omega)).trans (setFree_of_ne x n b (by omega)).symm
    have h := recon_free_cancel x0 y n hagree
    have hx0n : x0 n = false := setFree_self x n false
    have hyn : y n = b := setFree_self x n b
    rw [hx0n, hyn] at h
    have hfb : xor false b = b := by cases b <;> rfl
    rw [hfb] at h
    exact xor_left_cancel R0 _ target h

/-- The zero-cutoff safety invariant. Triple start `j` runs from `1`, matching the original
    `Occurs010` offset: index `0` is never the start of a checked window. -/
def Safe (n : Nat) (x : Nat → Bool) : Prop :=
  ∀ j, 1 ≤ j → j + 2 ≤ 2 * n →
    (recon (boundaryOfFree x) j 1, recon (boundaryOfFree x) (j + 1) 1,
      recon (boundaryOfFree x) (j + 2) 1) ≠ (false, true, false)

theorem safe_one (x : Nat → Bool) : Safe 1 x := by
  intro j hj h2
  omega

end Rule30FrontierSelectability

#check @Rule30FrontierSelectability.recon_locality
#check @Rule30FrontierSelectability.recon_newest_cancel
#check @Rule30FrontierSelectability.recon_free_preserved
#check @Rule30FrontierSelectability.recon_free_cancel
#check @Rule30FrontierSelectability.select_next_output
#check @Rule30FrontierSelectability.safe_one
#print axioms Rule30FrontierSelectability.recon_free_preserved
#print axioms Rule30FrontierSelectability.recon_free_cancel
#print axioms Rule30FrontierSelectability.select_next_output
#print axioms Rule30FrontierSelectability.safe_one