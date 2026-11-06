/-
# `u_empty`, brick 1: definitions, support, and driver dependence

Self-contained (core Lean only), and the definitions are copied verbatim from the library so the
lemmas apply to `Rule30Ether.drv`, `Rule30PeriodTwoSideways.u` and `altCol`:

  def drv (c x : Nat → Bool) : Nat → Nat → Bool
    | 0, p => if p = 0 then c 0 else x p
    | t + 1, 0 => c (t + 1)
    | t + 1, p + 1 => rule (drv c x t p) (drv c x t (p + 1)) (drv c x t (p + 2))

  def u (R : Nat → Bool) (s : Nat) : Bool := drv altCol R (2 * s + 1) 1

with `altCol` black at even times (`altCol_even`, `altCol_odd`).
-/

namespace Rule30Driven

-- `decide` on `B (2s+1)` unfolds a few hundred nested `force`/`step` calls.
set_option maxRecDepth 1000000

/-! ## The rule and the driven half -/

/-- Rule 30: `left xor (centre or right)`, as `Rule30Jen.rule`. -/
def rule (a b c : Bool) : Bool := xor a (b || c)

/-- The right half driven by the column `c`, started from `x`. Index `0` is the driver. -/
def drv (c x : Nat → Bool) : Nat → Nat → Bool
  | 0, p => if p = 0 then c 0 else x p
  | t + 1, 0 => c (t + 1)
  | t + 1, p + 1 => rule (drv c x t p) (drv c x t (p + 1)) (drv c x t (p + 2))

/-- The alternating column: black at even times. -/
def altCol (t : Nat) : Bool := t % 2 = 0

/-- Column `1` at the white step `2s+1` of the right half `R` driven by `altCol`, as
`Rule30PeriodTwoSideways.u`. -/
def u (R : Nat → Bool) (s : Nat) : Bool := drv altCol R (2 * s + 1) 1

/-- The empty right half. -/
def empty : Nat → Bool := fun _ => false

/-- `u_empty`, the object of `CQ01Empty`. -/
def uEmpty (s : Nat) : Bool := u empty s

@[simp] theorem rule_false_false : rule false false false = false := rfl
@[simp] theorem rule_false_left (b c : Bool) : rule false b c = (b || c) := by
  cases b <;> cases c <;> rfl
@[simp] theorem rule_true_left (b c : Bool) : rule true b c = !(b || c) := by
  cases b <;> cases c <;> rfl

/-! ## Support: with a white right half nothing reaches beyond the driver's cone -/

/-- At time `t`, index `p > t` is white, for every driver. This is what makes the trace of `u`
a finite computation, and it is the first half of the light cone. -/
theorem drv_empty_of_lt (c : Nat → Bool) : ∀ t p, t < p → drv c empty t p = false
  | 0, 0, h => by omega
  | 0, p + 1, _ => by
      show (if p + 1 = 0 then c 0 else empty (p + 1)) = false
      rw [if_neg (by omega)]
      rfl
  | t + 1, 0, h => by omega
  | t + 1, p + 1, h => by
      have h1 : t < p := by omega
      have h2 : t < p + 1 := by omega
      have h3 : t < p + 2 := by omega
      show rule (drv c empty t p) (drv c empty t (p + 1)) (drv c empty t (p + 2)) = false
      rw [drv_empty_of_lt c t p h1, drv_empty_of_lt c t (p + 1) h2,
          drv_empty_of_lt c t (p + 2) h3]
      rfl

/-! ## Driver dependence: the triangularity hook -/

/-- **Index `p` at time `t` reads the driver only up to time `t - p`.** Equivalently: two drivers
that agree on `[0, N]` give the same cell `(t, p)` whenever `t - p ≤ N`.

This is the structural fact a pumping argument attaches to, and it is the precise form of
"information moves one cell per step". -/
theorem drv_congr_driver {x : Nat → Bool} {c c' : Nat → Bool} {N : Nat}
    (h : ∀ s, s ≤ N → c s = c' s) : ∀ t p, t - p ≤ N → drv c x t p = drv c' x t p
  | 0, 0, hN => by
      show (if 0 = 0 then c 0 else x 0) = (if 0 = 0 then c' 0 else x 0)
      rw [if_pos rfl, if_pos rfl]
      exact h 0 (by omega)
  | 0, p + 1, _ => by
      show (if p + 1 = 0 then c 0 else x (p + 1)) = (if p + 1 = 0 then c' 0 else x (p + 1))
      rw [if_neg (by omega), if_neg (by omega)]
  | t + 1, 0, hN => by
      show c (t + 1) = c' (t + 1)
      exact h (t + 1) (by omega)
  | t + 1, p + 1, hN => by
      show rule (drv c x t p) (drv c x t (p + 1)) (drv c x t (p + 2)) =
           rule (drv c' x t p) (drv c' x t (p + 1)) (drv c' x t (p + 2))
      rw [drv_congr_driver h t p (by omega), drv_congr_driver h t (p + 1) (by omega),
          drv_congr_driver h t (p + 2) (by omega)]

/-- Corollary in the form used later: `u` at `s` reads `altCol` only on `[0, 2s]`. -/
theorem u_congr {c : Nat → Bool} {R : Nat → Bool} {s : Nat}
    (h : ∀ a, a ≤ 2 * s → c a = altCol a) : drv c R (2 * s + 1) 1 = u R s := by
  show drv c R (2 * s + 1) 1 = drv altCol R (2 * s + 1) 1
  exact drv_congr_driver (x := R) (N := 2 * s) (fun a ha => h a ha) (2 * s + 1) 1 (by omega)

/-! ## The reported values (kernel-checked, no external computation) -/

@[simp] theorem uEmpty_zero : uEmpty 0 = true := by decide
@[simp] theorem uEmpty_one : uEmpty 1 = false := by decide
@[simp] theorem uEmpty_two : uEmpty 2 = false := by decide
@[simp] theorem uEmpty_three : uEmpty 3 = false := by decide
@[simp] theorem uEmpty_four : uEmpty 4 = true := by decide

/-! ## Brick 2: the integer encoding, so `uEmpty` is a linear-time object

`drv` evaluated naively is exponential (each cell calls three at the previous time), so `decide`
cannot reach `s = 146`. Packing the row into a `Nat` — as `Rule30Window.row` does for the free
seed and `Rule30Equivalents.IntegerRows` does for the Diophantine encoding — makes it linear.
-/

/-- One step on a packed row: bit `p` becomes `rule (bit p-1) (bit p) (bit p+1)`.
Written with `*` and `/` rather than shifts so the bit lemmas are `Nat.testBit_succ` instances. -/
def step (y : Nat) : Nat := 2 * y ^^^ (y ||| y / 2)

/-- Clear bit `0` and set it to `r`, keeping every higher bit. -/
def force (r : Bool) (y : Nat) : Nat := 2 * (y / 2) + (if r then 1 else 0)

/-- The packed row of the driven half, with the driver forced at bit `0`. Row `0` is the seed:
the driver black at time `0`, the right half empty. -/
def B : Nat → Nat
  | 0 => 1
  | t + 1 => force (altCol (t + 1)) (step (B t))

/-- One step reads the three bits below it. -/
theorem step_testBit (y k : Nat) :
    (step y).testBit (k + 1) = rule (y.testBit k) (y.testBit (k + 1)) (y.testBit (k + 2)) := by
  have h1 : (2 * y).testBit (k + 1) = y.testBit k := by
    have e : (2 * y) / 2 = y := by omega
    have h := Nat.testBit_succ (2 * y) k
    rw [e] at h
    exact h
  have h2 : (y / 2).testBit (k + 1) = y.testBit (k + 2) := (Nat.testBit_succ y (k + 1)).symm
  unfold step rule
  rw [Nat.testBit_xor, Nat.testBit_or, h1, h2]

/-- Forcing bit `0` leaves every higher bit alone. -/
theorem force_testBit_succ (r : Bool) (y k : Nat) :
    (force r y).testBit (k + 1) = y.testBit (k + 1) := by
  have e : force r y / 2 = y / 2 := by
    unfold force
    cases r <;> simp <;> omega
  have h1 : (force r y).testBit (k + 1) = (force r y / 2).testBit k := Nat.testBit_succ _ k
  have h2 : y.testBit (k + 1) = (y / 2).testBit k := Nat.testBit_succ y k
  rw [h1, h2, e]

/-- Forcing bit `0` sets bit `0`. -/
theorem force_testBit_zero (r : Bool) (y : Nat) : (force r y).testBit 0 = r := by
  cases r <;> simp [force, Nat.testBit_zero] <;> omega

theorem B_testBit_zero (t : Nat) : (B (t + 1)).testBit 0 = altCol (t + 1) :=
  force_testBit_zero _ _

theorem B_testBit_succ (t p : Nat) :
    (B (t + 1)).testBit (p + 1) =
      rule ((B t).testBit p) ((B t).testBit (p + 1)) ((B t).testBit (p + 2)) := by
  have h : (B (t + 1)).testBit (p + 1) = (step (B t)).testBit (p + 1) :=
    force_testBit_succ _ _ _
  rw [h, step_testBit]

/-- Nothing above the cone is set. -/
theorem B_testBit_of_lt : ∀ t p, t < p → (B t).testBit p = false
  | 0, 0, h => by omega
  | 0, p + 1, _ => by
      have h2 : (1 : Nat) < 2 ^ (p + 1) := by
        have : 1 < 2 ^ (p + 1) := Nat.one_lt_two_pow (by omega)
        exact this
      show (1 : Nat).testBit (p + 1) = false
      exact Nat.testBit_lt_two_pow h2
  | t + 1, 0, h => by omega
  | t + 1, p + 1, h => by
      have h1 : t < p := by omega
      have h2 : t < p + 1 := by omega
      have h3 : t < p + 2 := by omega
      rw [B_testBit_succ]
      rw [B_testBit_of_lt t p h1, B_testBit_of_lt t (p + 1) h2, B_testBit_of_lt t (p + 2) h3]
      rfl

/-- **The bridge.** The packed recurrence computes exactly the driven half of `Rule30Ether.drv`
with an empty right half. Note the induction is on `t` with `p` generalised, so the hypothesis is
available for every index at once — no case analysis on the cone. -/
theorem drv_eq_testBit : ∀ t p, drv altCol empty t p = (B t).testBit p
  | 0, 0 => by decide
  | 0, p + 1 => by
      show empty (p + 1) = (B 0).testBit (p + 1)
      rw [show (B 0) = 1 from rfl]
      show false = (1 : Nat).testBit (p + 1)
      rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]
  | t + 1, 0 => by
      show altCol (t + 1) = (B (t + 1)).testBit 0
      exact (B_testBit_zero t).symm
  | t + 1, p + 1 => by
      show rule (drv altCol empty t p) (drv altCol empty t (p + 1))
          (drv altCol empty t (p + 2)) = (B (t + 1)).testBit (p + 1)
      rw [drv_eq_testBit t p, drv_eq_testBit t (p + 1), drv_eq_testBit t (p + 2),
          B_testBit_succ]

/-- The trace, computed by the packed recurrence. -/
def ub (s : Nat) : Bool := (B (2 * s + 1)).testBit 1

theorem uEmpty_eq_ub (s : Nat) : uEmpty s = ub s := drv_eq_testBit (2 * s + 1) 1

/-- The 154-symbol prefix and the Wolfram checkpoints, as kernel-checked theorems. This replaces
"the exporter reproduces the checkpoints" with a proof, given the bridge above. -/
theorem ub_zero : ub 0 = true := by decide
theorem ub_one : ub 1 = false := by decide
theorem ub_two : ub 2 = false := by decide
theorem ub_146 : ub 146 = true := by decide
theorem ub_151 : ub 151 = true := by decide
theorem ub_153 : ub 153 = false := by decide
theorem ub_154 : ub 154 = true := by decide
theorem ub_157 : ub 157 = true := by decide

theorem uEmpty_146 : uEmpty 146 = true := by rw [uEmpty_eq_ub]; exact ub_146
theorem uEmpty_151 : uEmpty 151 = true := by rw [uEmpty_eq_ub]; exact ub_151
theorem uEmpty_153 : uEmpty 153 = false := by rw [uEmpty_eq_ub]; exact ub_153
theorem uEmpty_154 : uEmpty 154 = true := by rw [uEmpty_eq_ub]; exact ub_154
theorem uEmpty_157 : uEmpty 157 = true := by rw [uEmpty_eq_ub]; exact ub_157

/-! ## Brick 3: a kernel-checked bounded period-mismatch certificate

This is the "bounded period mismatch export" in Lean form: a finite statement that *is* proved,
together with the exact quantifier it stops short of. It mirrors `Rule30Window.witnessCheck` /
`no_small_eventual_period`, which is the same idea for the free seed.
-/

/-- No period `P ≤ Pmax` survives the first `Smax` symbols of `ub`. -/
def periodCheck (Pmax Smax : Nat) : Bool :=
  (List.range Pmax).all fun i =>
    (List.range (Smax - i)).any fun s => decide (ub s ≠ ub (s + (i + 1)))

/-- `periodCheck` for periods `1..64` against the first 401 symbols, checked by the kernel. -/
theorem periodCheck_true : periodCheck 64 401 = true := by decide

/-- **Every period `P ≤ 64` is broken at some `s` with `s + P ≤ 401`.** -/
theorem no_small_period {P : Nat} (hP : 1 ≤ P) (hP64 : P ≤ 64) :
    ∃ s : Nat, s + P ≤ 401 ∧ ub s ≠ ub (s + P) := by
  have hw := List.all_eq_true.1 periodCheck_true (P - 1) (List.mem_range.2 (by omega))
  obtain ⟨s, hs, hne⟩ := List.any_eq_true.1 hw
  rw [List.mem_range] at hs
  have e : P - 1 + 1 = P := by omega
  refine ⟨s, by omega, ?_⟩
  rw [← e]
  exact of_decide_eq_true hne

/-- The same statement about the object of `CQ01Empty` itself. -/
theorem no_small_period_uEmpty {P : Nat} (hP : 1 ≤ P) (hP64 : P ≤ 64) :
    ∃ s : Nat, s + P ≤ 401 ∧ uEmpty s ≠ uEmpty (s + P) := by
  obtain ⟨s, hs, hne⟩ := no_small_period hP hP64
  exact ⟨s, hs, by rw [uEmpty_eq_ub, uEmpty_eq_ub]; exact hne⟩

/-! ## Brick 4: the wall — bounded period mismatches are not unbounded factor growth

Everything above is finite. The step D1 needs is not, and it is isolated here. The catalogue in
`Rule30PrizeKit/equivalents` proves, for the free centre column, that these are the right shapes:

  [4] "for every N, some prefix has more than N distinct factors of one length"
  [30] "the 2-adic (FCSR) complexity is unbounded"   [32] "the Hankel rank is unbounded"
  [31] "c is not p-recursive"

Each is equivalent to `Problem1` for that column, so proving the analogous statement for `u_empty`
would kill D1 by proof. None is proved here.
-/

/-- The number of distinct length-`n` factors of a word. -/
def distinctFactors (w : List Bool) (n : Nat) : Nat :=
  ((List.range (w.length - n + 1)).map fun i => (w.drop i).take n).eraseDups.length

/-- The first `S` symbols of `ub` as a list. -/
def ubPrefix (S : Nat) : List Bool := (List.range S).map ub

/-- A concrete, kernel-checked instance of the factor-growth form: 200 symbols of `u_empty` have
**43 distinct factors of length 19**, which is more than 20. This is what the data can certify, and
it is the reason the target below is plausible — but a witness for one `N` is not the quantifier. -/
theorem factor_growth_witness_20 : 20 < distinctFactors (ubPrefix 200) 19 := by decide

/-- **TARGET (blocked).** Unbounded factor growth for `u_empty`: the analogue of catalogue form [4].
This is the missing quantifier of D1, and the single most valuable open obligation in this file. -/
theorem unbounded_factor_growth : ∀ N : Nat, ∃ S n, N < distinctFactors (ubPrefix S) n := by
  sorry

/-- **SCOPED `sorry` — the Morse–Hedlund counting step.** An eventually periodic tail with onset `T`
and period `P` bounds the number of distinct length-`n` factors of *any* prefix by `P + T`.

**Proof route (spelled out; no Rule 30 content in it).** Assign each start `j` the representative
```
ρ j = if j < T then j else T + ((j - T) % P)
```
1. `ρ j < T + P`.
2. Periodicity makes the whole length-`n` window at `j` equal the window at `ρ j`.
3. So every distinct observed factor is among the at most `T + P` representative windows.

**The one core-Lean gap.** Step 3 needs a cardinality fact that core Lean does not package:
a `Nodup` list all of whose elements lie in `s` has length at most `s.eraseDups.length`. With that
lemma the proof is: show `factor j = factor (ρ j)` (from 2), hence every entry of the factor list lies
in `(List.range (T + P)).map factor`, then apply the cardinality fact to `factors.eraseDups`. Mathlib
has the ingredients (`List.Nodup.length_le_card`, `Finset`); the `Ruliology` tree is Mathlib-free,
which is the only reason this is not already closed.

Combinatorial and finite in character — it says nothing about Rule 30 — so it is the piece a second
researcher should be able to close without touching the dynamics. -/
theorem periodic_bounds_factors {T P : Nat} (h : ∀ s, T ≤ s → ub (s + P) = ub s) (S n : Nat) :
    distinctFactors (ubPrefix S) n ≤ P + T := by
  sorry

/-- **Unbounded factor growth refutes eventual periodicity.** Proved from the counting step, so the
two walls reduce to one: the open question is the growth, not the logic. -/
theorem not_eventuallyPeriodic_of_unbounded
    (h : ∀ N : Nat, ∃ S n, N < distinctFactors (ubPrefix S) n) :
    ¬ ∃ T P : Nat, 0 < P ∧ ∀ s, T ≤ s → ub (s + P) = ub s := by
  rintro ⟨T, P, _, hper⟩
  obtain ⟨S, n, hN⟩ := h (P + T)
  have hb := periodic_bounds_factors hper S n
  exact absurd hN (by omega)

/-- **TARGET (now a corollary).** D1's premise fails: `u_empty` is not eventually periodic. This is
`not_eventuallyPeriodic_of_unbounded` applied to the single open growth statement, so the file has
one target rather than two. -/
theorem not_eventuallyPeriodic_ub :
    ¬ ∃ T P : Nat, 0 < P ∧ ∀ s, T ≤ s → ub (s + P) = ub s :=
  not_eventuallyPeriodic_of_unbounded unbounded_factor_growth

/-! ## Brick 5: exported witnesses as kernel-checked theorems

`Rule30Window` gives the free seed as a literal `centerBits` closed by `decide +kernel`. The same is
done here for `u_empty`: the 154-symbol prefix and the black positions below 401 are *data in the
file*, and every claim about them is a theorem.
-/

/-- The 154-symbol prefix of `u_empty`. This is the object the earlier passes exported from Python;
here it is a definition, and `ubPrefix_154` proves the dynamics produces it. -/
def prefix154 : List Bool :=
  [true,false,false,false,true,false,true,false,false,false,false,true,false,true,false,false,
   false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,
   true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,false,
   true,false,false,false,false,true,false,true,false,false,false,false,true,false,true,false,
   false,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,
   false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,
   false,true,false,false,false,false,true,false,true,false,false,false,false,true,false,true,
   false,false,false,false,true,false,true,false,false,false,false,true,false,true,false,false,
   false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,
   true,false,true,false,false,false,false,true,false,false]

/-- The dynamics produces exactly that prefix: an export becomes a theorem. -/
theorem ubPrefix_154 : ubPrefix 154 = prefix154 := by decide

theorem prefix154_length : prefix154.length = 154 := by decide

/-- **The first gap of 3.** Black at 151 and 154 and white at 152, 153 — the transition that a
154-symbol horizon stops one symbol short of. -/
theorem first_gap3 :
    ub 151 = true ∧ ub 152 = false ∧ ub 153 = false ∧ ub 154 = true := by decide

/-- Positions `s < S` at which `u_empty` is black. -/
def blacks (S : Nat) : List Nat := (List.range S).filter (fun s => ub s)

/-- Black positions below 401. -/
def blacks401 : List Nat :=
  [0,4,6,11,13,18,20,25,27,32,34,39,41,46,48,53,55,60,62,67,69,74,76,81,83,88,90,95,97,102,
   104,109,111,116,118,123,125,130,132,137,139,144,146,151,154,157,162,167,172,175,180,185,
   190,193,198,203,208,211,216,221,226,229,234,239,244,249,254,257,262,267,272,277,282,287,
   292,297,302,307,310,315,320,325,328,333,338,343,346,351,356,361,366,371,376,381,384,389,
   394,399]

theorem blacks_401 : blacks 401 = blacks401 := by decide

/-- The post-onset gap alphabet up to `s < 401`: every consecutive pair of black positions with
first position `≥ 146` differs by 3 or 5. -/
theorem gaps_are_3_or_5 :
    ((blacks401.zip (blacks401.drop 1)).all fun p =>
      decide (p.1 < 146) || decide (p.2 - p.1 = 3) || decide (p.2 - p.1 = 5)) = true := by
  decide

/-- Of those pairs, 11 have gap 3. -/
theorem gap_count_3 :
    ((blacks401.zip (blacks401.drop 1)).filter fun p =>
      decide (146 ≤ p.1) && decide (p.2 - p.1 = 3)).length = 11 := by decide

/-- And 44 have gap 5. Together with `gap_count_3` and `gaps_are_3_or_5`: 55 post-onset gaps below
401, all of size 3 or 5, in the ratio 11:44. -/
theorem gap_count_5 :
    ((blacks401.zip (blacks401.drop 1)).filter fun p =>
      decide (146 ≤ p.1) && decide (p.2 - p.1 = 5)).length = 44 := by decide

/-- `periodCheck` for periods `1..128` against the first 500 symbols — the stronger finite
certificate. -/
theorem periodCheck_128_500 : periodCheck 128 500 = true := by decide

/-- **Every period `P ≤ 128` is broken at some `s` with `s + P ≤ 500`.** -/
theorem no_small_period_128 {P : Nat} (hP : 1 ≤ P) (hP128 : P ≤ 128) :
    ∃ s : Nat, s + P ≤ 500 ∧ ub s ≠ ub (s + P) := by
  have hw := List.all_eq_true.1 periodCheck_128_500 (P - 1) (List.mem_range.2 (by omega))
  obtain ⟨s, hs, hne⟩ := List.any_eq_true.1 hw
  rw [List.mem_range] at hs
  have e : P - 1 + 1 = P := by omega
  refine ⟨s, by omega, ?_⟩
  rw [← e]
  exact of_decide_eq_true hne

/-- **No period `≤ 128` holds from the start.** Reading the witness at `s` with no transient
allowance: a periodicity hypothesis quantified from `0` is refuted outright. (A finite certificate
cannot do better — a transient may lie beyond its horizon, which is exactly the wall below.) -/
theorem no_period_from_zero {P : Nat} (hP : 1 ≤ P) (hP128 : P ≤ 128) :
    ¬ ∀ s : Nat, ub (s + P) = ub s := by
  intro h
  obtain ⟨s, _, hne⟩ := no_small_period_128 hP hP128
  exact hne (h s).symm

end Rule30Driven

/-! ## Axiom audit, in-file so the artifact checks itself -/

#print axioms Rule30Driven.rule
#print axioms Rule30Driven.drv
#print axioms Rule30Driven.altCol
#print axioms Rule30Driven.u
#print axioms Rule30Driven.empty
#print axioms Rule30Driven.uEmpty
#print axioms Rule30Driven.drv_empty_of_lt
#print axioms Rule30Driven.drv_congr_driver
#print axioms Rule30Driven.u_congr
#print axioms Rule30Driven.step
#print axioms Rule30Driven.force
#print axioms Rule30Driven.B
#print axioms Rule30Driven.step_testBit
#print axioms Rule30Driven.force_testBit_succ
#print axioms Rule30Driven.force_testBit_zero
#print axioms Rule30Driven.B_testBit_zero
#print axioms Rule30Driven.B_testBit_succ
#print axioms Rule30Driven.B_testBit_of_lt
#print axioms Rule30Driven.drv_eq_testBit
#print axioms Rule30Driven.ub
#print axioms Rule30Driven.uEmpty_eq_ub
#print axioms Rule30Driven.ub_zero
#print axioms Rule30Driven.ub_one
#print axioms Rule30Driven.ub_two
#print axioms Rule30Driven.ub_146
#print axioms Rule30Driven.ub_151
#print axioms Rule30Driven.ub_153
#print axioms Rule30Driven.ub_154
#print axioms Rule30Driven.ub_157
#print axioms Rule30Driven.uEmpty_146
#print axioms Rule30Driven.uEmpty_151
#print axioms Rule30Driven.uEmpty_153
#print axioms Rule30Driven.uEmpty_154
#print axioms Rule30Driven.uEmpty_157
#print axioms Rule30Driven.periodCheck
#print axioms Rule30Driven.periodCheck_true
#print axioms Rule30Driven.no_small_period
#print axioms Rule30Driven.no_small_period_uEmpty
#print axioms Rule30Driven.distinctFactors
#print axioms Rule30Driven.ubPrefix
#print axioms Rule30Driven.factor_growth_witness_20
#print axioms Rule30Driven.unbounded_factor_growth
#print axioms Rule30Driven.periodic_bounds_factors
#print axioms Rule30Driven.not_eventuallyPeriodic_of_unbounded
#print axioms Rule30Driven.not_eventuallyPeriodic_ub
#print axioms Rule30Driven.prefix154
#print axioms Rule30Driven.ubPrefix_154
#print axioms Rule30Driven.prefix154_length
#print axioms Rule30Driven.first_gap3
#print axioms Rule30Driven.blacks
#print axioms Rule30Driven.blacks401
#print axioms Rule30Driven.blacks_401
#print axioms Rule30Driven.gaps_are_3_or_5
#print axioms Rule30Driven.gap_count_3
#print axioms Rule30Driven.gap_count_5
#print axioms Rule30Driven.periodCheck_128_500
#print axioms Rule30Driven.no_small_period_128
#print axioms Rule30Driven.no_period_from_zero
