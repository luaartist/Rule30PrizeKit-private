import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Workstream 5: Center Frequency Discrepancy Ledger ($D_N, E_n$), Coprimality Period-Minimality ($\gcd(389, 728) = 1$), and the `729 = 1 + 728` Orbit vs Fixed-Point Dichotomy

Certifies in Lean 4 (`0 sorryAx`, `0 Classical.choice`):

1. **Dyadic Discrepancy & Scale-to-Scale Residual Algebra (`dyadic_density_increment_identity`)**:
   For $T_{n+1} = 4 T_n$, discrepancy $D_n = 2 A_n - T_n$, and scale-to-scale residual
   $E_n = D_{n+1} - 4 D_n$, proves the exact integer identity
   $$2 (A_{n+1} - 4 A_n) = E_n$$
   (which is the exact clearing-denominators form of $P_{n+1} - P_n = \frac{E_n}{8 T_n}$), and
   certifies the **arithmetic consistency** of the checkpoint ledger from
   `actual_rule30_center_frequency_check.csv` ($N = 16 \dots 65536$).
   *(Scope note: `certified_dyadic_checkpoint_ledger` verifies the discrepancy and residual identities
   on the literal checkpoint table `(N, A_N, D_N)` whose counts were obtained and cross-checked in the
   computational center-column run; it does not evaluate `Rule30.cell` up to $t = 65536$ inside the
   Lean kernel.)*
2. **Coprimality Route to Minimal Period $728$ (`coprime_389_728`, `no_proper_divisor_of_728_divides_389`)**:
   Since the 728-periodic control $\Theta(\neg u_{\mathrm{per7}})$ has $389$ ones per $728$-block and
   $\gcd(389, 728) = 1$, no proper divisor $p \mid 728$ ($1 \le p < 728$) can have $(728 / p) \mid 389$.
3. **The Two `729 = 1 + 728` Structures (`729_728_exploratory_research_note.md`)**:
   - Under the zero upper driver $0^{14}$, `zeroState14 = (0^14, 0^14)` is an exact fixed point
     (`stepDepthState14 zeroState14 = zeroState14`).
   - Under the periodic reference driver `aPer7Vec14`, the trajectory starting at `initState14` (`k = 0`)
     enters `iterDepthState14 1` (`k = 1`), returns to `iterDepthState14 1` at `k = 729` (`729 = 1 + 728`),
     has no early return to `iterDepthState14 1` on `k = 2 .. 728` (minimal period `728`), and never visits
     `initState14` on `k = 1 .. 728` or `zeroState14` on `k = 0 .. 728`. -/

namespace Ruliology.CenterFrequencyAnd729Ledger

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Discrepancy `D = 2 * A - T` over `Int`. -/
def discrepancy (T A : Int) : Int := 2 * A - T

/-- Scale-to-scale residual `E_n = D_{n+1} - 4 * D_n` when `T_{n+1} = 4 * T_n`. -/
def scaleResidual (T_n A_n A_next : Int) : Int :=
  discrepancy (4 * T_n) A_next - 4 * discrepancy T_n A_n

/-- **Exact Scale-to-Scale Residual Identity (`0 axioms`)**:
    When `T_{n+1} = 4 * T_n`, `D_{n+1} - 4 * D_n = 2 * (A_{n+1} - 4 * A_n)`.
    Dividing by `8 * T_n` yields `A_{n+1} / (4 * T_n) - A_n / T_n = E_n / (8 * T_n)`. -/
theorem scaleResidual_eq_two_mul_ones_excess (T_n A_n A_next : Int) :
    scaleResidual T_n A_n A_next = 2 * (A_next - 4 * A_n) := by
  unfold scaleResidual discrepancy
  omega

/-- Cross-multiplied form of `P_{n+1} - P_n = E_n / (8 * T_n)`:
    `2 * A_{n+1} - 8 * A_n = scaleResidual T_n A_n A_next`. -/
theorem dyadic_density_increment_identity (T_n A_n A_next : Int) :
    2 * A_next - 8 * A_n = scaleResidual T_n A_n A_next := by
  unfold scaleResidual discrepancy
  omega

/-- Checkpoint table from `actual_rule30_center_frequency_check.csv`:
    `(N, ones_A, discrepancy_D)` for `N = 4^(n+1)`, `n = 1..7`. -/
def dyadicCheckpoints : List (Int × Int × Int) :=
  [ (16, 9, 2),
    (64, 35, 6),
    (256, 135, 14),
    (1024, 490, -44),
    (4096, 2028, -40),
    (16384, 8277, 170),
    (65536, 32877, 218) ]

/-- Expected scale-to-scale residuals `E_n = D_{n+1} - 4 * D_n` for `n = 1..6`. -/
def expectedScaleResiduals : List Int :=
  [-2, -10, -100, 136, 330, -462]

/-- **Certified Dyadic Checkpoint & Residual Arithmetic Ledger (`0 sorryAx`, `0 Classical.choice`)**:
    Verifies the arithmetic identities `D_n = 2 * A_n - T_n` at all 7 supplied checkpoints
    `N = 16 .. 65536` and `E_n = D_{n+1} - 4 * D_n = [-2, -10, -100, 136, 330, -462]`.
    (Scope note: certifies arithmetic consistency of the checkpoint table `dyadicCheckpoints`,
    not an in-kernel evaluation of `Rule30.cell` up to `65536`.) -/
theorem certified_dyadic_checkpoint_ledger :
    (dyadicCheckpoints.all (fun (T, A, D) => decide (discrepancy T A = D))) = true ∧
    [ scaleResidual 16 9 35,
      scaleResidual 64 35 135,
      scaleResidual 256 135 490,
      scaleResidual 1024 490 2028,
      scaleResidual 4096 2028 8277,
      scaleResidual 16384 8277 32877 ] = expectedScaleResiduals := by
  decide

/-! ### 2. Coprimality Route to Minimal Period 728 (`gcd(389, 728) = 1`) -/

theorem coprime_389_728 : Nat.gcd 389 728 = 1 := by decide

/-- Tail-recursive scan over all `1 <= p < n` checking that every proper divisor of `728`
    fails to have `728 / p` divide `389`. -/
def checkProperDivisors728 : Nat → Bool
  | 0 => true
  | p + 1 =>
      (if 1 ≤ p && 728 % p == 0 then 389 % (728 / p) != 0 else true) &&
      checkProperDivisors728 p

/-- No proper divisor `p` of `728` (`1 <= p < 728`, `728 % p = 0`) can have `(728 / p)` divide the
    ones-count `389`, because `gcd(389, 728) = 1`. -/
theorem no_proper_divisor_of_728_divides_389 :
    checkProperDivisors728 728 = true := by
  decide

/-! ### 3. The Two `729 = 1 + 728` Structures on `DepthState14` -/

abbrev DepthVec14 := List Bool
abbrev DepthState14 := DepthVec14 × DepthVec14

def aPer7Vec14 : DepthVec14 :=
  [true, true, true, true, true, true, true, true, true, false, true, true, true, false]

def zeroVec14 : DepthVec14 := List.replicate 14 false

def zeroState14 : DepthState14 := (zeroVec14, zeroVec14)

def initState14 : DepthState14 := (zeroVec14, aPer7Vec14)

def rotL1 (v : DepthVec14) : DepthVec14 :=
  v.drop 1 ++ v.take 1

def stepVec14 (v0 v1 : DepthVec14) : DepthVec14 :=
  List.zipWith (fun u o => xor u o) (rotL1 v1) (List.zipWith (fun a b => a || b) v1 v0)

def stepDepthState14 (st : DepthState14) : DepthState14 :=
  (st.2, stepVec14 st.1 st.2)

def iterDepthState14 : Nat → DepthState14
  | 0 => initState14
  | k + 1 => stepDepthState14 (iterDepthState14 k)

/-- Iterate `stepDepthState14` `d` times from an arbitrary state `st`. -/
def iterStep14 : Nat → DepthState14 → DepthState14
  | 0, st => st
  | d + 1, st => stepDepthState14 (iterStep14 d st)

/-- Deterministic shift law: `iterDepthState14 (k + d) = iterStep14 d (iterDepthState14 k)`. -/
theorem iterDepthState14_add (k : Nat) :
    ∀ d : Nat, iterDepthState14 (k + d) = iterStep14 d (iterDepthState14 k)
  | 0 => rfl
  | d + 1 => by
      have hk : k + (d + 1) = (k + d) + 1 := by omega
      rw [hk, iterDepthState14, iterDepthState14_add k d, iterStep14]

/-- Single-pass `O(n)` orbit scan checking that:
    1. Every visited state along the `728`-step cycle (`k = 1 .. 728`) is distinct from both
       `initState14` (`k = 0`) and `zeroState14`, and
    2. Every intermediate cycle state after `k = 1` (`k = 2 .. 728`, where `isFirst = false`) is
       distinct from `st1 = iterDepthState14 1` (certifying no early return to `iterDepthState14 1`
       before `k = 729`). -/
def checkCycleDisjointAux (st1 : DepthState14) : Nat → Bool → DepthState14 → Bool
  | 0, _, _ => true
  | n + 1, isFirst, st =>
      decide (st ≠ initState14) &&
      decide (st ≠ zeroState14) &&
      (isFirst || decide (st ≠ st1)) &&
      checkCycleDisjointAux st1 n false (stepDepthState14 st)

/-- **Fixed-Point Theorem (`0 sorryAx`, `0 Classical.choice`)**:
    `zeroState14 = (0^14, 0^14)` is an exact fixed point of `stepDepthState14`. -/
theorem stepDepthState14_zeroState14 :
    stepDepthState14 zeroState14 = zeroState14 := by
  decide

/-- **Orbit Return, No-Early-Return (Minimal Period 728), and Fixed-Point Disjointness Theorem**:
    1. `iterDepthState14 729 = iterDepthState14 1` (the `728`-step cycle closes at `k = 729`),
    2. `initState14 ≠ zeroState14`,
    3. Across all 728 cycle steps (`k = 1 .. 728`), every visited state is distinct from
       `initState14` and `zeroState14`, and for `k = 2 .. 728` never returns early to
       `iterDepthState14 1`. -/
theorem visited_729_orbit_and_zero_fixed_point_disjoint :
    iterDepthState14 729 = iterDepthState14 1 ∧
    initState14 ≠ zeroState14 ∧
    checkCycleDisjointAux (iterDepthState14 1) 728 true (iterDepthState14 1) = true := by
  decide

/-! ### 4. Block Sums and the Coprime Route to Minimal Period (core Lean, no Mathlib)

* `blockOnes_mul_of_periodic`: if `f` is `p`-periodic from `k0`, the ones-count of the block
  `[k0, k0 + p * q)` is `q` times the ones-count of `[k0, k0 + p)`.
* `minimal_period_of_coprime_block_sum` (Task 5.2): if moreover `p ∣ P`, then `P / p` divides the
  `P`-block ones-count. (This direction needs only `p`-periodicity.)
* `isPeriodicFrom_gcd`: `p`- and `P`-periodicity from `k0` give `gcd p P`-periodicity from `k0`.
* `no_smaller_period_of_coprime_block`: a `P`-periodic sequence whose `P`-block ones-count `W`
  satisfies `gcd W P = 1` has **no** period `1 ≤ p < P` from `k0` (not only divisors of `P`).
* `ws5Head_no_smaller_period`: concrete instance for the head sequence of this file's own
  `DepthState14` orbit, using `visited_729_orbit_and_zero_fixed_point_disjoint`, a linear-time
  ones-count certificate (`389`), and `coprime_389_728`.

Scope: `ws5Head k` is the first entry of `(iterDepthState14 k).1`. Its identification with
`Theta (fun s => !uPer7 s) k` is established for the separate simulator in
`EmptyRightPeriod7ControlCycle728.lean`, not re-proved in this file. -/

/-- `f` is `p`-periodic from `k0`. -/
def IsPeriodicFrom (f : Nat → Bool) (k0 p : Nat) : Prop := ∀ k, k0 ≤ k → f (k + p) = f k

/-- Ones-count of `f` on the block `[a, a + n)`. -/
def blockOnes (f : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | a, n + 1 => (if f a then 1 else 0) + blockOnes f (a + 1) n

theorem blockOnes_add (f : Nat → Bool) :
    ∀ (m a n : Nat), blockOnes f a (m + n) = blockOnes f a m + blockOnes f (a + m) n
  | 0, a, n => by simp [blockOnes]
  | m + 1, a, n => by
      rw [show m + 1 + n = (m + n) + 1 by omega]
      show (if f a then 1 else 0) + blockOnes f (a + 1) (m + n) =
        ((if f a then 1 else 0) + blockOnes f (a + 1) m) + blockOnes f (a + (m + 1)) n
      rw [blockOnes_add f m (a + 1) n, show a + 1 + m = a + (m + 1) by omega]
      exact (Nat.add_assoc _ _ _).symm

theorem blockOnes_congr (f g : Nat → Bool) :
    ∀ (n a b : Nat), (∀ i, i < n → f (a + i) = g (b + i)) → blockOnes f a n = blockOnes g b n
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
      show (if f a then 1 else 0) + blockOnes f (a + 1) n =
        (if g b then 1 else 0) + blockOnes g (b + 1) n
      have h0 : f a = g b := by simpa using h 0 (by omega)
      rw [h0, blockOnes_congr f g n (a + 1) (b + 1) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show a + (i + 1) = a + 1 + i by omega, show b + (i + 1) = b + 1 + i by omega] at this)]

theorem blockOnes_shift_of_periodic {f : Nat → Bool} {k0 p : Nat} (hper : IsPeriodicFrom f k0 p) :
    ∀ j, blockOnes f (k0 + p * j) p = blockOnes f k0 p
  | 0 => by simp
  | j + 1 => by
      rw [← blockOnes_shift_of_periodic hper j]
      apply blockOnes_congr
      intro i _
      rw [show k0 + p * (j + 1) + i = (k0 + p * j + i) + p by rw [Nat.left_distrib, Nat.mul_one]; omega]
      exact hper _ (by omega)

theorem blockOnes_mul_of_periodic {f : Nat → Bool} {k0 p : Nat} (hper : IsPeriodicFrom f k0 p) :
    ∀ q, blockOnes f k0 (p * q) = q * blockOnes f k0 p
  | 0 => by simp [blockOnes]
  | q + 1 => by
      rw [Nat.left_distrib, Nat.mul_one, blockOnes_add f (p * q) k0 p, blockOnes_mul_of_periodic hper q,
        blockOnes_shift_of_periodic hper q, Nat.right_distrib, Nat.one_mul]

/-- **Task 5.2 (`minimal_period_of_coprime_block_sum`)**: if `f` is `p`-periodic from `k0` and
    `p ∣ P`, then `P / p` divides the ones-count of the `P`-block starting at `k0`. -/
theorem minimal_period_of_coprime_block_sum {f : Nat → Bool} {k0 p P : Nat}
    (hper : IsPeriodicFrom f k0 p) (hdvd : p ∣ P) :
    (P / p) ∣ blockOnes f k0 P := by
  have hP : p * (P / p) = P := Nat.mul_div_cancel' hdvd
  exact ⟨blockOnes f k0 p, by rw [← blockOnes_mul_of_periodic hper (P / p), hP]⟩

theorem isPeriodicFrom_zero (f : Nat → Bool) (k0 : Nat) : IsPeriodicFrom f k0 0 :=
  fun _ _ => rfl

theorem isPeriodicFrom_mul {f : Nat → Bool} {k0 p : Nat} (hp : IsPeriodicFrom f k0 p) :
    ∀ j, IsPeriodicFrom f k0 (p * j)
  | 0 => by simpa using isPeriodicFrom_zero f k0
  | j + 1 => fun k hk => by
      rw [Nat.left_distrib, Nat.mul_one, ← Nat.add_assoc, hp (k + p * j) (by omega),
        isPeriodicFrom_mul hp j k hk]

theorem isPeriodicFrom_sub {f : Nat → Bool} {k0 p q : Nat}
    (hp : IsPeriodicFrom f k0 p) (hq : IsPeriodicFrom f k0 q) (hpq : p ≤ q) :
    IsPeriodicFrom f k0 (q - p) := fun k hk => by
  have h1 := hp (k + (q - p)) (by omega)
  rw [show k + (q - p) + p = k + q by omega, hq k hk] at h1
  exact h1.symm

theorem isPeriodicFrom_mod {f : Nat → Bool} {k0 m n : Nat}
    (hm : IsPeriodicFrom f k0 m) (hn : IsPeriodicFrom f k0 n) :
    IsPeriodicFrom f k0 (n % m) := by
  have hc := isPeriodicFrom_mul hm (n / m)
  have h := Nat.mod_add_div n m
  generalize m * (n / m) = c at hc h
  generalize n % m = r at h ⊢
  have hsub := isPeriodicFrom_sub hc hn (by omega)
  rwa [show n - c = r by omega] at hsub

/-- `p`- and `P`-periodicity from `k0` give `gcd p P`-periodicity from `k0` (Euclid). -/
theorem isPeriodicFrom_gcd {f : Nat → Bool} {k0 : Nat} (m n : Nat) :
    IsPeriodicFrom f k0 m → IsPeriodicFrom f k0 n → IsPeriodicFrom f k0 (Nat.gcd m n) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ hn; rw [Nat.gcd_zero_left]; exact hn
  | H1 m n _ ih => intro hm hn; rw [Nat.gcd_rec]; exact ih (isPeriodicFrom_mod hm hn) hm

/-- **Coprime route to minimal period**: if `f` is `P`-periodic from `k0` and its `P`-block
    ones-count `W` is coprime to `P`, then `f` has no period `1 ≤ p < P` from `k0`. -/
theorem no_smaller_period_of_coprime_block {f : Nat → Bool} {k0 P W : Nat}
    (hP : IsPeriodicFrom f k0 P) (hW : blockOnes f k0 P = W) (hcop : Nat.gcd W P = 1)
    {p : Nat} (hp1 : 1 ≤ p) (hp2 : p < P) :
    ¬ IsPeriodicFrom f k0 p := by
  intro hp
  have hg := isPeriodicFrom_gcd p P hp hP
  have hgP : Nat.gcd p P ∣ P := Nat.gcd_dvd_right p P
  have hgle : Nat.gcd p P ≤ p := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p P)
  have hdW : P / Nat.gcd p P ∣ W := by
    rw [← hW]; exact minimal_period_of_coprime_block_sum hg hgP
  have hdP : P / Nat.gcd p P ∣ P := Nat.div_dvd_of_dvd hgP
  have hd1 : P / Nat.gcd p P ∣ 1 := by
    rw [← hcop]; exact Nat.dvd_gcd hdW hdP
  have hq : P / Nat.gcd p P = 1 := Nat.eq_one_of_dvd_one hd1
  have hmul : Nat.gcd p P * (P / Nat.gcd p P) = P := Nat.mul_div_cancel' hgP
  rw [hq, Nat.mul_one] at hmul
  omega

/-- Head sequence of this file's `DepthState14` orbit (first entry of the depth-`k` column). -/
abbrev ws5Head (k : Nat) : Bool := (iterDepthState14 k).1.headD false

def traceHeads14 : Nat → DepthState14 → List Bool
  | 0, _ => []
  | n + 1, st => st.1.headD false :: traceHeads14 n (stepDepthState14 st)

def countTrue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

theorem countTrue_traceHeads14 : ∀ (n k : Nat),
    countTrue (traceHeads14 n (iterDepthState14 k)) = blockOnes ws5Head k n
  | 0, _ => rfl
  | n + 1, k => by
      show (if (iterDepthState14 k).1.headD false then 1 else 0) +
          countTrue (traceHeads14 n (iterDepthState14 (k + 1))) =
        (if ws5Head k then 1 else 0) + blockOnes ws5Head (k + 1) n
      rw [countTrue_traceHeads14 n (k + 1)]
      all_goals rfl

/-- Linear-time certificate: `389` ones among `ws5Head 1, …, ws5Head 728`. -/
theorem ws5Head_block_389 : blockOnes ws5Head 1 728 = 389 := by
  rw [← countTrue_traceHeads14]
  decide

theorem ws5Head_periodic_728 : IsPeriodicFrom ws5Head 1 728 := by
  intro k hk
  have hstate : iterDepthState14 (k + 728) = iterDepthState14 k := by
    rw [show k + 728 = 729 + (k - 1) by omega, iterDepthState14_add 729 (k - 1),
      visited_729_orbit_and_zero_fixed_point_disjoint.1, ← iterDepthState14_add 1 (k - 1),
      show 1 + (k - 1) = k by omega]
  show (iterDepthState14 (k + 728)).1.headD false = (iterDepthState14 k).1.headD false
  rw [hstate]

/-- **Number-theoretic minimal period `728`** for `ws5Head` from `k = 1`: no period `1 ≤ p < 728`,
    derived from `728`-periodicity, the block count `389`, and `gcd 389 728 = 1` (no mismatch scan). -/
theorem ws5Head_no_smaller_period {p : Nat} (hp1 : 1 ≤ p) (hp2 : p < 728) :
    ¬ IsPeriodicFrom ws5Head 1 p :=
  no_smaller_period_of_coprime_block ws5Head_periodic_728 ws5Head_block_389 coprime_389_728 hp1 hp2

/-! ### 4. Block Sums and the Coprime Route to Minimal Period (core Lean, no Mathlib)

* `blockOnes_mul_of_periodic`: if `f` is `p`-periodic from `k0`, the ones-count of the block
  `[k0, k0 + p * q)` is `q` times the ones-count of `[k0, k0 + p)`.
* `minimal_period_of_coprime_block_sum` (Task 5.2): if moreover `p ∣ P`, then `P / p` divides the
  `P`-block ones-count. (This direction needs only `p`-periodicity.)
* `isPeriodicFrom_gcd`: `p`- and `P`-periodicity from `k0` give `gcd p P`-periodicity from `k0`.
* `no_smaller_period_of_coprime_block`: a `P`-periodic sequence whose `P`-block ones-count `W`
  satisfies `gcd W P = 1` has **no** period `1 ≤ p < P` from `k0` (not only divisors of `P`).
* `ws5Head_no_smaller_period`: concrete instance for the head sequence of this file's own
  `DepthState14` orbit, using `visited_729_orbit_and_zero_fixed_point_disjoint`, a linear-time
  ones-count certificate (`389`), and `coprime_389_728`.

Scope: `ws5Head k` is the first entry of `(iterDepthState14 k).1`. Its identification with
`Theta (fun s => !uPer7 s) k` is established for the separate simulator in
`EmptyRightPeriod7ControlCycle728.lean`, not re-proved in this file. -/

/-- `f` is `p`-periodic from `k0`. -/
def IsPeriodicFrom (f : Nat → Bool) (k0 p : Nat) : Prop := ∀ k, k0 ≤ k → f (k + p) = f k

/-- Ones-count of `f` on the block `[a, a + n)`. -/
def blockOnes (f : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | a, n + 1 => (if f a then 1 else 0) + blockOnes f (a + 1) n

theorem blockOnes_add (f : Nat → Bool) :
    ∀ (m a n : Nat), blockOnes f a (m + n) = blockOnes f a m + blockOnes f (a + m) n
  | 0, a, n => by simp [blockOnes]
  | m + 1, a, n => by
      rw [show m + 1 + n = (m + n) + 1 by omega]
      show (if f a then 1 else 0) + blockOnes f (a + 1) (m + n) =
        ((if f a then 1 else 0) + blockOnes f (a + 1) m) + blockOnes f (a + (m + 1)) n
      rw [blockOnes_add f m (a + 1) n, show a + 1 + m = a + (m + 1) by omega, Nat.add_assoc]

theorem blockOnes_congr (f g : Nat → Bool) :
    ∀ (n a b : Nat), (∀ i, i < n → f (a + i) = g (b + i)) → blockOnes f a n = blockOnes g b n
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
      show (if f a then 1 else 0) + blockOnes f (a + 1) n =
        (if g b then 1 else 0) + blockOnes g (b + 1) n
      have h0 : f a = g b := by simpa using h 0 (by omega)
      rw [h0, blockOnes_congr f g n (a + 1) (b + 1) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show a + (i + 1) = a + 1 + i by omega, show b + (i + 1) = b + 1 + i by omega] at this)]

theorem blockOnes_shift_of_periodic {f : Nat → Bool} {k0 p : Nat} (hper : IsPeriodicFrom f k0 p) :
    ∀ j, blockOnes f (k0 + p * j) p = blockOnes f k0 p
  | 0 => by simp
  | j + 1 => by
      rw [← blockOnes_shift_of_periodic hper j]
      apply blockOnes_congr
      intro i _
      rw [show k0 + p * (j + 1) + i = (k0 + p * j + i) + p by rw [Nat.mul_succ]; omega]
      exact hper _ (by omega)

theorem blockOnes_mul_of_periodic {f : Nat → Bool} {k0 p : Nat} (hper : IsPeriodicFrom f k0 p) :
    ∀ q, blockOnes f k0 (p * q) = q * blockOnes f k0 p
  | 0 => by simp [blockOnes]
  | q + 1 => by
      rw [Nat.mul_succ, blockOnes_add f (p * q) k0 p, blockOnes_mul_of_periodic hper q,
        blockOnes_shift_of_periodic hper q, Nat.succ_mul]

/-- **Task 5.2 (`minimal_period_of_coprime_block_sum`)**: if `f` is `p`-periodic from `k0` and
    `p ∣ P`, then `P / p` divides the ones-count of the `P`-block starting at `k0`. -/
theorem minimal_period_of_coprime_block_sum {f : Nat → Bool} {k0 p P : Nat}
    (hper : IsPeriodicFrom f k0 p) (hdvd : p ∣ P) :
    (P / p) ∣ blockOnes f k0 P := by
  have hP : p * (P / p) = P := Nat.mul_div_cancel' hdvd
  refine ⟨blockOnes f k0 p, ?_⟩
  rw [← hP, blockOnes_mul_of_periodic hper (P / p), Nat.mul_div_cancel_left' (Nat.dvd_mul_right p _)]
    <;> rfl

theorem isPeriodicFrom_zero (f : Nat → Bool) (k0 : Nat) : IsPeriodicFrom f k0 0 :=
  fun _ _ => rfl

theorem isPeriodicFrom_mul {f : Nat → Bool} {k0 p : Nat} (hp : IsPeriodicFrom f k0 p) :
    ∀ j, IsPeriodicFrom f k0 (p * j)
  | 0 => by simpa using isPeriodicFrom_zero f k0
  | j + 1 => fun k hk => by
      rw [Nat.mul_succ, ← Nat.add_assoc, hp (k + p * j) (by omega),
        isPeriodicFrom_mul hp j k hk]

theorem isPeriodicFrom_sub {f : Nat → Bool} {k0 p q : Nat}
    (hp : IsPeriodicFrom f k0 p) (hq : IsPeriodicFrom f k0 q) (hpq : p ≤ q) :
    IsPeriodicFrom f k0 (q - p) := fun k hk => by
  have h1 := hp (k + (q - p)) (by omega)
  rw [show k + (q - p) + p = k + q by omega, hq k hk] at h1
  exact h1.symm

theorem isPeriodicFrom_mod {f : Nat → Bool} {k0 m n : Nat}
    (hm : IsPeriodicFrom f k0 m) (hn : IsPeriodicFrom f k0 n) :
    IsPeriodicFrom f k0 (n % m) := by
  have hc := isPeriodicFrom_mul hm (n / m)
  have h := Nat.mod_add_div n m
  generalize m * (n / m) = c at hc h
  generalize n % m = r at h ⊢
  have hsub := isPeriodicFrom_sub hc hn (by omega)
  rwa [show n - c = r by omega] at hsub

/-- `p`- and `P`-periodicity from `k0` give `gcd p P`-periodicity from `k0` (Euclid). -/
theorem isPeriodicFrom_gcd {f : Nat → Bool} {k0 : Nat} (m n : Nat) :
    IsPeriodicFrom f k0 m → IsPeriodicFrom f k0 n → IsPeriodicFrom f k0 (Nat.gcd m n) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ hn; rw [Nat.gcd_zero_left]; exact hn
  | H1 m n _ ih => intro hm hn; rw [Nat.gcd_rec]; exact ih (isPeriodicFrom_mod hm hn) hm

/-- **Coprime route to minimal period**: if `f` is `P`-periodic from `k0` and its `P`-block
    ones-count `W` is coprime to `P`, then `f` has no period `1 ≤ p < P` from `k0`. -/
theorem no_smaller_period_of_coprime_block {f : Nat → Bool} {k0 P W : Nat}
    (hP : IsPeriodicFrom f k0 P) (hW : blockOnes f k0 P = W) (hcop : Nat.gcd W P = 1)
    {p : Nat} (hp1 : 1 ≤ p) (hp2 : p < P) :
    ¬ IsPeriodicFrom f k0 p := by
  intro hp
  have hg := isPeriodicFrom_gcd p P hp hP
  have hgP : Nat.gcd p P ∣ P := Nat.gcd_dvd_right p P
  have hgle : Nat.gcd p P ≤ p := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p P)
  have hgpos : 0 < Nat.gcd p P := Nat.gcd_pos_of_pos_left P (by omega)
  have hdW : P / Nat.gcd p P ∣ W := hW ▸ minimal_period_of_coprime_block_sum hg hgP
  have hdP : P / Nat.gcd p P ∣ P := Nat.div_dvd_of_dvd hgP
  have hd1 : P / Nat.gcd p P ∣ 1 := hcop ▸ Nat.dvd_gcd hdW hdP
  have hq : P / Nat.gcd p P = 1 := Nat.eq_one_of_dvd_one hd1
  have hmul : Nat.gcd p P * (P / Nat.gcd p P) = P := Nat.mul_div_cancel' hgP
  rw [hq, Nat.mul_one] at hmul
  omega

/-- Head sequence of this file's `DepthState14` orbit (first entry of the depth-`k` column). -/
abbrev ws5Head (k : Nat) : Bool := (iterDepthState14 k).1.headD false

def traceHeads14 : Nat → DepthState14 → List Bool
  | 0, _ => []
  | n + 1, st => st.1.headD false :: traceHeads14 n (stepDepthState14 st)

def countTrue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

theorem countTrue_traceHeads14 : ∀ (n k : Nat),
    countTrue (traceHeads14 n (iterDepthState14 k)) = blockOnes ws5Head k n
  | 0, _ => rfl
  | n + 1, k => by
      show (if (iterDepthState14 k).1.headD false then 1 else 0) +
          countTrue (traceHeads14 n (iterDepthState14 (k + 1))) =
        (if ws5Head k then 1 else 0) + blockOnes ws5Head (k + 1) n
      rw [countTrue_traceHeads14 n (k + 1)]

/-- Linear-time certificate: `389` ones among `ws5Head 1, …, ws5Head 728`. -/
theorem ws5Head_block_389 : blockOnes ws5Head 1 728 = 389 := by
  rw [← countTrue_traceHeads14]
  decide

theorem ws5Head_periodic_728 : IsPeriodicFrom ws5Head 1 728 := by
  intro k hk
  have hstate : iterDepthState14 (k + 728) = iterDepthState14 k := by
    rw [show k + 728 = 729 + (k - 1) by omega, iterDepthState14_add 729 (k - 1),
      visited_729_orbit_and_zero_fixed_point_disjoint.1, ← iterDepthState14_add 1 (k - 1),
      show 1 + (k - 1) = k by omega]
  show (iterDepthState14 (k + 728)).1.headD false = (iterDepthState14 k).1.headD false
  rw [hstate]

/-- **Number-theoretic minimal period `728`** for `ws5Head` from `k = 1`: no period `1 ≤ p < 728`,
    derived from `728`-periodicity, the block count `389`, and `gcd 389 728 = 1` (no mismatch scan). -/
theorem ws5Head_no_smaller_period {p : Nat} (hp1 : 1 ≤ p) (hp2 : p < 728) :
    ¬ IsPeriodicFrom ws5Head 1 p :=
  no_smaller_period_of_coprime_block ws5Head_periodic_728 ws5Head_block_389 coprime_389_728 hp1 hp2

#print axioms scaleResidual_eq_two_mul_ones_excess
#print axioms dyadic_density_increment_identity
#print axioms certified_dyadic_checkpoint_ledger
#print axioms coprime_389_728
#print axioms no_proper_divisor_of_728_divides_389
#print axioms iterDepthState14_add
#print axioms stepDepthState14_zeroState14
#print axioms visited_729_orbit_and_zero_fixed_point_disjoint
#print axioms blockOnes_mul_of_periodic
#print axioms minimal_period_of_coprime_block_sum
#print axioms isPeriodicFrom_gcd
#print axioms no_smaller_period_of_coprime_block
#print axioms ws5Head_block_389
#print axioms ws5Head_periodic_728
#print axioms ws5Head_no_smaller_period

end Ruliology.CenterFrequencyAnd729Ledger
