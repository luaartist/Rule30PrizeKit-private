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

#print axioms scaleResidual_eq_two_mul_ones_excess
#print axioms dyadic_density_increment_identity
#print axioms certified_dyadic_checkpoint_ledger
#print axioms coprime_389_728
#print axioms no_proper_divisor_of_728_divides_389
#print axioms iterDepthState14_add
#print axioms stepDepthState14_zeroState14
#print axioms visited_729_orbit_and_zero_fixed_point_disjoint

end Ruliology.CenterFrequencyAnd729Ledger
