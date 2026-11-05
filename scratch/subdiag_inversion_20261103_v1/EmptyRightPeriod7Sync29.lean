import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Certified Phase-Uniform 29-Step Synchronization and Finite-Defect Corollary (`EmptyRightPeriod7Sync29`)

Building on the exact 728-cycle reference dynamics (`DepthState14`), this file certifies in Lean 4
(`0 sorryAx`, `0 Classical.choice`) the quantitative robustness of the period-7 sideways reference
`aPer7 = alt (fun s => !uPer7 s)`:

1. **All-4-State Phase-Uniform 29-Step Synchronization on the Reference System**:
   - `runPairFrom_sync29`: For every depth `K ≥ 1`, every temporal row `t ≥ 0`, and **all four**
     initial 2-bit states `(b0, b1) ∈ Bool × Bool` (the three genuine perturbations plus the
     reference-matching state), evolving row `t` for `29` depth steps under the upper reference
     driver `recon aPer7 · (t + 1)` yields the exact reference pair:
     `runPairFrom K t 29 (b0, b1) = (recon aPer7 (K + 29) t, recon aPer7 (K + 30) t)`.
2. **Trace-Level Synchronization & Permanent Agreement After Synchronization**:
   - `recon_sync29_pair_of_upper_agree`: If a temporal trace `a` agrees with `aPer7` on upper row `t + 1`
     over the 29-step window `K + 1 .. K + 29` (`K ≥ 1`), then `recon a · t` matches `recon aPer7 · t`
     at both `K + 29` and `K + 30`.
   - `recon_permanent_agree_of_pair_agree`: Once `recon a · t` agrees with `recon aPer7 · t` at two
     consecutive depths `(M, M + 1)` while the upper row `t + 1` continues to agree for `k > M`,
     row `t` agrees permanently for all `k ≥ M`.
   - `recon_row_sync29_of_upper_agree`: Combining 29-step synchronization and permanent agreement,
     upper-row agreement on `k ≥ K` (`K ≥ 1`) forces lower-row agreement on all `k ≥ K + 29`.
3. **Finite-Defect Corollaries with Explicit Temporal (`T`) and Free-Bit (`S`) Cutoff Units**:
   - **Temporal Cutoff `T` (`1 + 29 * T`)**:
     - `recon_eq_aPer7_of_temporal_cutoff`: If `∀ t ≥ T, a t = aPer7 t`, then `recon a k t = recon aPer7 k t`
       for all `t ≥ T` and all `k ≥ 0`.
     - `recon_sync_downward_of_temporal_cutoff`: Downward induction on `j ≤ T` proves agreement on row
       `T - j` for all `k ≥ 1 + 29 * j`.
     - `recon_zero_eq_aPer7_of_temporal_cutoff`: At row `t = 0`, `recon a k 0 = recon aPer7 k 0` for
       all `k ≥ 1 + 29 * T`.
   - **Free-Bit Sample Cutoff `S` (`1 + 58 * S`)**:
     - `alt_bnot_eq_aPer7_of_sample_cutoff`: If `∀ s ≥ S, u s = uPer7 s`, then the interleaved trace
       `alt (fun s => !u s)` agrees with `aPer7` from temporal index `t ≥ 2 * S`.
     - `Theta_bnot_eq_Theta_bnot_uPer7_of_sample_cutoff`: Consequently,
       `Theta (fun s => !u s) k = Theta (fun s => !uPer7 s) k` for all `k ≥ 1 + 58 * S`.
     - `Theta_bnot_periodic_728_of_sample_cutoff` & `exists_gt_Theta_bnot_eq_true_of_sample_cutoff`:
       Every finite-defect perturbation of `uPer7` returns permanently to the exact 728-cycle by
       depth `1 + 58 * S` and has infinitely many black cells (`d = 7 + 728 * (W + S + 1) > W`).
-/

namespace Ruliology.CellularAutomata
namespace Rule30EmptyRightPeriod7Sync29

open Rule30Jen Rule30Realization Rule30ZeroBoundary Rule30PeriodTwoCoupled
open Rule30Ether (drv drv_col0 drv_init)
open Rule30PeriodTwoSideways

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Section 1: Reference Definitions and 728-Cycle Infrastructure -/

/-- The repeating 7-bit word `0, 0, 0, 1, 0, 1, 0` of `u empty` on `1 ≤ s ≤ 152`. -/
def w7 (i : Nat) : Bool :=
  match i % 7 with
  | 3 | 5 => true
  | _ => false

/-- Pure period-7 control `uPer7 s = w7 (s + 6)`. -/
def uPer7 (s : Nat) : Bool := w7 (s + 6)

/-- The 14-periodic column-`-1` sequence `aPer7 = alt (fun s => !uPer7 s)`. -/
def aPer7 (t : Nat) : Bool :=
  alt (fun s => !uPer7 s) t

theorem uPer7_add_seven (s : Nat) : uPer7 (s + 7) = uPer7 s := by
  unfold uPer7 w7
  rw [show (s + 7 + 6) % 7 = (s + 6) % 7 by omega]

theorem aPer7_add_fourteen (t : Nat) : aPer7 (t + 14) = aPer7 t := by
  unfold aPer7 alt
  by_cases hev : t % 2 = 0
  · have hev14 : (t + 14) % 2 = 0 := by omega
    simp [hev, hev14]
  · have hodd14 : ¬ (t + 14) % 2 = 0 := by omega
    simp [hev, hodd14, show (t + 14) / 2 = t / 2 + 7 by omega, uPer7_add_seven]

theorem recon_aPer7_add_fourteen (k t : Nat) :
    recon aPer7 k (t + 14) = recon aPer7 k t := by
  rw [recon_shift aPer7 14 k t]
  have hshift : (fun s => aPer7 (s + 14)) = aPer7 := funext aPer7_add_fourteen
  rw [hshift]

theorem recon_aPer7_add_mul_fourteen (k t : Nat) : ∀ m : Nat,
    recon aPer7 k (t + 14 * m) = recon aPer7 k t
  | 0 => by simp
  | m + 1 => by
    rw [show t + 14 * (m + 1) = (t + 14 * m) + 14 by omega,
      recon_aPer7_add_fourteen, recon_aPer7_add_mul_fourteen k t m]

theorem recon_aPer7_mod_fourteen (k t : Nat) :
    recon aPer7 k t = recon aPer7 k (t % 14) := by
  have hdiv : t = t % 14 + 14 * (t / 14) := by omega
  conv => lhs; rw [hdiv]
  exact recon_aPer7_add_mul_fourteen k (t % 14) (t / 14)

/-- Build `[f p, f (p + 1), ..., f (p + n - 1)]`. -/
def buildRow (f : Nat → Bool) : Nat → Nat → List Bool
  | _, 0 => []
  | p, n + 1 => f p :: buildRow f (p + 1) n

theorem buildRow_getD (f : Nat → Bool) : ∀ (p n i : Nat),
    i < n → (buildRow f p n).getD i false = f (p + i)
  | _, 0, _, hi => by omega
  | p, _ + 1, 0, _ => by simp [buildRow]
  | p, n + 1, i + 1, hi => by
    change (buildRow f (p + 1) n).getD i false = f (p + (i + 1))
    rw [buildRow_getD f (p + 1) n i (by omega), show p + 1 + i = p + (i + 1) by omega]

theorem buildRow_getD_zero (f : Nat → Bool) (p m : Nat) :
    (buildRow f p (m + 1)).getD 0 false = f p := rfl

theorem buildRow_append_singleton (f : Nat → Bool) : ∀ (p n : Nat),
    buildRow f p n ++ [f (p + n)] = buildRow f p (n + 1)
  | _, 0 => rfl
  | p, n + 1 => by
    change f p :: (buildRow f (p + 1) n ++ [f (p + (n + 1))]) =
      f p :: buildRow f (p + 1) (n + 1)
    rw [show p + (n + 1) = (p + 1) + n by omega, buildRow_append_singleton f (p + 1) n]

theorem buildRow_const_false : ∀ (p m : Nat),
    buildRow (fun _ => false) p m = List.replicate m false
  | _, 0 => rfl
  | p, m + 1 => by
    change false :: buildRow (fun _ => false) (p + 1) m = false :: List.replicate m false
    rw [buildRow_const_false (p + 1) m]

def stepReconCol : List Bool → List Bool → List Bool
  | c0 :: c1 :: cs, p0 :: ps =>
      xor c1 (c0 || p0) :: stepReconCol (c1 :: cs) ps
  | _, _ => []

theorem stepReconCol_buildRow_exact (a : Nat → Bool) (k : Nat) : ∀ (t m : Nat),
    stepReconCol (buildRow (recon a (k + 1)) t (m + 1)) (buildRow (recon a k) t m) =
      buildRow (recon a (k + 2)) t m
  | _, 0 => rfl
  | t, m + 1 => by
    change xor (recon a (k + 1) (t + 1)) (recon a (k + 1) t || recon a k t) ::
        stepReconCol (buildRow (recon a (k + 1)) (t + 1) (m + 1)) (buildRow (recon a k) (t + 1) m) =
      recon a (k + 2) t :: buildRow (recon a (k + 2)) (t + 1) m
    rw [stepReconCol_buildRow_exact a k (t + 1) m]
    rfl

abbrev DepthState14 := List Bool × List Bool

def reconState14 (k : Nat) : DepthState14 :=
  (buildRow (recon aPer7 k) 0 14, buildRow (recon aPer7 (k + 1)) 0 14)

def ext14 (v : List Bool) : List Bool :=
  v ++ [v.getD 0 false]

def stepDepthState14 (st : DepthState14) : DepthState14 :=
  (st.2, stepReconCol (ext14 st.2) st.1)

def iterDepthState14 : Nat → DepthState14 → DepthState14
  | 0, st => st
  | n + 1, st => iterDepthState14 n (stepDepthState14 st)

def initState14 : DepthState14 :=
  (List.replicate 14 false, buildRow aPer7 0 14)

theorem initState14_eq_reconState14_zero :
    initState14 = reconState14 0 := by
  unfold initState14 reconState14
  rw [← buildRow_const_false 0 14]
  rfl

theorem ext14_reconState14_fst (k : Nat) :
    ext14 (reconState14 k).1 = buildRow (recon aPer7 k) 0 15 := by
  unfold ext14 reconState14
  dsimp
  have hHead : (buildRow (recon aPer7 k) 0 14).getD 0 false =
      recon aPer7 k (0 + 14) := by
    rw [buildRow_getD_zero (recon aPer7 k) 0 13, Nat.zero_add,
      recon_aPer7_add_fourteen k 0]
  rw [hHead, buildRow_append_singleton (recon aPer7 k) 0 14]

theorem getD_ext14_reconState14_fst (k : Nat) {t : Nat} (ht : t < 15) :
    (ext14 (reconState14 k).1).getD t false = recon aPer7 k t := by
  rw [ext14_reconState14_fst k, buildRow_getD (recon aPer7 k) 0 15 t ht, Nat.zero_add]

theorem ext14_reconState14_snd (k : Nat) :
    ext14 (reconState14 k).2 = buildRow (recon aPer7 (k + 1)) 0 15 := by
  unfold ext14 reconState14
  dsimp
  have hHead : (buildRow (recon aPer7 (k + 1)) 0 14).getD 0 false =
      recon aPer7 (k + 1) (0 + 14) := by
    rw [buildRow_getD_zero (recon aPer7 (k + 1)) 0 13, Nat.zero_add,
      recon_aPer7_add_fourteen (k + 1) 0]
  rw [hHead, buildRow_append_singleton (recon aPer7 (k + 1)) 0 14]

theorem stepDepthState14_reconState14 (k : Nat) :
    stepDepthState14 (reconState14 k) = reconState14 (k + 1) := by
  unfold stepDepthState14
  rw [ext14_reconState14_snd k]
  unfold reconState14
  dsimp
  rw [stepReconCol_buildRow_exact aPer7 k 0 14]

theorem iterDepthState14_reconState14 : ∀ (n k : Nat),
    iterDepthState14 n (reconState14 k) = reconState14 (k + n)
  | 0, k => by simp [iterDepthState14]
  | n + 1, k => by
    unfold iterDepthState14
    rw [stepDepthState14_reconState14 k, iterDepthState14_reconState14 n (k + 1),
      show k + 1 + n = k + (n + 1) by omega]

theorem iterDepthState14_init (k : Nat) :
    iterDepthState14 k initState14 = reconState14 k := by
  rw [initState14_eq_reconState14_zero, iterDepthState14_reconState14 k 0, Nat.zero_add]

theorem iterDepthState14_729_eq_1 :
    iterDepthState14 729 initState14 = iterDepthState14 1 initState14 := by
  decide

theorem reconState14_729_eq_1 :
    reconState14 729 = reconState14 1 := by
  rw [← iterDepthState14_init 729, ← iterDepthState14_init 1]
  exact iterDepthState14_729_eq_1

theorem reconState14_periodic_728 {k : Nat} (hk : 1 ≤ k) :
    reconState14 (k + 728) = reconState14 k := by
  rw [show k + 728 = 729 + (k - 1) by omega,
    ← iterDepthState14_reconState14 (k - 1) 729,
    reconState14_729_eq_1,
    iterDepthState14_reconState14 (k - 1) 1,
    show 1 + (k - 1) = k by omega]

theorem buildRow_recon_aPer7_periodic_728 {k : Nat} (hk : 1 ≤ k) :
    buildRow (recon aPer7 (k + 728)) 0 14 = buildRow (recon aPer7 k) 0 14 :=
  congrArg Prod.fst (reconState14_periodic_728 hk)

theorem recon_aPer7_periodic_728 {k : Nat} (hk : 1 ≤ k) (t : Nat) :
    recon aPer7 (k + 728) t = recon aPer7 k t := by
  rw [recon_aPer7_mod_fourteen (k + 728) t, recon_aPer7_mod_fourteen k t]
  have hlt : t % 14 < 14 := by omega
  have h1 := buildRow_getD (recon aPer7 (k + 728)) 0 14 (t % 14) hlt
  have h2 := buildRow_getD (recon aPer7 k) 0 14 (t % 14) hlt
  rw [Nat.zero_add] at h1 h2
  rw [← h1, ← h2, buildRow_recon_aPer7_periodic_728 hk]

theorem recon_aPer7_add_mul_728 {k : Nat} (hk : 1 ≤ k) (t : Nat) : ∀ m : Nat,
    recon aPer7 (k + 728 * m) t = recon aPer7 k t
  | 0 => by simp
  | m + 1 => by
    rw [show k + 728 * (m + 1) = (k + 728 * m) + 728 by omega,
      recon_aPer7_periodic_728 (by omega) t,
      recon_aPer7_add_mul_728 hk t m]

theorem Theta_bnot_uPer7_periodic_728 {k : Nat} (hk : 1 ≤ k) :
    Theta (fun s => !uPer7 s) (k + 728) = Theta (fun s => !uPer7 s) k :=
  recon_aPer7_periodic_728 hk 0

theorem Theta_bnot_uPer7_seven_eq_true :
    Theta (fun s => !uPer7 s) 7 = true := by
  decide

theorem Theta_bnot_uPer7_orbit_seven_eq_true (m : Nat) :
    Theta (fun s => !uPer7 s) (7 + 728 * m) = true := by
  change recon aPer7 (7 + 728 * m) 0 = true
  rw [recon_aPer7_add_mul_728 (by omega) 0 m]
  exact Theta_bnot_uPer7_seven_eq_true

/-! ## Section 2: Lower-Row Two-Bit State Evolution Under the Periodic Upper Driver -/

/-- One depth step of a 2-bit state `(b0, b1)` at `(K, K + 1)` on row `t`
    driven by the reference upper cell `recon aPer7 (K + 1) (t + 1)`. -/
def stepPairAt (K t : Nat) (st : Bool × Bool) : Bool × Bool :=
  (st.2, xor (recon aPer7 (K + 1) (t + 1)) (st.2 || st.1))

/-- Evolve a 2-bit state `st` for `n` depth steps starting at depth `K` on row `t`. -/
def runPairFrom : Nat → Nat → Nat → Bool × Bool → Bool × Bool
  | _, _, 0, st => st
  | K, t, m + 1, st => runPairFrom (K + 1) t m (stepPairAt K t st)

/-- Whenever a trace `a` agrees with `aPer7` on row `t + 1` at depths `K + 1 .. K + n`,
    evolving `(recon a K t, recon a (K + 1) t)` via `runPairFrom` reproduces
    `(recon a (K + n) t, recon a (K + n + 1) t)`. -/
theorem runPairFrom_recon (a : Nat → Bool) (t : Nat) :
    ∀ (n K : Nat),
      (∀ m, m < n → recon a (K + 1 + m) (t + 1) = recon aPer7 (K + 1 + m) (t + 1)) →
      runPairFrom K t n (recon a K t, recon a (K + 1) t) =
        (recon a (K + n) t, recon a (K + n + 1) t)
  | 0, K, _ => by
    simp [runPairFrom]
  | n + 1, K, hUpper => by
    unfold runPairFrom stepPairAt
    have h0 : recon aPer7 (K + 1) (t + 1) = recon a (K + 1) (t + 1) := by
      have hm := hUpper 0 (by omega)
      rw [Nat.add_zero] at hm
      exact hm.symm
    have hstep : (recon a (K + 1) t,
        xor (recon aPer7 (K + 1) (t + 1)) (recon a (K + 1) t || recon a K t)) =
        (recon a (K + 1) t, recon a (K + 2) t) := by
      rw [h0]
      rfl
    rw [hstep]
    have ih := runPairFrom_recon a t n (K + 1) (by
      intro m hm
      have h := hUpper (m + 1) (by omega)
      rwa [show K + 1 + 1 + m = K + 1 + (m + 1) by omega])
    rwa [show K + 1 + n = K + (n + 1) by omega] at ih

/-- Specializing `runPairFrom_recon` to `a = aPer7` shows that the reference pair is preserved
    at every step `n`. -/
theorem runPairFrom_aPer7 (K t n : Nat) :
    runPairFrom K t n (recon aPer7 K t, recon aPer7 (K + 1) t) =
      (recon aPer7 (K + n) t, recon aPer7 (K + n + 1) t) :=
  runPairFrom_recon aPer7 t n K (fun _ _ => rfl)

theorem stepPairAt_add_fourteen (K t : Nat) (st : Bool × Bool) :
    stepPairAt K (t + 14) st = stepPairAt K t st := by
  unfold stepPairAt
  rw [show t + 14 + 1 = (t + 1) + 14 by omega, recon_aPer7_add_fourteen]

theorem runPairFrom_add_fourteen (t : Nat) :
    ∀ (n K : Nat) (st : Bool × Bool),
      runPairFrom K (t + 14) n st = runPairFrom K t n st
  | 0, _, _ => rfl
  | n + 1, K, st => by
    unfold runPairFrom
    rw [stepPairAt_add_fourteen, runPairFrom_add_fourteen t n (K + 1)]

theorem runPairFrom_add_mul_fourteen (K t n : Nat) (st : Bool × Bool) : ∀ m : Nat,
    runPairFrom K (t + 14 * m) n st = runPairFrom K t n st
  | 0 => by simp
  | m + 1 => by
    rw [show t + 14 * (m + 1) = (t + 14 * m) + 14 by omega,
      runPairFrom_add_fourteen, runPairFrom_add_mul_fourteen K t n st m]

theorem runPairFrom_mod_fourteen (K t n : Nat) (st : Bool × Bool) :
    runPairFrom K t n st = runPairFrom K (t % 14) n st := by
  have hdiv : t = t % 14 + 14 * (t / 14) := by omega
  conv => lhs; rw [hdiv]
  exact runPairFrom_add_mul_fourteen K (t % 14) n st (t / 14)

theorem stepPairAt_periodic_728 {K : Nat} (hK : 1 ≤ K) (t : Nat) (st : Bool × Bool) :
    stepPairAt (K + 728) t st = stepPairAt K t st := by
  unfold stepPairAt
  rw [show K + 728 + 1 = (K + 1) + 728 by omega,
    recon_aPer7_periodic_728 (by omega) (t + 1)]

theorem runPairFrom_periodic_728 (t : Nat) :
    ∀ (n K : Nat), 1 ≤ K → ∀ (st : Bool × Bool),
      runPairFrom (K + 728) t n st = runPairFrom K t n st
  | 0, _, _, _ => rfl
  | n + 1, K, hK, st => by
    unfold runPairFrom
    rw [stepPairAt_periodic_728 hK t st,
      show K + 728 + 1 = (K + 1) + 728 by omega,
      runPairFrom_periodic_728 t n (K + 1) (by omega)]

theorem runPairFrom_add_mul_728 {K : Nat} (hK : 1 ≤ K) (t n : Nat) (st : Bool × Bool) : ∀ m : Nat,
    runPairFrom (K + 728 * m) t n st = runPairFrom K t n st
  | 0 => by simp
  | m + 1 => by
    rw [show K + 728 * (m + 1) = (K + 728 * m) + 728 by omega,
      runPairFrom_periodic_728 t n (K + 728 * m) (by omega) st,
      runPairFrom_add_mul_728 hK t n st m]

/-! ## Section 3: Single-Pass Trace Verification of All `4 × 14 × 728 = 40,768` Initial States -/

/-- Generate `r` consecutive 15-bit column slices `[ext14 (reconState14 k).1, ...]`
    in a single pass of `r` calls to `stepDepthState14`. -/
def traceCols15 : Nat → DepthState14 → List (List Bool)
  | 0, _ => []
  | r + 1, st14 => ext14 st14.1 :: traceCols15 r (stepDepthState14 st14)

/-- Walk `n` steps along precomputed 15-bit columns starting at depth `K` and check
    whether `st` equals the target pair at depth `K + n`.
    Matching on `st.2` and `xor ...` forces both state bits to literal `true`/`false`
    constructors at every step, preventing the `F_29` Fibonacci expression-tree blowup
    from duplicating `st.2` in `(st.2, xor uBit (st.2 || st.1))`. -/
def runAndCheck (t : Nat) : Nat → List (List Bool) → Bool × Bool → Bool
  | 0, c0 :: c1 :: _, st =>
      decide (st = (c0.getD t false, c1.getD t false))
  | m + 1, _ :: c1 :: rest, st =>
      let uBit := c1.getD (t + 1) false
      match st.2, xor uBit (st.2 || st.1) with
      | true,  true  => runAndCheck t m (c1 :: rest) (true,  true)
      | true,  false => runAndCheck t m (c1 :: rest) (true,  false)
      | false, true  => runAndCheck t m (c1 :: rest) (false, true)
      | false, false => runAndCheck t m (c1 :: rest) (false, false)
  | _, _, _ => false

theorem match_stepPair {α : Type} (b1 b2 : Bool) (f : Bool × Bool → α) :
    (match b1, b2 with
     | true,  true  => f (true,  true)
     | true,  false => f (true,  false)
     | false, true  => f (false, true)
     | false, false => f (false, false)) = f (b1, b2) := by
  cases b1 <;> cases b2 <;> rfl

theorem runAndCheck_traceCols15 {t : Nat} (ht : t < 14) :
    ∀ (n K r : Nat),
      n + 2 ≤ r →
      ∀ (st : Bool × Bool),
        runAndCheck t n (traceCols15 r (reconState14 K)) st = true →
        runPairFrom K t n st = (recon aPer7 (K + n) t, recon aPer7 (K + n + 1) t)
  | 0, K, r, hr, st, h => by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    change decide (st = ((ext14 (reconState14 K).1).getD t false,
        (ext14 (stepDepthState14 (reconState14 K)).1).getD t false)) = true at h
    rw [stepDepthState14_reconState14 K,
      getD_ext14_reconState14_fst K (by omega),
      getD_ext14_reconState14_fst (K + 1) (by omega)] at h
    simpa [runPairFrom] using of_decide_eq_true h
  | m + 1, K, r, hr, st, h => by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    change (match st.2, xor ((ext14 (stepDepthState14 (reconState14 K)).1).getD (t + 1) false) (st.2 || st.1) with
      | true,  true  => runAndCheck t m (ext14 (stepDepthState14 (reconState14 K)).1 :: traceCols15 r' (stepDepthState14 (stepDepthState14 (reconState14 K)))) (true,  true)
      | true,  false => runAndCheck t m (ext14 (stepDepthState14 (reconState14 K)).1 :: traceCols15 r' (stepDepthState14 (stepDepthState14 (reconState14 K)))) (true,  false)
      | false, true  => runAndCheck t m (ext14 (stepDepthState14 (reconState14 K)).1 :: traceCols15 r' (stepDepthState14 (stepDepthState14 (reconState14 K)))) (false, true)
      | false, false => runAndCheck t m (ext14 (stepDepthState14 (reconState14 K)).1 :: traceCols15 r' (stepDepthState14 (stepDepthState14 (reconState14 K)))) (false, false)) = true at h
    rw [match_stepPair st.2
      (xor ((ext14 (stepDepthState14 (reconState14 K)).1).getD (t + 1) false) (st.2 || st.1))
      (fun p => runAndCheck t m
        (ext14 (stepDepthState14 (reconState14 K)).1 ::
          traceCols15 r' (stepDepthState14 (stepDepthState14 (reconState14 K)))) p)] at h
    rw [stepDepthState14_reconState14 K,
      getD_ext14_reconState14_fst (K + 1) (by omega)] at h
    have htail : (ext14 (reconState14 (K + 1)).1 ::
        traceCols15 r' (stepDepthState14 (reconState14 (K + 1)))) =
        traceCols15 (r' + 1) (reconState14 (K + 1)) := rfl
    rw [htail] at h
    have ih := runAndCheck_traceCols15 ht m (K + 1) (r' + 1) (by omega) (stepPairAt K t st) h
    unfold runPairFrom
    rwa [show K + 1 + m = K + (m + 1) by omega] at ih

/-- Check all four initial 2-bit states `(false, false)`, `(false, true)`, `(true, false)`, `(true, true)`
    at row `t` over 29 steps along `xs`. -/
def checkRowFourStates (xs : List (List Bool)) (t : Nat) : Bool :=
  runAndCheck t 29 xs (false, false) &&
  runAndCheck t 29 xs (false, true) &&
  runAndCheck t 29 xs (true, false) &&
  runAndCheck t 29 xs (true, true)

theorem of_checkRowFourStates_true {xs : List (List Bool)} {t : Nat}
    (h : checkRowFourStates xs t = true) (b0 b1 : Bool) :
    runAndCheck t 29 xs (b0, b1) = true := by
  unfold checkRowFourStates at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h123, htt⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, htf⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hff, hft⟩
  cases b0 <;> cases b1
  · exact hff
  · exact hft
  · exact htf
  · exact htt

def checkRowsFrom (xs : List (List Bool)) : Nat → Nat → Bool
  | _, 0 => true
  | t, cnt + 1 =>
      checkRowFourStates xs t && checkRowsFrom xs (t + 1) cnt

theorem of_checkRowsFrom_true {xs : List (List Bool)} :
    ∀ (t0 cnt i : Nat),
      i < cnt →
      checkRowsFrom xs t0 cnt = true →
      checkRowFourStates xs (t0 + i) = true
  | _, 0, _, hi, _ => by omega
  | t0, _ + 1, 0, _, h => by
    unfold checkRowsFrom at h
    rw [Nat.add_zero]
    exact (Bool.and_eq_true_iff.mp h).1
  | t0, cnt + 1, i + 1, hi, h => by
    unfold checkRowsFrom at h
    have h2 := (Bool.and_eq_true_iff.mp h).2
    have ih := of_checkRowsFrom_true (t0 + 1) cnt i (by omega) h2
    rwa [show t0 + 1 + i = t0 + (i + 1) by omega] at ih

def checkAllDepthsOnCols : Nat → List (List Bool) → Bool
  | 0, _ => true
  | cnt + 1, c0 :: rest =>
      checkRowsFrom (c0 :: rest) 0 14 && checkAllDepthsOnCols cnt rest
  | _ + 1, [] => false

theorem of_checkAllDepthsOnCols_true :
    ∀ (cnt K r i : Nat),
      cnt ≤ r →
      i < cnt →
      checkAllDepthsOnCols cnt (traceCols15 r (reconState14 K)) = true →
      checkRowsFrom (traceCols15 (r - i) (reconState14 (K + i))) 0 14 = true
  | 0, _, _, _, _, hi, _ => by omega
  | _ + 1, K, r, 0, hr, _, h => by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    change (checkRowsFrom (traceCols15 (r' + 1) (reconState14 K)) 0 14 &&
        checkAllDepthsOnCols _ (traceCols15 r' (stepDepthState14 (reconState14 K)))) = true at h
    simpa using (Bool.and_eq_true_iff.mp h).1
  | cnt + 1, K, r, i + 1, hr, hi, h => by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    change (checkRowsFrom (traceCols15 (r' + 1) (reconState14 K)) 0 14 &&
        checkAllDepthsOnCols cnt (traceCols15 r' (stepDepthState14 (reconState14 K)))) = true at h
    have h2 := (Bool.and_eq_true_iff.mp h).2
    rw [stepDepthState14_reconState14 K] at h2
    have ih := of_checkAllDepthsOnCols_true cnt (K + 1) r' i (by omega) (by omega) h2
    rw [show K + 1 + i = K + (i + 1) by omega] at ih
    rwa [show r' + 1 - (i + 1) = r' - i by omega]

/-- Single-pass 759-column trace (`k = 1 .. 759`). -/
def colsFrom1 : List (List Bool) :=
  traceCols15 759 (stepDepthState14 initState14)

/-- Exhaustive kernel verification of all `728 × 14 × 4 = 40,768` cases. -/
theorem checkAllDepthsOnCols_728_true :
    checkAllDepthsOnCols 728 colsFrom1 = true := by
  decide

theorem runPairFrom_sync29_fundamental
    {K : Nat} (hK1 : 1 ≤ K) (hK728 : K ≤ 728) {t : Nat} (ht : t < 14) (b0 b1 : Bool) :
    runPairFrom K t 29 (b0, b1) =
      (recon aPer7 (K + 29) t, recon aPer7 (K + 30) t) := by
  have hInit : colsFrom1 = traceCols15 759 (reconState14 1) := by
    unfold colsFrom1
    rw [initState14_eq_reconState14_zero, stepDepthState14_reconState14 0]
  have hAll := checkAllDepthsOnCols_728_true
  rw [hInit] at hAll
  have hDepth := of_checkAllDepthsOnCols_true 728 1 759 (K - 1) (by omega) (by omega) hAll
  rw [show 1 + (K - 1) = K by omega] at hDepth
  have hRow := of_checkRowsFrom_true 0 14 t ht hDepth
  rw [Nat.zero_add] at hRow
  have hFour := of_checkRowFourStates_true hRow b0 b1
  exact runAndCheck_traceCols15 ht 29 K (759 - (K - 1)) (by omega) (b0, b1) hFour

/-- **1. Phase-Uniform 29-Step Synchronization Theorem (All 4 Initial Two-Bit States)**:
    For every depth `K ≥ 1`, every temporal row `t ≥ 0`, and every initial two-bit state
    `(b0, b1) ∈ Bool × Bool`, 29 steps of the periodic upper driver synchronize row `t`
    to `(recon aPer7 (K + 29) t, recon aPer7 (K + 30) t)`. -/
theorem runPairFrom_sync29 {K : Nat} (hK : 1 ≤ K) (t : Nat) (b0 b1 : Bool) :
    runPairFrom K t 29 (b0, b1) =
      (recon aPer7 (K + 29) t, recon aPer7 (K + 30) t) := by
  let k0 := 1 + (K - 1) % 728
  let m := (K - 1) / 728
  let t0 := t % 14
  have hKdecomp : K = k0 + 728 * m := by omega
  have hk0_ge : 1 ≤ k0 := by omega
  have hk0_le : k0 ≤ 728 := by omega
  have ht0_lt : t0 < 14 := by omega
  rw [runPairFrom_mod_fourteen K t 29 (b0, b1),
    recon_aPer7_mod_fourteen (K + 29) t,
    recon_aPer7_mod_fourteen (K + 30) t]
  change runPairFrom K t0 29 (b0, b1) =
    (recon aPer7 (K + 29) t0, recon aPer7 (K + 30) t0)
  rw [hKdecomp,
    runPairFrom_add_mul_728 hk0_ge t0 29 (b0, b1) m,
    show k0 + 728 * m + 29 = (k0 + 29) + 728 * m by omega,
    show k0 + 728 * m + 30 = (k0 + 30) + 728 * m by omega,
    recon_aPer7_add_mul_728 (by omega) t0 m,
    recon_aPer7_add_mul_728 (by omega) t0 m]
  exact runPairFrom_sync29_fundamental hk0_ge hk0_le ht0_lt b0 b1

/-! ## Section 4: Trace-Level Synchronization and Permanent Agreement -/

/-- If a temporal trace `a` agrees with `aPer7` on row `t + 1` at depths `K + 1 .. K + 29` (`K ≥ 1`),
    then row `t` of `recon a` agrees with `recon aPer7` at both `K + 29` and `K + 30`. -/
theorem recon_sync29_pair_of_upper_agree
    (a : Nat → Bool) {K : Nat} (hK : 1 ≤ K) (t : Nat)
    (hUpper : ∀ m, m < 29 → recon a (K + 1 + m) (t + 1) = recon aPer7 (K + 1 + m) (t + 1)) :
    recon a (K + 29) t = recon aPer7 (K + 29) t ∧
    recon a (K + 30) t = recon aPer7 (K + 30) t := by
  have hRun := runPairFrom_recon a t 29 K hUpper
  have hSync := runPairFrom_sync29 hK t (recon a K t) (recon a (K + 1) t)
  rw [hRun] at hSync
  exact ⟨congrArg Prod.fst hSync, congrArg Prod.snd hSync⟩

theorem recon_permanent_agree_pair
    (a : Nat → Bool) (M t : Nat)
    (hUpper : ∀ k, M < k → recon a k (t + 1) = recon aPer7 k (t + 1))
    (hM0 : recon a M t = recon aPer7 M t)
    (hM1 : recon a (M + 1) t = recon aPer7 (M + 1) t) :
    ∀ (d : Nat),
      recon a (M + d) t = recon aPer7 (M + d) t ∧
      recon a (M + d + 1) t = recon aPer7 (M + d + 1) t
  | 0 => ⟨by simpa using hM0, by simpa using hM1⟩
  | d + 1 => by
    rcases recon_permanent_agree_pair a M t hUpper hM0 hM1 d with ⟨ih0, ih1⟩
    refine ⟨ih1, ?_⟩
    have h1 := recon_two a (M + d) t
    have h2 := recon_two aPer7 (M + d) t
    have htop := hUpper (M + d + 1) (by omega)
    rw [show M + (d + 1) + 1 = (M + d) + 2 by omega, h1, h2,
      htop, ih0, ih1]

/-- **2. Permanent Agreement After Synchronization**:
    Once row `t` agrees with the reference at two consecutive depths `(M, M + 1)` and the upper row
    `t + 1` agrees for all `k > M`, row `t` agrees permanently for all `k ≥ M`. -/
theorem recon_permanent_agree_of_pair_agree
    (a : Nat → Bool) (M t : Nat)
    (hUpper : ∀ k, M < k → recon a k (t + 1) = recon aPer7 k (t + 1))
    (hM0 : recon a M t = recon aPer7 M t)
    (hM1 : recon a (M + 1) t = recon aPer7 (M + 1) t)
    {k : Nat} (hk : M ≤ k) :
    recon a k t = recon aPer7 k t := by
  have h := (recon_permanent_agree_pair a M t hUpper hM0 hM1 (k - M)).1
  rwa [show M + (k - M) = k by omega] at h

/-- **One-Row 29-Step Synchronization and Permanent Agreement**:
    If `K ≥ 1` and row `t + 1` of `recon a` agrees with `recon aPer7` for all `k ≥ K`,
    then row `t` of `recon a` agrees with `recon aPer7` for all `k ≥ K + 29`. -/
theorem recon_row_sync29_of_upper_agree
    (a : Nat → Bool) {K : Nat} (hK : 1 ≤ K) (t : Nat)
    (hUpper : ∀ k, K ≤ k → recon a k (t + 1) = recon aPer7 k (t + 1))
    {k : Nat} (hk : K + 29 ≤ k) :
    recon a k t = recon aPer7 k t := by
  rcases recon_sync29_pair_of_upper_agree a hK t (fun m _ => hUpper (K + 1 + m) (by omega))
    with ⟨h29, h30⟩
  exact recon_permanent_agree_of_pair_agree a (K + 29) t
    (fun k' hk' => hUpper k' (by omega)) h29 h30 hk

/-! ## Section 5: Finite-Defect Corollaries with Explicit Cutoff Units (`T` vs `S`) -/

/-- **Locality Above Temporal Cutoff `T`**:
    If `a t = aPer7 t` for all `t ≥ T`, then `recon a k t = recon aPer7 k t` for all `t ≥ T` and all `k`. -/
theorem recon_eq_aPer7_of_temporal_cutoff
    (a : Nat → Bool) (T : Nat) (ha : ∀ t, T ≤ t → a t = aPer7 t)
    (k : Nat) {t : Nat} (ht : T ≤ t) :
    recon a k t = recon aPer7 k t := by
  apply recon_local k t
  intro j _
  exact ha (t + j) (by omega)

/-- **Downward Induction Across Rows `T - j` (`0 ≤ j ≤ T`)**:
    If `a t = aPer7 t` for all `t ≥ T`, then for every `j ≤ T`, row `T - j` synchronizes
    with `recon aPer7` for all depths `k ≥ 1 + 29 * j`. -/
theorem recon_sync_downward_of_temporal_cutoff
    (a : Nat → Bool) (T : Nat) (ha : ∀ t, T ≤ t → a t = aPer7 t) :
    ∀ (j : Nat), j ≤ T → ∀ {k : Nat}, 1 + 29 * j ≤ k →
      recon a k (T - j) = recon aPer7 k (T - j)
  | 0, _, k, _ =>
      recon_eq_aPer7_of_temporal_cutoff a T ha k (by omega)
  | j + 1, hj, k, hk => by
    have ih : ∀ k', 1 + 29 * j ≤ k' →
        recon a k' ((T - (j + 1)) + 1) = recon aPer7 k' ((T - (j + 1)) + 1) := by
      intro k' hk'
      rw [show (T - (j + 1)) + 1 = T - j by omega]
      exact recon_sync_downward_of_temporal_cutoff a T ha j (by omega) hk'
    exact recon_row_sync29_of_upper_agree a (K := 1 + 29 * j) (by omega) (T - (j + 1)) ih
      (by omega)

/-- **3A. Finite-Defect Corollary in Temporal Cutoff Units (`k ≥ 1 + 29 * T`)**:
    If a temporal trace `a` agrees with `aPer7` from time `t ≥ T` onward, then at row `t = 0`:
    `∀ k ≥ 1 + 29 * T, recon a k 0 = recon aPer7 k 0`. -/
theorem recon_zero_eq_aPer7_of_temporal_cutoff
    (a : Nat → Bool) (T : Nat) (ha : ∀ t, T ≤ t → a t = aPer7 t)
    {k : Nat} (hk : 1 + 29 * T ≤ k) :
    recon a k 0 = recon aPer7 k 0 := by
  have h := recon_sync_downward_of_temporal_cutoff a T ha T (Nat.le_refl T) hk
  rwa [Nat.sub_self] at h

/-- **Cutoff Unit Translation (`s ≥ S ⟹ t ≥ 2 * S`)**:
    If a free-bit sequence `u` agrees with `uPer7` from sample `s ≥ S` onward, then the interleaved
    temporal trace `alt (fun s => !u s)` agrees with `aPer7` from time `t ≥ 2 * S` onward. -/
theorem alt_bnot_eq_aPer7_of_sample_cutoff
    (u : Nat → Bool) (S : Nat) (hu : ∀ s, S ≤ s → u s = uPer7 s)
    {t : Nat} (ht : 2 * S ≤ t) :
    alt (fun s => !u s) t = aPer7 t := by
  unfold aPer7 alt
  by_cases hev : t % 2 = 0
  · simp [hev]
  · simp [hev]
    exact hu (t / 2) (by omega)

/-- **3B. Finite-Defect Corollary in Free-Bit Sample Units (`k ≥ 1 + 58 * S`)**:
    If `u s = uPer7 s` for all free-bit samples `s ≥ S`, then the reconstructed initial row
    `Theta (fun s => !u s)` equals `Theta (fun s => !uPer7 s)` for all depths `k ≥ 1 + 58 * S`. -/
theorem Theta_bnot_eq_Theta_bnot_uPer7_of_sample_cutoff
    (u : Nat → Bool) (S : Nat) (hu : ∀ s, S ≤ s → u s = uPer7 s)
    {k : Nat} (hk : 1 + 58 * S ≤ k) :
    Theta (fun s => !u s) k = Theta (fun s => !uPer7 s) k := by
  change recon (alt (fun s => !u s)) k 0 = recon aPer7 k 0
  exact recon_zero_eq_aPer7_of_temporal_cutoff
    (alt (fun s => !u s)) (2 * S)
    (fun _ ht => alt_bnot_eq_aPer7_of_sample_cutoff u S hu ht)
    (by omega)

/-- Any free-bit sequence `u` agreeing with `uPer7` for `s ≥ S` has exact spatial period `728`
    for all depths `k ≥ 1 + 58 * S`. -/
theorem Theta_bnot_periodic_728_of_sample_cutoff
    (u : Nat → Bool) (S : Nat) (hu : ∀ s, S ≤ s → u s = uPer7 s)
    {k : Nat} (hk : 1 + 58 * S ≤ k) :
    Theta (fun s => !u s) (k + 728) = Theta (fun s => !u s) k := by
  rw [Theta_bnot_eq_Theta_bnot_uPer7_of_sample_cutoff u S hu (by omega),
    Theta_bnot_eq_Theta_bnot_uPer7_of_sample_cutoff u S hu hk,
    Theta_bnot_uPer7_periodic_728 (by omega)]

/-- Any free-bit sequence `u` agreeing with `uPer7` for `s ≥ S` has infinitely many black cells
    in `Theta (fun s => !u s)`, witnessed explicitly by `d = 7 + 728 * (W + S + 1) > W`. -/
theorem exists_gt_Theta_bnot_eq_true_of_sample_cutoff
    (u : Nat → Bool) (S : Nat) (hu : ∀ s, S ≤ s → u s = uPer7 s) (W : Nat) :
    ∃ d : Nat, W < d ∧ Theta (fun s => !u s) d = true := by
  refine ⟨7 + 728 * (W + S + 1), by omega, ?_⟩
  rw [Theta_bnot_eq_Theta_bnot_uPer7_of_sample_cutoff u S hu (by omega)]
  exact Theta_bnot_uPer7_orbit_seven_eq_true (W + S + 1)

#check @runPairFrom_recon
#check @runPairFrom_aPer7
#check @runPairFrom_sync29
#check @recon_sync29_pair_of_upper_agree
#check @recon_permanent_agree_of_pair_agree
#check @recon_row_sync29_of_upper_agree
#check @recon_eq_aPer7_of_temporal_cutoff
#check @recon_sync_downward_of_temporal_cutoff
#check @recon_zero_eq_aPer7_of_temporal_cutoff
#check @alt_bnot_eq_aPer7_of_sample_cutoff
#check @Theta_bnot_eq_Theta_bnot_uPer7_of_sample_cutoff
#check @Theta_bnot_periodic_728_of_sample_cutoff
#check @exists_gt_Theta_bnot_eq_true_of_sample_cutoff

#print axioms runPairFrom_recon
#print axioms runPairFrom_aPer7
#print axioms runPairFrom_sync29
#print axioms recon_sync29_pair_of_upper_agree
#print axioms recon_permanent_agree_of_pair_agree
#print axioms recon_row_sync29_of_upper_agree
#print axioms recon_eq_aPer7_of_temporal_cutoff
#print axioms recon_sync_downward_of_temporal_cutoff
#print axioms recon_zero_eq_aPer7_of_temporal_cutoff
#print axioms alt_bnot_eq_aPer7_of_sample_cutoff
#print axioms Theta_bnot_eq_Theta_bnot_uPer7_of_sample_cutoff
#print axioms Theta_bnot_periodic_728_of_sample_cutoff
#print axioms exists_gt_Theta_bnot_eq_true_of_sample_cutoff

end Rule30EmptyRightPeriod7Sync29
end Ruliology.CellularAutomata
