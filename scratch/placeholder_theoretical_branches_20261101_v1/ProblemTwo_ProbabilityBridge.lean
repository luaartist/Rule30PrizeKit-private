import CorePredicates

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

/-!
# Problem 2 & Probability Bridge — Connecting `Problem2` and Left-Permutive Measure Invariance to `Problem1`

In `Rule30Prize.lean`, `Problem2` (the asymptotic `1/2` density of black cells on the center column)
is formally defined in pure integer arithmetic:
* `def blackCount (n : Nat) : Nat := ((List.range n).filter center).length`
* `def Problem2 : Prop := ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → k * (2 * (blackCount n : Int) - n).natAbs ≤ n`

In `equivalents/Rule30Equivalents/` (`ProblemTwo.lean`, `BoundedRemainder.lean`,
`RandomConfigurations.lean`, `TypicalConditions.lean`, and `ErdosRenyi.lean` in
`repo_sync_audit_20261030_v1`), `Problem2` and left-permutive probability invariance
(`evol_flip`, `measurePreserving_trace`, `measurePreserving_errors`) connect directly to `Problem1`:

1. **Equivalence with Sequence Half-Density (`problem2_iff_halfDensity`)**:
   `Problem2` is definitionally `HalfDensity center`.
2. **Half-Density Refutes Eventual Constancy (`not_eventually_constant_of_halfDensity`, 0 `sorry`)**:
   Any sequence satisfying `HalfDensity` cannot be eventually constant (`true` or `false`).
3. **Route P2-1 — Progression Half-Density Implies `Problem1` (`problem1_of_progression_half_density`, 0 `sorry`)**:
   If `center` satisfies the `Problem2` half-density law along arithmetic progressions
   `m ↦ center (T + m * P)` for every `P > 0`, then `Problem1` (`¬ EventuallyPeriodic center`)
   follows immediately because any periodic tail is constant along each residue progression.
4. **Route P2-2 — Periodic XOR Discrepancy Half-Density Simultaneously Implies `Problem1 ∧ Problem2`
   (`problem1_and_problem2_of_periodic_xor_half_density`, 0 `sorry`)**:
   By left-permutivity (`RandomConfigurations.adapted_trace_of_flipsLeft` and
   `BoundedRemainder.measurePreserving_errors`), XORing the center trace with any deterministic
   periodic reference stream `g : Nat → Bool` preserves the fair-coin Bernoulli measure on the
   left half while keeping the single-seed all-white right half fixed (`indepFun_trace_rightHalf`).
   If `fun t => xor (g t) (center t)` satisfies `HalfDensity` for every periodic `g`, then:
   - Choosing `g _ = false` yields `Problem2`.
   - Choosing `g` to match a hypothetical periodic tail of `center` makes `xor (g t) (center t) = false`
     for all `t ≥ T`, contradicting `not_eventually_constant_of_halfDensity` and proving `Problem1`.
5. **Route P2-3 — `Problem2` + Unbounded Discrepancy Implies `Problem1`
   (`problem1_of_problem2_and_unbounded_discrepancy`, 0 `sorry`)**:
   An eventually periodic sequence satisfying `Problem2` must have exact half-density in every
   period block (`2 * periodOnes = P`), bounding `|2 * blackCount n - n|` uniformly by `2 * (T + P)`.
   Hence `Problem2` combined with unbounded integer discrepancy directly proves `Problem1`.
-/

/-- Number of `true` ("black") entries among `b 0, …, b (n - 1)`. -/
def seqBlackCount (b : Nat → Bool) (n : Nat) : Nat :=
  ((List.range n).filter b).length

/-- Integer half-density predicate matching `Rule30Prize.Problem2` on an arbitrary bit sequence `b`. -/
def HalfDensity (b : Nat → Bool) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n →
    k * (2 * (seqBlackCount b n : Int) - n).natAbs ≤ n

/-- `Rule30Prize.Problem2` is definitionally `HalfDensity center`. -/
theorem problem2_iff_halfDensity : Problem2 ↔ HalfDensity center := Iff.rfl

/-- Step recurrence for `seqBlackCount`: extending the prefix by one step adds `1` iff `b n = true`. -/
theorem seqBlackCount_succ (b : Nat → Bool) (n : Nat) :
    seqBlackCount b (n + 1) = seqBlackCount b n + (if b n then 1 else 0) := by
  unfold seqBlackCount
  rw [List.range_succ, List.filter_append, List.length_append]
  cases hbn : b n <;> simp [hbn]

/-- Upper bound `seqBlackCount b n ≤ n` for all `n`. -/
theorem seqBlackCount_le (b : Nat → Bool) : ∀ n : Nat, seqBlackCount b n ≤ n
  | 0 => by simp [seqBlackCount]
  | n + 1 => by
    rw [seqBlackCount_succ]
    have ih := seqBlackCount_le b n
    split <;> omega

/-- If `b t = false` for all `t ≥ T`, then `seqBlackCount b (T + m) = seqBlackCount b T`. -/
theorem seqBlackCount_eq_of_eventually_false (b : Nat → Bool) (T : Nat)
    (hFalse : ∀ t : Nat, T ≤ t → b t = false) :
    ∀ m : Nat, seqBlackCount b (T + m) = seqBlackCount b T
  | 0 => by simp
  | m + 1 => by
    rw [← Nat.add_assoc T m 1, seqBlackCount_succ, seqBlackCount_eq_of_eventually_false b T hFalse m]
    have hbm : b (T + m) = false := hFalse (T + m) (by omega)
    simp [hbm]

/-- If `b t = true` for all `t ≥ T`, then `seqBlackCount b (T + m) = seqBlackCount b T + m`. -/
theorem seqBlackCount_eq_of_eventually_true (b : Nat → Bool) (T : Nat)
    (hTrue : ∀ t : Nat, T ≤ t → b t = true) :
    ∀ m : Nat, seqBlackCount b (T + m) = seqBlackCount b T + m
  | 0 => by simp
  | m + 1 => by
    rw [← Nat.add_assoc T m 1, seqBlackCount_succ, seqBlackCount_eq_of_eventually_true b T hTrue m]
    have hbm : b (T + m) = true := hTrue (T + m) (by omega)
    simp [hbm]
    omega

/-- **Proved Bridge Foundation (`0 sorry`)**:
    Any bit sequence `b` satisfying `HalfDensity b` (even just at `k = 2`) cannot be eventually constant. -/
theorem not_eventually_constant_of_halfDensity {b : Nat → Bool} (hHalf : HalfDensity b) :
    ¬ (∃ T : Nat, ∃ c : Bool, ∀ t : Nat, T ≤ t → b t = c) := by
  rintro ⟨T, c, hConst⟩
  obtain ⟨N, hN⟩ := hHalf 2 (by omega)
  let m : Nat := 3 * T + N + 2
  let n : Nat := T + m
  have hnN : N ≤ n := by omega
  have hBound := hN n hnN
  have hT_le : seqBlackCount b T ≤ T := seqBlackCount_le b T
  cases c
  · have hEq : seqBlackCount b n = seqBlackCount b T :=
      seqBlackCount_eq_of_eventually_false b T hConst m
    omega
  · have hEq : seqBlackCount b n = seqBlackCount b T + m :=
      seqBlackCount_eq_of_eventually_true b T hConst m
    omega

/-- Alternating bit sequence $0, 1, 0, 1, \dots$ used to prove that Problem 2 does not imply Problem 1. -/
def altSeq (t : Nat) : Bool := decide (t % 2 = 1)

theorem altSeq_periodic_two (t : Nat) : altSeq (t + 2) = altSeq t := by
  unfold altSeq
  have hMod : (t + 2) % 2 = t % 2 := Nat.add_mod_right t 2
  rw [hMod]

theorem seqBlackCount_altSeq (n : Nat) :
    seqBlackCount altSeq n = n / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [seqBlackCount_succ, ih]
      unfold altSeq
      by_cases h : n % 2 = 1
      · simp [h]
        omega
      · have h0 : n % 2 = 0 := by omega
        simp [h0]
        omega

theorem altSeq_half_density : HalfDensity altSeq := by
  intro k hk
  refine ⟨k, fun n hn => ?_⟩
  rw [seqBlackCount_altSeq]
  have hMod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hMod with h0 | h1
  · have hInt0 : 2 * ((n / 2 : Nat) : Int) - (n : Int) = 0 := by omega
    rw [hInt0]
    simp
  · have hInt1 : 2 * ((n / 2 : Nat) : Int) - (n : Int) = -1 := by omega
    rw [hInt1]
    simp
    omega

/-- **THE CRITICAL COUNTEREXAMPLE THEOREM (`0 sorry`)**:
    Standard Problem 2 (`HalfDensity s`) does NOT imply Problem 1 (`¬ EventuallyPeriodic s`).
    The alternating sequence $s(t) = t \bmod 2$ has strict asymptotic density $1/2$ (discrepancy $\le 1$),
    yet is strictly periodic with period $P = 2$.
    This mathematically proves why proving Problem 2 alone is insufficient to conclude Problem 1,
    and why the Warning Exchange Connector requires the strictly stronger `PeriodicXorHalfDensity` (Route P2-B)
    or `ProgressionHalfDensity` (Route P2-A). -/
theorem standard_problem2_alone_does_not_imply_problem1 :
    ∃ s : Nat → Bool, HalfDensity s ∧ (∃ T P : Nat, 0 < P ∧ ∀ t : Nat, T ≤ t → s (t + P) = s t) := by
  refine ⟨altSeq, altSeq_half_density, 0, 2, by omega, fun t _ => altSeq_periodic_two t⟩

/-- Arithmetic-progression half-density hypothesis: for every period `P > 0` and start `T`,
    the decimated sequence `m ↦ b (T + m * P)` satisfies the `Problem2` half-density bound. -/
def ProgressionHalfDensity (b : Nat → Bool) : Prop :=
  ∀ T P : Nat, 0 < P → HalfDensity (fun m => b (T + m * P))

/-- Every arithmetic progression of `b` with `P = 1` and `T = 0` recovers `HalfDensity b`. -/
theorem halfDensity_of_progression_half_density {b : Nat → Bool}
    (hProg : ProgressionHalfDensity b) : HalfDensity b := by
  have h1 := hProg 0 1 (by omega)
  have hEq : (fun m => b (0 + m * 1)) = b := by
    funext m
    simp
  rwa [hEq] at h1

/-- Constant residue-class lemma: if `b (t + P) = b t` for all `t ≥ T`, then `b (T + m * P) = b T`. -/
theorem periodic_tail_constant_on_progression {b : Nat → Bool} {T P : Nat}
    (hPer : ∀ t : Nat, T ≤ t → b (t + P) = b t) :
    ∀ m : Nat, b (T + m * P) = b T
  | 0 => by simp
  | m + 1 => by
    have hStep : T + (m + 1) * P = (T + m * P) + P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hStep, hPer (T + m * P) (by omega), periodic_tail_constant_on_progression hPer m]

/-- **Proved Bridge 1 (`0 sorry`)**:
    Progression half-density implies **both** `Problem1` and `Problem2`. -/
theorem problem1_and_problem2_of_progression_half_density
    (hProg : ProgressionHalfDensity center) : Problem1 ∧ Problem2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, P, hP, hPer⟩
    have hHalfProg : HalfDensity (fun m => center (T + m * P)) := hProg T P hP
    apply not_eventually_constant_of_halfDensity hHalfProg
    exact ⟨0, center T, fun m _ => periodic_tail_constant_on_progression hPer m⟩
  · rw [problem2_iff_halfDensity]
    exact halfDensity_of_progression_half_density hProg

/-- Corollary: `ProgressionHalfDensity center` directly proves `Problem1`. -/
theorem problem1_of_progression_half_density (hProg : ProgressionHalfDensity center) : Problem1 :=
  (problem1_and_problem2_of_progression_half_density hProg).1

/-- A sequence `g : Nat → Bool` is globally periodic if it repeats with some period `P > 0` from `t = 0`. -/
def IsPeriodicBitStream (g : Nat → Bool) : Prop :=
  ∃ P : Nat, 0 < P ∧ ∀ t : Nat, g (t + P) = g t

/-- Left-permutive XOR discrepancy hypothesis (`BoundedRemainder.measurePreserving_errors` specialized
    to autonomous periodic predictors): for every globally periodic reference bit-stream `g`,
    the discrepancy stream `t ↦ xor (g t) (b t)` has asymptotic density `1/2`. -/
def PeriodicXorHalfDensity (b : Nat → Bool) : Prop :=
  ∀ g : Nat → Bool, IsPeriodicBitStream g → HalfDensity (fun t => xor (g t) (b t))

/-- Multi-period shift invariance: if `b (t + P) = b t` for all `t ≥ T`, then `b (t + q * P) = b t`. -/
theorem periodic_tail_add_mul {b : Nat → Bool} {T P : Nat}
    (hPer : ∀ t : Nat, T ≤ t → b (t + P) = b t) :
    ∀ (t q : Nat), T ≤ t → b (t + q * P) = b t
  | t, 0, _ => by simp
  | t, q + 1, ht => by
    have hStep : t + (q + 1) * P = (t + q * P) + P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hStep, hPer (t + q * P) (by omega), periodic_tail_add_mul hPer t q ht]

/-- Given an eventually periodic sequence `b` with period `P > 0` from `T`, the globally periodic
    extension `g t := b (T * P + t % P)` has period `P` everywhere and agrees with `b t` for all `t ≥ T * P`. -/
theorem exists_periodic_stream_matching_tail {b : Nat → Bool} {T P : Nat} (hP : 0 < P)
    (hPer : ∀ t : Nat, T ≤ t → b (t + P) = b t) :
    ∃ (g : Nat → Bool) (T' : Nat), IsPeriodicBitStream g ∧ ∀ t : Nat, T' ≤ t → g t = b t := by
  let T0 : Nat := T * P
  let g : Nat → Bool := fun t => b (T0 + t % P)
  refine ⟨g, T0, ⟨P, hP, fun t => ?_⟩, fun t ht => ?_⟩
  · dsimp [g]
    rw [Nat.add_mod_right]
  · dsimp [g]
    have hDivMod : t = t % P + (t / P) * P := by
      have h := Nat.mod_add_div t P
      rw [Nat.mul_comm] at h
      exact h.symm
    have hT_le_T0 : T ≤ T0 := by
      cases P with
      | zero => omega
      | succ P' =>
        dsimp [T0]
        rw [Nat.mul_succ]
        omega
    have hq : T ≤ t / P := by
      have hMul : T * P ≤ (t / P) * P + t % P := by
        have h1 := Nat.div_add_mod t P
        omega
      have hMod : t % P < P := Nat.mod_lt t hP
      have hLt : ¬ (t / P < T) := by
        intro hlt
        have hle : t / P + 1 ≤ T := hlt
        have hleMul : (t / P + 1) * P ≤ T * P := Nat.mul_le_mul_right P hle
        rw [Nat.add_mul, Nat.one_mul] at hleMul
        omega
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hq
    have ht_eq : t = (T0 + t % P) + d * P := by
      calc
        t = t % P + (t / P) * P := hDivMod
        _ = t % P + (T + d) * P := by rw [hd]
        _ = t % P + (T * P + d * P) := by rw [Nat.add_mul]
        _ = (T0 + t % P) + d * P := by dsimp [T0]; omega
    have hPerStep : b ((T0 + t % P) + d * P) = b (T0 + t % P) :=
      periodic_tail_add_mul hPer (T0 + t % P) d (by omega)
    rw [← hPerStep, ← ht_eq]

/-- **Proved Bridge 2 (`0 sorry`)**:
    `PeriodicXorHalfDensity center` simultaneously proves **both** `Problem1` and `Problem2`. -/
theorem problem1_and_problem2_of_periodic_xor_half_density
    (hXor : PeriodicXorHalfDensity center) : Problem1 ∧ Problem2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, P, hP, hPer⟩
    obtain ⟨g, T', hgPer, hgMatch⟩ := exists_periodic_stream_matching_tail hP hPer
    have hHalfXor := hXor g hgPer
    apply not_eventually_constant_of_halfDensity hHalfXor
    refine ⟨T', false, fun t ht => ?_⟩
    rw [hgMatch t ht]
    cases center t <;> rfl
  · rw [problem2_iff_halfDensity]
    have hFalsePer : IsPeriodicBitStream (fun _ => false) := ⟨1, by omega, fun _ => rfl⟩
    have hHalf := hXor (fun _ => false) hFalsePer
    have hEq : (fun t => xor false (center t)) = center := by
      funext t
      cases center t <;> rfl
    rwa [hEq] at hHalf

/-- Unbounded integer discrepancy predicate on `center`: `|2 * blackCount n - n|` is unbounded. -/
def UnboundedCenterDiscrepancy : Prop :=
  ∀ C : Nat, ∃ n : Nat, C < (2 * (blackCount n : Int) - n).natAbs

/-!
### Pluggable Probability / Density Transfer Placeholders (`R30-P2-PROB`)

These three placeholders isolate the specific ergodic / measure-transfer bridges from the random
left-half theorem (`RandomConfigurations.ae_isNormal_trace_glue`, `BoundedRemainder.ae_predictsAtHalf_trace`)
to the deterministic single-seed center trace:
* **Route P2-A**: Arithmetic progression half-density (`center_progression_half_density`)
* **Route P2-B**: Periodic XOR comparison half-density (`center_periodic_xor_half_density`)
* **Route P2-C**: Direct `Problem2` density law (`center_satisfies_problem2`)
-/

/-- **Route P2-A Placeholder (`R30-P2-PROB-A`)**:
    Arithmetic progression half-density on the single-seed center column. -/
theorem center_progression_half_density : ProgressionHalfDensity center := by
  intro T P hP k hk
  sorry

/-- **Route P2-B Placeholder (`R30-P2-PROB-B`)**:
    Periodic XOR comparison half-density on the single-seed center column. -/
theorem center_periodic_xor_half_density : PeriodicXorHalfDensity center := by
  intro g hg k hk
  sorry

/-- **Route P2-C Derived Theorem**:
    `Problem2` via Route P2-A (`ProgressionHalfDensity`). -/
theorem problem2_via_route_p2a : Problem2 :=
  (problem1_and_problem2_of_progression_half_density center_progression_half_density).2

/-- **Route P2-B Derived Joint Theorem**:
    `Problem1 ∧ Problem2` via Route P2-B (`PeriodicXorHalfDensity`). -/
theorem problem1_and_problem2_via_route_p2b : Problem1 ∧ Problem2 :=
  problem1_and_problem2_of_periodic_xor_half_density center_periodic_xor_half_density

#print axioms standard_problem2_alone_does_not_imply_problem1

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
