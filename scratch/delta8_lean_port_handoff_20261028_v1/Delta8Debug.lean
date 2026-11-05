/-!
# Rule 30 Unwrapped Wave Certificate Soundness, Two-Depth State-Return Periodicity & Tail-Free Small-`n` Transient Bounds
Pure Lean 4 Core Prelude (`leanprover/lean4:v4.35.0`, Zero External Dependencies, Zero Custom Axioms, Zero `sorry`, Zero `native_decide`).

## Overview
This standalone soundness module formalizes the logical bridge between the computational
unwrapped-wave certificate auditor (`scripts/VerifyDelta5AndSlicesCertificate.wls`) and
universal statements over arbitrary carrier indices `n ∈ ℕ`:

1. **Unwrapped Anti-Diagonal Wave Recurrence (`rawWave`) & Two-Depth State-Return Soundness**:
   - Defines `rawWave (u : Nat → Bool) (delta d : Nat) : Bool` directly from the unwrapped
     anti-diagonal recurrence without modular wrapping.
   - Proves (`rawWave_twoDepth_stateReturn_sound`, `rawWave_twoDepth_stateReturn_multiples`)
     that if `rawWave u delta` returns to the same two consecutive depth values `(d₀, d₀ + 1)`
     at `(d₀ + P, d₀ + 1 + P)` for all columns `0 ≤ delta ≤ maxDelta` (Criterion 3 of
     `VerifyDelta5AndSlicesCertificate.wls`), then `rawWave u delta (d₀ + k + m * P) = rawWave u delta (d₀ + k)`
     holds for **every** depth offset `k : Nat`, **every** multiple `m : Nat`, and **every**
     column `delta ≤ maxDelta`.

2. **Exact Cone-of-Dependence Locality (`reconLeft_cone_locality`) & Tail-Free Small-`n` Transient Bounds**:
   - Proves that because `reconLeft a 1 r = true` for all even `r`, `reconLeft a d r` depends
     **only** on carrier bits `a i` with `2 * i + 2 ≤ d + r`.
   - Proves the tail-free earliest-failure bounds for the small-`n` transient cases (Criterion 5):
     - **Branch A (`n = 2, M = 9`)**: For **every** carrier `a : Nat → Bool` with `a 0 = false`,
       `a 1 = false`, `a 2 = true`, `a 3 = false`, and no adjacent `11` on `a 3 .. a 7`
       (8 valid 6-bit prefixes `u₁..u₆` beginning `10`, with **completely arbitrary tail `a i` for `i ≥ 8`**),
       the tested odd probe `reconLeft a (9 + s) s` fails (`= false`) at some stage `s ≤ 4` (latest first failure: **Stage 4**).
     - **Branch A (`n = 3, M = 11`)**: For **every** carrier `a : Nat → Bool` with `a 0 = false`,
       `a 1 = false`, `a 2 = false`, `a 3 = true`, `a 4 = false`, and no adjacent `11` on `a 4 .. a 6`
       (with **completely arbitrary tail `a i` for `i ≥ 7`**), the tested odd probe `reconLeft a (11 + s) s`
       fails (`= false`) at some stage `s ≤ 2` (latest first failure: **Stage 2**).
     - **Separate Non-Branch-A Boundary Cases (`n = 0, M = 5` and `n = 1, M = 7`)**:
       Proved separately outside the `n ≥ 2` Branch A condition (`s ≤ 2` for `n = 0`, `s ≤ 3` for `n = 1`).

3. **Residue-Class Lifting Soundness (`residueLift_dyadic_sound`)**:
   - Proves that refuting both dyadic child lifts `r + (2 * q) * M` and `(r + M) + (2 * q) * M`
     universally refutes the parent progression `r + k * M` across all `k : Nat`.
-/

namespace WolframRule30CertificateSoundness

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1. Core Backward Reconstruction & Unwrapped Anti-Diagonal Wave Recurrence
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Backward left-bit recovery step `p ⊕ (q ∨ r)`. -/
def recoverLeftBit (p q r : Bool) : Bool :=
  xor p (q || r)

/-- Direct backward reconstruction table `reconLeft a d r`. -/
def reconLeft (a : Nat → Bool) : Nat → Nat → Bool
  | 0, r => decide (r % 2 = 0)
  | 1, r => if r % 2 = 0 then true else !(a (r / 2))
  | d + 2, r =>
      recoverLeftBit
        (reconLeft a (d + 1) (r + 1))
        (reconLeft a (d + 1) r)
        (reconLeft a d r)

/-- Unwrapped anti-diagonal wave recurrence `rawWave u delta d`
    (matching `buildRawWavesUnwrapped` in `VerifyDelta5AndSlicesCertificate.wls`,
    where `u k` is the 1-indexed relative carrier sequence `u₁, u₂, ...` with `u 0 = false`). -/
def rawWave (u : Nat → Bool) : Nat → Nat → Bool
  | 0, 0 => true
  | 0, d + 1 => decide ((d + 1) % 2 = 1)
  | 1, d => decide (d % 2 = 1)
  | delta + 2, 0 => decide ((delta + 2) % 2 = 0)
  | delta + 2, 1 => if (delta + 2) % 2 = 1 then true else !(u ((delta + 2) / 2))
  | delta + 2, d + 2 =>
      recoverLeftBit
        (rawWave u (delta + 2) (d + 1))
        (rawWave u (delta + 1) (d + 1))
        (rawWave u delta d)

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §2. Soundness of Unwrapped Two-Depth State Return (`twoDepthStateReturnsRawQ`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Base column `delta = 0` is strictly period-`P` for every even `P` at all depths `d + 1 ≥ 1`. -/
theorem rawWave_zero_periodic (u : Nat → Bool) (d P : Nat) (hEven : P % 2 = 0) :
    rawWave u 0 (d + 1 + P) = rawWave u 0 (d + 1) := by
  have hEq : d + 1 + P = (d + P) + 1 := by omega
  rw [hEq]
  change decide (((d + P) + 1) % 2 = 1) = decide ((d + 1) % 2 = 1)
  have hMod : ((d + P) + 1) % 2 = (d + 1) % 2 := by omega
  rw [hMod]

/-- Base column `delta = 1` is strictly period-`P` for every even `P` at all depths `d ≥ 0`. -/
theorem rawWave_one_periodic (u : Nat → Bool) (d P : Nat) (hEven : P % 2 = 0) :
    rawWave u 1 (d + P) = rawWave u 1 d := by
  simp only [rawWave]
  have hMod : (d + P) % 2 = d % 2 := by omega
  rw [hMod]

/-- One-step depth propagation of unwrapped period `P`:
    If columns `delta`, `delta + 1`, `delta + 2` agree at `(d, d + P)` and `(d + 1, d + 1 + P)`,
    then column `delta + 2` also agrees at `(d + 2, d + 2 + P)`. -/
theorem rawWave_period_step_depth (u : Nat → Bool) (delta d P : Nat)
    (hDelta2 : rawWave u (delta + 2) (d + 1 + P) = rawWave u (delta + 2) (d + 1))
    (hDelta1 : rawWave u (delta + 1) (d + 1 + P) = rawWave u (delta + 1) (d + 1))
    (hDelta0 : rawWave u delta (d + P) = rawWave u delta d) :
    rawWave u (delta + 2) (d + 2 + P) = rawWave u (delta + 2) (d + 2) := by
  have hShift : d + 2 + P = (d + P) + 2 := by omega
  have hShift1 : d + 1 + P = (d + P) + 1 := by omega
  rw [hShift]
  change recoverLeftBit (rawWave u (delta + 2) ((d + P) + 1))
           (rawWave u (delta + 1) ((d + P) + 1))
           (rawWave u delta (d + P)) =
         recoverLeftBit (rawWave u (delta + 2) (d + 1))
           (rawWave u (delta + 1) (d + 1))
           (rawWave u delta d)
  rw [← hShift1, hDelta2, hDelta1, hDelta0]

/-- Inductive propagation along a single column `delta + 2`:
    If columns `delta` and `delta + 1` are `P`-periodic for all depth offsets `k` above `d₀`,
    and column `delta + 2` returns at `d₀` and `d₀ + 1`, then column `delta + 2` is `P`-periodic
    for all depth offsets `k` above `d₀`. -/
theorem rawWave_column_inductive_period (u : Nat → Bool) (delta d₀ P : Nat)
    (hPrev0 : ∀ k : Nat, rawWave u delta (d₀ + k + P) = rawWave u delta (d₀ + k))
    (hPrev1 : ∀ k : Nat, rawWave u (delta + 1) (d₀ + k + P) = rawWave u (delta + 1) (d₀ + k))
    (hInit0 : rawWave u (delta + 2) (d₀ + P) = rawWave u (delta + 2) d₀)
    (hInit1 : rawWave u (delta + 2) (d₀ + 1 + P) = rawWave u (delta + 2) (d₀ + 1)) :
    ∀ k : Nat, rawWave u (delta + 2) (d₀ + k + P) = rawWave u (delta + 2) (d₀ + k)
  | 0 => by
      have h0 : d₀ + 0 = d₀ := by omega
      rw [h0, hInit0]
  | 1 => hInit1
  | k + 2 => by
      have ih := rawWave_column_inductive_period u delta d₀ P hPrev0 hPrev1 hInit0 hInit1 (k + 1)
      have hStep := rawWave_period_step_depth u delta (d₀ + k) P
        (by
          have hEq1 : d₀ + k + 1 + P = d₀ + (k + 1) + P := by omega
          have hEq2 : d₀ + k + 1 = d₀ + (k + 1) := by omega
          rw [hEq1, hEq2]; exact ih)
        (by
          have hEq1 : d₀ + k + 1 + P = d₀ + (k + 1) + P := by omega
          have hEq2 : d₀ + k + 1 = d₀ + (k + 1) := by omega
          rw [hEq1, hEq2]; exact hPrev1 (k + 1))
        (hPrev0 k)
      have hEqL : d₀ + (k + 2) + P = d₀ + k + 2 + P := by omega
      have hEqR : d₀ + (k + 2) = d₀ + k + 2 := by omega
      rw [hEqL, hEqR]
      exact hStep

/-- Adjacent-column pair induction helper for `rawWave_twoDepth_stateReturn_sound`. -/
theorem rawWave_twoColumn_pair_period (u : Nat → Bool) (maxDelta d₀ P : Nat)
    (hEven : P % 2 = 0)
    (hd₀ : 1 ≤ d₀)
    (hReturn0 : ∀ delta : Nat, delta ≤ maxDelta → rawWave u delta (d₀ + P) = rawWave u delta d₀)
    (hReturn1 : ∀ delta : Nat, delta ≤ maxDelta → rawWave u delta (d₀ + 1 + P) = rawWave u delta (d₀ + 1)) :
    ∀ delta : Nat,
      (delta ≤ maxDelta → ∀ k : Nat, rawWave u delta (d₀ + k + P) = rawWave u delta (d₀ + k)) ∧
      (delta + 1 ≤ maxDelta → ∀ k : Nat, rawWave u (delta + 1) (d₀ + k + P) = rawWave u (delta + 1) (d₀ + k))
  | 0 =>
      ⟨fun _hLe k => by
        have hPos : d₀ + k = (d₀ + k - 1) + 1 := by omega
        have hPosP : d₀ + k + P = (d₀ + k - 1) + 1 + P := by omega
        rw [hPosP, hPos]
        exact rawWave_zero_periodic u (d₀ + k - 1) P hEven,
       fun _hLe k => rawWave_one_periodic u (d₀ + k) P hEven⟩
  | delta + 1 => by
      have ih := rawWave_twoColumn_pair_period u maxDelta d₀ P hEven hd₀ hReturn0 hReturn1 delta
      refine ⟨ih.2, ?_⟩
      intro hLe k
      exact rawWave_column_inductive_period u delta d₀ P
        (ih.1 (by omega))
        (ih.2 (by omega))
        (hReturn0 (delta + 2) hLe)
        (hReturn1 (delta + 2) hLe)
        k

/-- **Theorem 1 (Soundness of Two-Depth Unwrapped State Return `twoDepthStateReturnsRawQ`)**:
    Suppose `P` is even (`P % 2 = 0`), `1 ≤ d₀`, and at the two boundary depths `d₀` and `d₀ + 1`,
    every column `delta ≤ maxDelta` satisfies the unwrapped state-return condition:
      `rawWave u delta (d₀ + P) = rawWave u delta d₀` and
      `rawWave u delta (d₀ + 1 + P) = rawWave u delta (d₀ + 1)`.
    Then for **every** column `delta ≤ maxDelta` and **every** depth offset `k : Nat`,
      `rawWave u delta (d₀ + k + P) = rawWave u delta (d₀ + k)`. -/
theorem rawWave_twoDepth_stateReturn_sound (u : Nat → Bool) (maxDelta d₀ P : Nat)
    (hEven : P % 2 = 0)
    (hd₀ : 1 ≤ d₀)
    (hReturn0 : ∀ delta : Nat, delta ≤ maxDelta → rawWave u delta (d₀ + P) = rawWave u delta d₀)
    (hReturn1 : ∀ delta : Nat, delta ≤ maxDelta → rawWave u delta (d₀ + 1 + P) = rawWave u delta (d₀ + 1)) :
    ∀ delta : Nat, delta ≤ maxDelta → ∀ k : Nat,
      rawWave u delta (d₀ + k + P) = rawWave u delta (d₀ + k) := by
  intro delta hLe k
  exact (rawWave_twoColumn_pair_period u maxDelta d₀ P hEven hd₀ hReturn0 hReturn1 delta).1 hLe k

/-- **Corollary 1.1 (Multi-Period Extension Across Arbitrary Lifts `d₀ + k + m * P`)**:
    Under the hypotheses of Theorem 1, `rawWave u delta (d₀ + k + m * P) = rawWave u delta (d₀ + k)`
    holds for every multiple `m : Nat`, every offset `k : Nat`, and every `delta ≤ maxDelta`. -/
theorem rawWave_twoDepth_stateReturn_multiples (u : Nat → Bool) (maxDelta d₀ P : Nat)
    (hEven : P % 2 = 0)
    (hd₀ : 1 ≤ d₀)
    (hReturn0 : ∀ delta : Nat, delta ≤ maxDelta → rawWave u delta (d₀ + P) = rawWave u delta d₀)
    (hReturn1 : ∀ delta : Nat, delta ≤ maxDelta → rawWave u delta (d₀ + 1 + P) = rawWave u delta (d₀ + 1))
    (delta : Nat) (hLe : delta ≤ maxDelta) (k m : Nat) :
    rawWave u delta (d₀ + k + m * P) = rawWave u delta (d₀ + k) := by
  induction m with
  | zero =>
    have h0 : d₀ + k + 0 * P = d₀ + k := by omega
    rw [h0]
  | succ m' ihm =>
    have hStep := rawWave_twoDepth_stateReturn_sound u maxDelta d₀ P hEven hd₀ hReturn0 hReturn1
      delta hLe (k + m' * P)
    have hAssoc : d₀ + k + (m' + 1) * P = d₀ + (k + m' * P) + P := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hAssoc2 : d₀ + (k + m' * P) = d₀ + k + m' * P := by omega
    rw [hAssoc, hStep, hAssoc2, ihm]

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §3. Soundness of Dyadic Residue-Class Lifting (Criteria 2 & 6)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

theorem even_mul_split (r q M : Nat) :
    r + (2 * q) * M = r + q * (2 * M) := by
  rw [Nat.mul_comm 2 q, Nat.mul_assoc]

theorem odd_mul_split (r q M : Nat) :
    r + (1 + 2 * q) * M = (r + M) + q * (2 * M) := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 q, Nat.mul_assoc, ← Nat.add_assoc]

/-- **Theorem 2 (Dyadic Residue-Class Split & Lift Soundness)**:
    Every arithmetic progression element `n = r + k * M` belongs to one of the two child
    lifts `r + q * (2 * M)` or `(r + M) + q * (2 * M)`. Consequently, if `Survives` is
    refuted on both child lifts, it is refuted on the entire parent progression `r + k * M`. -/
theorem residueLift_dyadic_sound (Survives : Nat → Prop) (M r : Nat)
    (hChild0 : ∀ q : Nat, ¬ Survives (r + q * (2 * M)))
    (hChild1 : ∀ q : Nat, ¬ Survives ((r + M) + q * (2 * M))) :
    ∀ k : Nat, ¬ Survives (r + k * M) := by
  intro k
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hEven | hOdd
  · have hL : r + k * M = r + (2 * (k / 2)) * M :=
      congrArg (fun x => r + x * M) (by omega)
    rw [hL, even_mul_split]
    exact hChild0 (k / 2)
  · have hL : r + k * M = r + (1 + 2 * (k / 2)) * M :=
      congrArg (fun x => r + x * M) (by omega)
    rw [hL, odd_mul_split]
    exact hChild1 (k / 2)

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §4. Exact Cone-of-Dependence Locality & Tail-Free Small-`n` Transient Bounds
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Theorem 3 (Exact Cone-of-Dependence Locality for `reconLeft`)**:
    Because `reconLeft a 1 r = true` for all even `r`, `reconLeft a 1 r` only reads `a (r / 2)`
    when `r` is odd (`r = 2 * (r / 2) + 1`), so `1 + r = 2 * (r / 2) + 2`.
    Hence `reconLeft a d r` depends **only** on carrier entries `a i` with `2 * i + 2 ≤ d + r`. -/
theorem reconLeft_cone_locality (a b : Nat → Bool) :
    ∀ (d r : Nat),
      (∀ i : Nat, 2 * i + 2 ≤ d + r → a i = b i) →
      reconLeft a d r = reconLeft b d r
  | 0, r, _hEq => rfl
  | 1, r, hEq => by
      dsimp [reconLeft]
      by_cases hEven : r % 2 = 0
      · simp [hEven]
      · simp [hEven]
        have hBound : 2 * (r / 2) + 2 ≤ 1 + r := by omega
        rw [hEq (r / 2) hBound]
  | d + 2, r, hEq => by
      dsimp [reconLeft]
      have ih1 := reconLeft_cone_locality a b (d + 1) (r + 1) (fun i hi => hEq i (by omega))
      have ih2 := reconLeft_cone_locality a b (d + 1) r (fun i hi => hEq i (by omega))
      have ih3 := reconLeft_cone_locality a b d r (fun i hi => hEq i (by omega))
      rw [ih1, ih2, ih3]

/-- **Theorem 4A (Branch A Small-`n` Transient Bound for `n = 2`, `M = 9` — Latest First Failure = Stage 4)**:
    For **every** carrier `a : Nat → Bool` (with completely unconstrained tail `a 8, a 9, ...`)
    satisfying `a 0 = false`, `a 1 = false`, `a 2 = true`, `a 3 = false`, and the Golden-Mean
    condition `(a i && a (i + 1)) = false` on the 6-bit prefix `a 2 .. a 7`:
    1. At least one odd boundary probe `reconLeft a (9 + s) s` for `s ∈ {0, 1, 2, 3, 4}` is `false`
       (latest first failure across all 8 valid 6-bit prefixes is **Stage 4**).
    2. Every probe `reconLeft a (9 + s) s` for `s ≤ 4` is completely independent of `a i` for `i ≥ 8`
       since `2 * i + 2 ≤ 13 + 4 = 17 ↔ i ≤ 7`. -/
theorem delta5_branchA_n2_latest_failure_stage4 :
    (∀ a : Nat → Bool,
      a 0 = false →
      a 1 = false →
      a 2 = true →
      a 3 = false →
      (a 3 && a 4) = false →
      (a 4 && a 5) = false →
      (a 5 && a 6) = false →
      (a 6 && a 7) = false →
      ¬ (reconLeft a 9 0 = true ∧
         reconLeft a 10 1 = true ∧
         reconLeft a 11 2 = true ∧
         reconLeft a 12 3 = true ∧
         reconLeft a 13 4 = true)) ∧
    (∃ a0 a1 a2 a3 a4 a5 a6 a7 : Bool,
      a0 = false ∧ a1 = false ∧ a2 = true ∧ a3 = false ∧
      (a3 && a4) = false ∧ (a4 && a5) = false ∧ (a5 && a6) = false ∧ (a6 && a7) = false ∧
      (let c : Nat → Bool := fun i =>
        match i with
        | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
        | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7
        | _ => false
       reconLeft c 9 0 = true ∧
       reconLeft c 10 1 = true ∧
       reconLeft c 11 2 = true ∧
       reconLeft c 12 3 = true ∧
       reconLeft c 13 4 = false)) := by
  constructor
  · intro a h0 h1 h2 h3 _h34 h45 h56 h67 hAll
    let c : Nat → Bool := fun i =>
      match i with
      | 0 => false | 1 => false | 2 => true | 3 => false
      | 4 => a 4   | 5 => a 5   | 6 => a 6  | 7 => a 7
      | _ => false
    have hAgree : ∀ i : Nat, i ≤ 7 → a i = c i := by
      intro i hi
      match i with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | 3 => exact h3
      | 4 => rfl
      | 5 => rfl
      | 6 => rfl
      | 7 => rfl
      | n + 8 => omega
    have hS0 : reconLeft a 9 0 = reconLeft c 9 0 :=
      reconLeft_cone_locality a c 9 0 (fun i hi => hAgree i (by omega))
    have hS1 : reconLeft a 10 1 = reconLeft c 10 1 :=
      reconLeft_cone_locality a c 10 1 (fun i hi => hAgree i (by omega))
    have hS2 : reconLeft a 11 2 = reconLeft c 11 2 :=
      reconLeft_cone_locality a c 11 2 (fun i hi => hAgree i (by omega))
    have hS3 : reconLeft a 12 3 = reconLeft c 12 3 :=
      reconLeft_cone_locality a c 12 3 (fun i hi => hAgree i (by omega))
    have hS4 : reconLeft a 13 4 = reconLeft c 13 4 :=
      reconLeft_cone_locality a c 13 4 (fun i hi => hAgree i (by omega))
    rw [hS0, hS1, hS2, hS3, hS4] at hAll
    revert h45 h56 h67 hAll
    dsimp [c]
    cases (a 4) <;> cases (a 5) <;> cases (a 6) <;> cases (a 7) <;> decide
  · decide

/-- **Theorem 4B (Branch A Small-`n` Transient Bound for `n = 3`, `M = 11` — Latest First Failure = Stage 2)**:
    For **every** carrier `a : Nat → Bool` (with completely unconstrained tail `a 7, a 8, ...`)
    satisfying `a 0 = false`, `a 1 = false`, `a 2 = false`, `a 3 = true`, `a 4 = false`, and the
    Golden-Mean condition `(a i && a (i + 1)) = false` on `a 4 .. a 6`:
    1. At least one odd boundary probe `reconLeft a (11 + s) s` for `s ∈ {0, 1, 2}` is `false`
       (latest first failure across all 8 valid 6-bit prefixes is **Stage 2**).
    2. Every probe `reconLeft a (11 + s) s` for `s ≤ 2` is completely independent of `a i` for `i ≥ 7`
       since `2 * i + 2 ≤ 13 + 2 = 15 ↔ i ≤ 6`. -/
theorem delta5_branchA_n3_latest_failure_stage2 :
    (∀ a : Nat → Bool,
      a 0 = false →
      a 1 = false →
      a 2 = false →
      a 3 = true →
      a 4 = false →
      (a 4 && a 5) = false →
      (a 5 && a 6) = false →
      ¬ (reconLeft a 11 0 = true ∧
         reconLeft a 12 1 = true ∧
         reconLeft a 13 2 = true)) ∧
    (∃ a0 a1 a2 a3 a4 a5 a6 : Bool,
      a0 = false ∧ a1 = false ∧ a2 = false ∧ a3 = true ∧ a4 = false ∧
      (a4 && a5) = false ∧ (a5 && a6) = false ∧
      (let c : Nat → Bool := fun i =>
        match i with
        | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
        | 4 => a4 | 5 => a5 | 6 => a6
        | _ => false
       reconLeft c 11 0 = true ∧
       reconLeft c 12 1 = true ∧
       reconLeft c 13 2 = false)) := by
  constructor
  · intro a h0 h1 h2 h3 h4 _h45 h56 hAll
    let c : Nat → Bool := fun i =>
      match i with
      | 0 => false | 1 => false | 2 => false | 3 => true
      | 4 => false | 5 => a 5   | 6 => a 6
      | _ => false
    have hAgree : ∀ i : Nat, i ≤ 6 → a i = c i := by
      intro i hi
      match i with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | 3 => exact h3
      | 4 => exact h4
      | 5 => rfl
      | 6 => rfl
      | n + 7 => omega
    have hS0 : reconLeft a 11 0 = reconLeft c 11 0 :=
      reconLeft_cone_locality a c 11 0 (fun i hi => hAgree i (by omega))
    have hS1 : reconLeft a 12 1 = reconLeft c 12 1 :=
      reconLeft_cone_locality a c 12 1 (fun i hi => hAgree i (by omega))
    have hS2 : reconLeft a 13 2 = reconLeft c 13 2 :=
      reconLeft_cone_locality a c 13 2 (fun i hi => hAgree i (by omega))
    rw [hS0, hS1, hS2] at hAll
    revert h56 hAll
    dsimp [c]
    cases (a 5) <;> cases (a 6) <;> decide
  · decide

/-- **Theorem 4C (Separate Non-Branch-A Boundary Cases `n = 0, M = 5` and `n = 1, M = 7`)**:
    Labeled separately outside the `n ≥ 2` Branch A condition:
    - For `n = 0` (`a 0 = true, a 1 = false`), every prefix fails immediately at **Stage 0** (`reconLeft a 5 0 = false`, depending only on `a 0, a 1`).
    - For `n = 1` (`a 0 = false, a 1 = true, a 2 = false`, only one leading zero `m = 1 < 2`), the valid
      6-bit prefix `u = [true, false, true, false, false, false]` survives all stages `s ∈ {0, 1, 2, 3, 4}`
      inside the 6-bit dependence cone (requiring stage `s = 5` with `u_7 = false`), formally demonstrating why
      `n = 1` must be separated from the tail-free 6-bit Branch A (`n ≥ 2`) check. -/
theorem delta5_nonBranchA_n0_n1_latest_failure_bounds :
    (∀ a : Nat → Bool,
      a 0 = true →
      a 1 = false →
      reconLeft a 5 0 = false) ∧
    (let a1 : Nat → Bool := fun i =>
      match i with
      | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => false | 6 => false
      | _ => false
     reconLeft a1 7 0 = true ∧
     reconLeft a1 8 1 = true ∧
     reconLeft a1 9 2 = true ∧
     reconLeft a1 10 3 = true ∧
     reconLeft a1 11 4 = true ∧
     reconLeft a1 12 5 = false) := by
  constructor
  · intro a h0 h1
    let c : Nat → Bool := fun i =>
      match i with
      | 0 => true | 1 => false
      | _ => false
    have hAgree : ∀ i : Nat, i ≤ 1 → a i = c i := by
      intro i hi
      match i with
      | 0 => exact h0
      | 1 => exact h1
      | n + 2 => omega
    have hS0 : reconLeft a 5 0 = reconLeft c 5 0 :=
      reconLeft_cone_locality a c 5 0 (fun i hi => hAgree i (by omega))
    rw [hS0]
    decide
  · decide

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §5. Reusable Certificate-Checking Theorem (Branch Coverage + Witnesses + Leaves)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Executable check that column `delta` returns to its exact two-depth unwrapped state
    between `d0` and `d0 + P`. -/
def checkTwoDepthReturnCol (u : Nat → Bool) (delta d0 P : Nat) : Bool :=
  (rawWave u delta (d0 + P) == rawWave u delta d0) &&
  (rawWave u delta (d0 + 1 + P) == rawWave u delta (d0 + 1))

/-- Executable check that all columns `0 ≤ delta ≤ deltaMax` return to their exact
    two-depth unwrapped state between `d0` and `d0 + P`. -/
def checkTwoDepthReturnAll (u : Nat → Bool) (d0 P : Nat) : Nat → Bool
  | 0 => checkTwoDepthReturnCol u 0 d0 P
  | deltaMax + 1 =>
      checkTwoDepthReturnAll u d0 P deltaMax &&
      checkTwoDepthReturnCol u (deltaMax + 1) d0 P

/-- Soundness of `checkTwoDepthReturnCol`. -/
theorem checkTwoDepthReturnCol_sound (u : Nat → Bool) (delta d0 P : Nat)
    (h : checkTwoDepthReturnCol u delta d0 P = true) :
    rawWave u delta (d0 + P) = rawWave u delta d0 ∧
    rawWave u delta (d0 + 1 + P) = rawWave u delta (d0 + 1) := by
  unfold checkTwoDepthReturnCol at h
  revert h
  cases rawWave u delta (d0 + P) <;>
  cases rawWave u delta d0 <;>
  cases rawWave u delta (d0 + 1 + P) <;>
  cases rawWave u delta (d0 + 1) <;>
  decide

/-- Soundness of `checkTwoDepthReturnAll`: if the boolean checker returns `true`,
    every column `delta ≤ deltaMax` satisfies the unwrapped two-depth state return hypotheses. -/
theorem checkTwoDepthReturnAll_sound (u : Nat → Bool) (d0 P : Nat) :
    ∀ (deltaMax delta : Nat),
      checkTwoDepthReturnAll u d0 P deltaMax = true →
      delta ≤ deltaMax →
      rawWave u delta (d0 + P) = rawWave u delta d0 ∧
      rawWave u delta (d0 + 1 + P) = rawWave u delta (d0 + 1)
  | 0, delta, hAll, hLe => by
      have hZero : delta = 0 := by omega
      subst hZero
      exact checkTwoDepthReturnCol_sound u 0 d0 P hAll
  | deltaMax + 1, delta, hAll, hLe => by
      unfold checkTwoDepthReturnAll at hAll
      have hSplit :
          checkTwoDepthReturnAll u d0 P deltaMax = true ∧
          checkTwoDepthReturnCol u (deltaMax + 1) d0 P = true := by
        revert hAll
        cases checkTwoDepthReturnAll u d0 P deltaMax <;>
        cases checkTwoDepthReturnCol u (deltaMax + 1) d0 P <;>
        decide
      rcases (by omega : delta ≤ deltaMax ∨ delta = deltaMax + 1) with hLt | hEq
      · exact checkTwoDepthReturnAll_sound u d0 P deltaMax delta hSplit.1 hLt
      · subst hEq
        exact checkTwoDepthReturnCol_sound u (deltaMax + 1) d0 P hSplit.2

theorem bool_and4_eq_true (a b c d : Bool) (h : (a && b && c && d) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem bool_eq_false_of_beq (b : Bool) (h : (b == false) = true) : b = false := by
  revert h
  cases b <;> decide

/-- Executable terminal probe-contradiction witness checker:
    checks that `P` is even, `deltaProbe ≤ deltaMax`, all columns `0..deltaMax` satisfy
    the unwrapped two-depth state return at `(d0, P)`, and the probe evaluates to `false` at `d0`. -/
def checkTerminalProbeWitness (u : Nat → Bool) (deltaMax deltaProbe d0 P : Nat) : Bool :=
  (P % 2 == 0) &&
  (deltaProbe <= deltaMax) &&
  checkTwoDepthReturnAll u d0 P deltaMax &&
  (rawWave u deltaProbe d0 == false)

/-- **Theorem 5A (Soundness of Terminal Probe-Contradiction & State-Return Witness)**:
    If `checkTerminalProbeWitness u deltaMax deltaProbe d0 P = true` (with `1 ≤ d0`),
    then for every period multiple `m : Nat`, `rawWave u deltaProbe (d0 + m * P) = false`,
    so the required survival probe `rawWave u deltaProbe (d0 + m * P) = true` is impossible. -/
theorem checkTerminalProbeWitness_sound (u : Nat → Bool) (deltaMax deltaProbe d0 P : Nat)
    (hd0 : 1 ≤ d0)
    (hWit : checkTerminalProbeWitness u deltaMax deltaProbe d0 P = true) :
    ∀ m : Nat, ¬ (rawWave u deltaProbe (d0 + m * P) = true) := by
  unfold checkTerminalProbeWitness at hWit
  have h1 := bool_and4_eq_true
    (P % 2 == 0)
    (deltaProbe <= deltaMax)
    (checkTwoDepthReturnAll u d0 P deltaMax)
    (rawWave u deltaProbe d0 == false)
    hWit
  have hEven : P % 2 = 0 := of_decide_eq_true h1.1
  have hProbeLe : deltaProbe ≤ deltaMax := of_decide_eq_true h1.2.1
  have hRet := checkTwoDepthReturnAll_sound u d0 P deltaMax
  have hInitFalse : rawWave u deltaProbe d0 = false :=
    bool_eq_false_of_beq (rawWave u deltaProbe d0) h1.2.2.2
  intro m hTrue
  have hMult := rawWave_twoDepth_stateReturn_multiples u deltaMax d0 P hEven hd0
    (fun delta hLe => (hRet delta h1.2.2.1 hLe).1)
    (fun delta hLe => (hRet delta h1.2.2.1 hLe).2)
    deltaProbe hProbeLe 0 m
  have hAdd : d0 + 0 + m * P = d0 + m * P := by omega
  have hAdd0 : d0 + 0 = d0 := by omega
  rw [hAdd, hAdd0] at hMult
  rw [hMult, hInitFalse] at hTrue
  contradiction

/-- Terminal elimination reason in a residue-class slice certificate. -/
inductive TerminalReason where
  | oddProbe
  | gmCollision
  deriving DecidableEq, Repr

/-- Inductive residue-class branching certificate tree supporting:
    - `leaf`: terminal elimination at `(stage, modulus, residue)` with `TerminalReason`,
    - `step1`: factor-1 stage advancement (`modulus` unchanged),
    - `split2`: factor-2 dyadic split into `r mod 2M` and `(r + M) mod 2M`,
    - `split4`: factor-4 dyadic split into `r + j*M mod 4M` for `j ∈ {0, 1, 2, 3}`. -/
inductive CertTree where
  | leaf (stage : Nat) (modulus : Nat) (residue : Nat) (reason : TerminalReason)
  | step1 (stage : Nat) (modulus : Nat) (residue : Nat) (child : CertTree)
  | split2 (stage : Nat) (modulus : Nat) (residue : Nat) (child0 child1 : CertTree)
  | split4 (stage : Nat) (modulus : Nat) (residue : Nat) (c0 c1 c2 c3 : CertTree)
  deriving DecidableEq, Repr

/-- Total number of rows/nodes recorded in a `CertTree`. -/
def treeNodeCount : CertTree → Nat
  | .leaf _ _ _ _ => 1
  | .step1 _ _ _ c => 1 + treeNodeCount c
  | .split2 _ _ _ c0 c1 => 1 + treeNodeCount c0 + treeNodeCount c1
  | .split4 _ _ _ c0 c1 c2 c3 =>
      1 + treeNodeCount c0 + treeNodeCount c1 + treeNodeCount c2 + treeNodeCount c3

/-- Executable boolean validator for a `CertTree` rooted at `(expectedM, expectedR)`. -/
def checkCertTree (leafOk : Nat → Nat → Nat → TerminalReason → Bool) :
    CertTree → Nat → Nat → Bool
  | .leaf s M r reason, expectedM, expectedR =>
      (M == expectedM) && (r == expectedR) && leafOk s M r reason
  | .step1 _ M r c, expectedM, expectedR =>
      (M == expectedM) && (r == expectedR) && checkCertTree leafOk c M r
  | .split2 _ M r c0 c1, expectedM, expectedR =>
      (M == expectedM) && (r == expectedR) &&
      checkCertTree leafOk c0 (2 * M) r &&
      checkCertTree leafOk c1 (2 * M) (r + M)
  | .split4 _ M r c0 c1 c2 c3, expectedM, expectedR =>
      (M == expectedM) && (r == expectedR) &&
      checkCertTree leafOk c0 (4 * M) r &&
      checkCertTree leafOk c1 (4 * M) (r + M) &&
      checkCertTree leafOk c2 (4 * M) (r + 2 * M) &&
      checkCertTree leafOk c3 (4 * M) (r + 3 * M)

/-- Executable validator for a complete initial mod-8 certificate forest `t0 .. t7`. -/
def checkMod8Forest (leafOk : Nat → Nat → Nat → TerminalReason → Bool)
    (t0 t1 t2 t3 t4 t5 t6 t7 : CertTree) : Bool :=
  checkCertTree leafOk t0 8 0 &&
  checkCertTree leafOk t1 8 1 &&
  checkCertTree leafOk t2 8 2 &&
  checkCertTree leafOk t3 8 3 &&
  checkCertTree leafOk t4 8 4 &&
  checkCertTree leafOk t5 8 5 &&
  checkCertTree leafOk t6 8 6 &&
  checkCertTree leafOk t7 8 7

/-- Factor-4 residue split soundness derived directly by composing `residueLift_dyadic_sound`. -/
theorem residueLift_quad_sound (Survives : Nat → Prop) (M r : Nat)
    (h0 : ∀ q : Nat, ¬ Survives (r + q * (4 * M)))
    (h1 : ∀ q : Nat, ¬ Survives ((r + M) + q * (4 * M)))
    (h2 : ∀ q : Nat, ¬ Survives ((r + 2 * M) + q * (4 * M)))
    (h3 : ∀ q : Nat, ¬ Survives ((r + 3 * M) + q * (4 * M))) :
    ∀ k : Nat, ¬ Survives (r + k * M) := by
  have hMul4 : 2 * (2 * M) = 4 * M := by omega
  have hEven : ∀ q : Nat, ¬ Survives (r + q * (2 * M)) := by
    apply residueLift_dyadic_sound Survives (2 * M) r
    · intro q; rw [hMul4]; exact h0 q
    · intro q; rw [hMul4]; exact h2 q
  have hOdd : ∀ q : Nat, ¬ Survives ((r + M) + q * (2 * M)) := by
    apply residueLift_dyadic_sound Survives (2 * M) (r + M)
    · intro q; rw [hMul4]; exact h1 q
    · intro q
      have hAdd3 : (r + M) + 2 * M = r + 3 * M := by omega
      rw [hMul4, hAdd3]
      exact h3 q
  exact residueLift_dyadic_sound Survives M r hEven hOdd

/-- **Theorem 5B (Soundness of `checkCertTree`)**:
    If `checkCertTree leafOk t expectedM expectedR = true` and every accepted leaf refutes
    all elements in its arithmetic progression, then no candidate in `expectedR + k * expectedM` survives. -/
theorem checkCertTree_sound (Survives : Nat → Prop)
    (leafOk : Nat → Nat → Nat → TerminalReason → Bool)
    (hLeafSound : ∀ s M r reason,
      leafOk s M r reason = true → ∀ q : Nat, ¬ Survives (r + q * M)) :
    ∀ (t : CertTree) (expectedM expectedR : Nat),
      checkCertTree leafOk t expectedM expectedR = true →
      ∀ k : Nat, ¬ Survives (expectedR + k * expectedM)
  | .leaf s M r reason, expectedM, expectedR, hOk => by
      unfold checkCertTree at hOk
      have hSplit : (M == expectedM) = true ∧ (r == expectedR) = true ∧
                    leafOk s M r reason = true := by
        revert hOk
        cases (M == expectedM) <;> cases (r == expectedR) <;> cases leafOk s M r reason <;> decide
      have hM : M = expectedM := of_decide_eq_true hSplit.1
      have hR : r = expectedR := of_decide_eq_true hSplit.2.1
      subst hM; subst hR
      exact hLeafSound s M r reason hSplit.2.2
  | .step1 s M r c, expectedM, expectedR, hOk => by
      unfold checkCertTree at hOk
      have hSplit : (M == expectedM) = true ∧ (r == expectedR) = true ∧
                    checkCertTree leafOk c M r = true := by
        revert hOk
        cases (M == expectedM) <;> cases (r == expectedR) <;> cases checkCertTree leafOk c M r <;> decide
      have hM : M = expectedM := of_decide_eq_true hSplit.1
      have hR : r = expectedR := of_decide_eq_true hSplit.2.1
      subst hM; subst hR
      exact checkCertTree_sound Survives leafOk hLeafSound c M r hSplit.2.2
  | .split2 s M r c0 c1, expectedM, expectedR, hOk => by
      unfold checkCertTree at hOk
      have hSplit : (M == expectedM) = true ∧ (r == expectedR) = true ∧
                    checkCertTree leafOk c0 (2 * M) r = true ∧
                    checkCertTree leafOk c1 (2 * M) (r + M) = true := by
        revert hOk
        cases (M == expectedM) <;> cases (r == expectedR) <;>
        cases checkCertTree leafOk c0 (2 * M) r <;>
        cases checkCertTree leafOk c1 (2 * M) (r + M) <;> decide
      have hM : M = expectedM := of_decide_eq_true hSplit.1
      have hR : r = expectedR := of_decide_eq_true hSplit.2.1
      subst hM; subst hR
      have ih0 := checkCertTree_sound Survives leafOk hLeafSound c0 (2 * M) r hSplit.2.2.1
      have ih1 := checkCertTree_sound Survives leafOk hLeafSound c1 (2 * M) (r + M) hSplit.2.2.2
      exact residueLift_dyadic_sound Survives M r ih0 ih1
  | .split4 s M r c0 c1 c2 c3, expectedM, expectedR, hOk => by
      unfold checkCertTree at hOk
      have hSplit : (M == expectedM) = true ∧ (r == expectedR) = true ∧
                    checkCertTree leafOk c0 (4 * M) r = true ∧
                    checkCertTree leafOk c1 (4 * M) (r + M) = true ∧
                    checkCertTree leafOk c2 (4 * M) (r + 2 * M) = true ∧
                    checkCertTree leafOk c3 (4 * M) (r + 3 * M) = true := by
        revert hOk
        cases (M == expectedM) <;> cases (r == expectedR) <;>
        cases checkCertTree leafOk c0 (4 * M) r <;>
        cases checkCertTree leafOk c1 (4 * M) (r + M) <;>
        cases checkCertTree leafOk c2 (4 * M) (r + 2 * M) <;>
        cases checkCertTree leafOk c3 (4 * M) (r + 3 * M) <;> decide
      have hM : M = expectedM := of_decide_eq_true hSplit.1
      have hR : r = expectedR := of_decide_eq_true hSplit.2.1
      subst hM; subst hR
      have ih0 := checkCertTree_sound Survives leafOk hLeafSound c0 (4 * M) r hSplit.2.2.1
      have ih1 := checkCertTree_sound Survives leafOk hLeafSound c1 (4 * M) (r + M) hSplit.2.2.2.1
      have ih2 := checkCertTree_sound Survives leafOk hLeafSound c2 (4 * M) (r + 2 * M) hSplit.2.2.2.2.1
      have ih3 := checkCertTree_sound Survives leafOk hLeafSound c3 (4 * M) (r + 3 * M) hSplit.2.2.2.2.2
      exact residueLift_quad_sound Survives M r ih0 ih1 ih2 ih3

/-- **Theorem 5C (Reusable Slice Certificate-Checking Theorem)**:
    If a slice certificate forest `(t0 .. t7)` has complete branching coverage (`checkMod8Forest = true`)
    and every terminal leaf has a sound contradiction (`hLeafSound`), then **no candidate in the slice survives**. -/
theorem reusable_slice_certificate_sound (Survives : Nat → Prop)
    (leafOk : Nat → Nat → Nat → TerminalReason → Bool)
    (t0 t1 t2 t3 t4 t5 t6 t7 : CertTree)
    (hForest : checkMod8Forest leafOk t0 t1 t2 t3 t4 t5 t6 t7 = true)
    (hLeafSound : ∀ s M r reason,
      leafOk s M r reason = true → ∀ q : Nat, ¬ Survives (r + q * M)) :
    ∀ n : Nat, ¬ Survives n := by
  unfold checkMod8Forest at hForest
  have hSplit :
      checkCertTree leafOk t0 8 0 = true ∧
      checkCertTree leafOk t1 8 1 = true ∧
      checkCertTree leafOk t2 8 2 = true ∧
      checkCertTree leafOk t3 8 3 = true ∧
      checkCertTree leafOk t4 8 4 = true ∧
      checkCertTree leafOk t5 8 5 = true ∧
      checkCertTree leafOk t6 8 6 = true ∧
      checkCertTree leafOk t7 8 7 = true := by
    revert hForest
    cases checkCertTree leafOk t0 8 0 <;>
    cases checkCertTree leafOk t1 8 1 <;>
    cases checkCertTree leafOk t2 8 2 <;>
    cases checkCertTree leafOk t3 8 3 <;>
    cases checkCertTree leafOk t4 8 4 <;>
    cases checkCertTree leafOk t5 8 5 <;>
    cases checkCertTree leafOk t6 8 6 <;>
    cases checkCertTree leafOk t7 8 7 <;> decide
  have c0 := checkCertTree_sound Survives leafOk hLeafSound t0 8 0 hSplit.1
  have c1 := checkCertTree_sound Survives leafOk hLeafSound t1 8 1 hSplit.2.1
  have c2 := checkCertTree_sound Survives leafOk hLeafSound t2 8 2 hSplit.2.2.1
  have c3 := checkCertTree_sound Survives leafOk hLeafSound t3 8 3 hSplit.2.2.2.1
  have c4 := checkCertTree_sound Survives leafOk hLeafSound t4 8 4 hSplit.2.2.2.2.1
  have c5 := checkCertTree_sound Survives leafOk hLeafSound t5 8 5 hSplit.2.2.2.2.2.1
  have c6 := checkCertTree_sound Survives leafOk hLeafSound t6 8 6 hSplit.2.2.2.2.2.2.1
  have c7 := checkCertTree_sound Survives leafOk hLeafSound t7 8 7 hSplit.2.2.2.2.2.2.2
  intro n
  rcases (by omega : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
                     n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) with
    r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7
  · have hEq : n = 0 + (n / 8) * 8 := by omega
    rw [hEq]; exact c0 (n / 8)
  · have hEq : n = 1 + (n / 8) * 8 := by omega
    rw [hEq]; exact c1 (n / 8)
  · have hEq : n = 2 + (n / 8) * 8 := by omega
    rw [hEq]; exact c2 (n / 8)
  · have hEq : n = 3 + (n / 8) * 8 := by omega
    rw [hEq]; exact c3 (n / 8)
  · have hEq : n = 4 + (n / 8) * 8 := by omega
    rw [hEq]; exact c4 (n / 8)
  · have hEq : n = 5 + (n / 8) * 8 := by omega
    rw [hEq]; exact c5 (n / 8)
  · have hEq : n = 6 + (n / 8) * 8 := by omega
    rw [hEq]; exact c6 (n / 8)
  · have hEq : n = 7 + (n / 8) * 8 := by omega
    rw [hEq]; exact c7 (n / 8)

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §6. Concrete Kernel Check of the 116-Row `Δ = 5` Certificate Tree
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- The 59 terminal leaves of the exported 116-row `Δ = 5` certificate (`delta5_stage0_to_13_full_tree_wl.csv`). -/
def delta5TerminalLeafOk (stage M r : Nat) (reason : TerminalReason) : Bool :=
  match stage, M, r, reason with
  | 0, 8, 0, .oddProbe => true
  | 0, 8, 4, .oddProbe => true
  | 1, 16, 1, .oddProbe => true
  | 1, 16, 14, .oddProbe => true
  | 1, 16, 15, .oddProbe => true
  | 1, 16, 10, .oddProbe => true
  | 1, 16, 3, .gmCollision => true
  | 1, 16, 11, .oddProbe => true
  | 1, 16, 13, .oddProbe => true
  | 2, 32, 9, .oddProbe => true
  | 2, 32, 22, .oddProbe => true
  | 2, 32, 23, .oddProbe => true
  | 2, 32, 18, .oddProbe => true
  | 2, 32, 5, .oddProbe => true
  | 4, 128, 25, .oddProbe => true
  | 4, 128, 102, .oddProbe => true
  | 4, 128, 57, .oddProbe => true
  | 4, 128, 121, .gmCollision => true
  | 4, 128, 6, .oddProbe => true
  | 4, 128, 71, .oddProbe => true
  | 4, 128, 39, .gmCollision => true
  | 4, 128, 103, .oddProbe => true
  | 4, 128, 2, .oddProbe => true
  | 4, 128, 53, .oddProbe => true
  | 4, 128, 117, .gmCollision => true
  | 4, 128, 98, .oddProbe => true
  | 4, 128, 21, .oddProbe => true
  | 5, 256, 89, .oddProbe => true
  | 5, 256, 38, .gmCollision => true
  | 5, 256, 166, .oddProbe => true
  | 5, 256, 70, .oddProbe => true
  | 5, 256, 66, .oddProbe => true
  | 5, 256, 34, .gmCollision => true
  | 5, 256, 162, .oddProbe => true
  | 5, 256, 85, .oddProbe => true
  | 6, 512, 217, .oddProbe => true
  | 6, 512, 473, .oddProbe => true
  | 6, 512, 194, .gmCollision => true
  | 6, 512, 213, .oddProbe => true
  | 6, 512, 469, .oddProbe => true
  | 7, 1024, 710, .oddProbe => true
  | 7, 1024, 454, .oddProbe => true
  | 7, 512, 263, .oddProbe => true
  | 7, 512, 135, .oddProbe => true
  | 7, 512, 391, .gmCollision => true
  | 7, 1024, 450, .oddProbe => true
  | 8, 1024, 966, .gmCollision => true
  | 8, 1024, 519, .oddProbe => true
  | 8, 1024, 962, .gmCollision => true
  | 9, 4096, 198, .oddProbe => true
  | 9, 4096, 2246, .oddProbe => true
  | 9, 4096, 3270, .gmCollision => true
  | 9, 2048, 7, .gmCollision => true
  | 11, 8192, 1222, .oddProbe => true
  | 11, 4096, 3079, .gmCollision => true
  | 12, 8192, 5318, .oddProbe => true
  | 12, 8192, 5127, .oddProbe => true
  | 13, 16384, 1031, .oddProbe => true
  | 13, 16384, 9223, .oddProbe => true
  | _, _, _, _ => false

def delta5Tree0 : CertTree := .leaf 0 8 0 .oddProbe

def delta5Tree1 : CertTree :=
  .split2 0 8 1
    (.leaf 1 16 1 .oddProbe)
    (.split2 1 16 9
      (.leaf 2 32 9 .oddProbe)
      (.split2 2 32 25
        (.split2 3 64 25
          (.leaf 4 128 25 .oddProbe)
          (.split2 4 128 89
            (.leaf 5 256 89 .oddProbe)
            (.split2 5 256 217
              (.leaf 6 512 217 .oddProbe)
              (.leaf 6 512 473 .oddProbe))))
        (.split2 3 64 57
          (.leaf 4 128 57 .oddProbe)
          (.leaf 4 128 121 .gmCollision))))

def delta5Tree2 : CertTree :=
  .split2 0 8 2
    (.split2 1 16 2
      (.split2 2 32 2
        (.split2 3 64 2
          (.leaf 4 128 2 .oddProbe)
          (.split2 4 128 66
            (.leaf 5 256 66 .oddProbe)
            (.split2 5 256 194
              (.leaf 6 512 194 .gmCollision)
              (.split2 6 512 450
                (.leaf 7 1024 450 .oddProbe)
                (.step1 7 1024 962
                  (.leaf 8 1024 962 .gmCollision))))))
        (.split2 3 64 34
          (.split2 4 128 34
            (.leaf 5 256 34 .gmCollision)
            (.leaf 5 256 162 .oddProbe))
          (.leaf 4 128 98 .oddProbe)))
      (.leaf 2 32 18 .oddProbe))
    (.leaf 1 16 10 .oddProbe)

def delta5Tree3 : CertTree :=
  .split2 0 8 3
    (.leaf 1 16 3 .gmCollision)
    (.leaf 1 16 11 .oddProbe)

def delta5Tree4 : CertTree := .leaf 0 8 4 .oddProbe

def delta5Tree5 : CertTree :=
  .split2 0 8 5
    (.split2 1 16 5
      (.leaf 2 32 5 .oddProbe)
      (.split2 2 32 21
        (.split2 3 64 21
          (.leaf 4 128 21 .oddProbe)
          (.split2 4 128 85
            (.leaf 5 256 85 .oddProbe)
            (.split2 5 256 213
              (.leaf 6 512 213 .oddProbe)
              (.leaf 6 512 469 .oddProbe))))
        (.split2 3 64 53
          (.leaf 4 128 53 .oddProbe)
          (.leaf 4 128 117 .gmCollision))))
    (.leaf 1 16 13 .oddProbe)

def delta5Tree6 : CertTree :=
  .split2 0 8 6
    (.split2 1 16 6
      (.split2 2 32 6
        (.split2 3 64 6
          (.leaf 4 128 6 .oddProbe)
          (.split2 4 128 70
            (.leaf 5 256 70 .oddProbe)
            (.split2 5 256 198
              (.split2 6 512 198
                (.step1 7 1024 198
                  (.split4 8 1024 198
                    (.leaf 9 4096 198 .oddProbe)
                    (.split2 9 4096 1222
                      (.step1 10 8192 1222
                        (.leaf 11 8192 1222 .oddProbe))
                      (.step1 10 8192 5318
                        (.step1 11 8192 5318
                          (.leaf 12 8192 5318 .oddProbe))))
                    (.leaf 9 4096 2246 .oddProbe)
                    (.leaf 9 4096 3270 .gmCollision)))
                (.leaf 7 1024 710 .oddProbe))
              (.split2 6 512 454
                (.leaf 7 1024 454 .oddProbe)
                (.step1 7 1024 966
                  (.leaf 8 1024 966 .gmCollision))))))
        (.split2 3 64 38
          (.split2 4 128 38
            (.leaf 5 256 38 .gmCollision)
            (.leaf 5 256 166 .oddProbe))
          (.leaf 4 128 102 .oddProbe)))
      (.leaf 2 32 22 .oddProbe))
    (.leaf 1 16 14 .oddProbe)

def delta5Tree7 : CertTree :=
  .split2 0 8 7
    (.split2 1 16 7
      (.split2 2 32 7
        (.split2 3 64 7
          (.step1 4 128 7
            (.split2 5 128 7
              (.split2 6 256 7
                (.split2 7 512 7
                  (.split2 8 1024 7
                    (.leaf 9 2048 7 .gmCollision)
                    (.step1 9 2048 1031
                      (.split2 10 2048 1031
                        (.split2 11 4096 1031
                          (.split2 12 8192 1031
                            (.leaf 13 16384 1031 .oddProbe)
                            (.leaf 13 16384 9223 .oddProbe))
                          (.leaf 12 8192 5127 .oddProbe))
                        (.leaf 11 4096 3079 .gmCollision))))
                  (.leaf 8 1024 519 .oddProbe))
                (.leaf 7 512 263 .oddProbe))
              (.split2 6 256 135
                (.leaf 7 512 135 .oddProbe)
                (.leaf 7 512 391 .gmCollision))))
          (.leaf 4 128 71 .oddProbe))
        (.split2 3 64 39
          (.leaf 4 128 39 .gmCollision)
          (.leaf 4 128 103 .oddProbe)))
      (.leaf 2 32 23 .oddProbe))
    (.leaf 1 16 15 .oddProbe)

/-- Exact verification that the 8 certificate trees contain all 116 rows of the exported `Δ = 5` certificate. -/
theorem delta5_forest_node_count_eq_116 :
    treeNodeCount delta5Tree0 + treeNodeCount delta5Tree1 +
    treeNodeCount delta5Tree2 + treeNodeCount delta5Tree3 +
    treeNodeCount delta5Tree4 + treeNodeCount delta5Tree5 +
    treeNodeCount delta5Tree6 + treeNodeCount delta5Tree7 = 116 := rfl

/-- Kernel verification (`decide`) that the 116-row `Δ = 5` certificate forest has complete branching coverage
    from `0..7 mod 8` down to Stage 13 (`mod 16384`) and every terminal leaf is in `delta5TerminalLeafOk`. -/
theorem delta5_forest_valid :
    checkMod8Forest delta5TerminalLeafOk
      delta5Tree0 delta5Tree1 delta5Tree2 delta5Tree3
      delta5Tree4 delta5Tree5 delta5Tree6 delta5Tree7 = true := by
  decide

/-- **Theorem 6 (End-to-End 116-Row `Δ = 5` Certificate Closure via Reusable Checker)**:
    Instantiating `reusable_slice_certificate_sound` with `delta5_forest_valid` proves that if every
    terminal leaf `(s, M, r, reason)` in `delta5TerminalLeafOk` refutes its progression `r + q * M`,
    then **no candidate `n : Nat` in slice `Δ = 5` survives**. -/
theorem delta5_full_116row_certificate_closure (Survives : Nat → Prop)
    (hLeafSound : ∀ s M r reason,
      delta5TerminalLeafOk s M r reason = true → ∀ q : Nat, ¬ Survives (r + q * M)) :
    ∀ n : Nat, ¬ Survives n :=
  reusable_slice_certificate_sound Survives delta5TerminalLeafOk
    delta5Tree0 delta5Tree1 delta5Tree2 delta5Tree3
    delta5Tree4 delta5Tree5 delta5Tree6 delta5Tree7
    delta5_forest_valid hLeafSound

#print axioms rawWave_twoDepth_stateReturn_sound
#print axioms rawWave_twoDepth_stateReturn_multiples
#print axioms residueLift_dyadic_sound
#print axioms reconLeft_cone_locality
#print axioms delta5_branchA_n2_latest_failure_stage4
#print axioms delta5_branchA_n3_latest_failure_stage2
#print axioms delta5_nonBranchA_n0_n1_latest_failure_bounds
#print axioms checkTerminalProbeWitness_sound
#print axioms reusable_slice_certificate_sound
#print axioms delta5_forest_node_count_eq_116
#print axioms delta5_forest_valid
#print axioms delta5_full_116row_certificate_closure

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §7. Concrete `Δ = 5` Survival Predicate, Coordinate Identity & Even-Column Forcing
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Sub-diagonal `j` at boundary `M` and stage `s` (`reconLeft a (M + s) (s + j)`). -/
def subDiag (a : Nat → Bool) (M j s : Nat) : Bool :=
  reconLeft a (M + s) (s + j)

/-- **Concrete `Δ = 5` Candidate-Survival Predicate (`Delta5CandidateSurvivesFor a n`)**:
    A Branch-A candidate carrier `a : Nat → Bool` with first-one index `n` (`n ≥ 2`) survives on
    the `Δ = 5` boundary (`M = 2 * n + 5`) iff:
    1. `2 ≤ n` (Branch A domain),
    2. `∀ i < n, a i = false` (leading zeros before `n`),
    3. `a n = true` and `a (n + 1) = false` (first active carrier block `10`),
    4. `∀ i : Nat, (a i && a (i + 1)) = false` (Golden-Mean / no adjacent `11` invariant),
    5. `∀ s : Nat, subDiag a (2 * n + 5) 0 s = true ∧ subDiag a (2 * n + 5) 1 s = true`
       (both boundary sub-diagonals `j = 0` and `j = 1` survive at all stages `s`). -/
structure Delta5CandidateSurvivesFor (a : Nat → Bool) (n : Nat) : Prop where
  hBranchA : 2 ≤ n
  hLeadZero : ∀ i < n, a i = false
  hFirstOne : a n = true
  hSecondZero : a (n + 1) = false
  hGoldenMean : ∀ i : Nat, (a i && a (i + 1)) = false
  hBoundary : ∀ s : Nat,
    subDiag a (2 * n + 5) 0 s = true ∧
    subDiag a (2 * n + 5) 1 s = true

/-- **Existential `Δ = 5` Slice-Survival Predicate (`Delta5SliceSurvives n`)**:
    Index `n` survives in the `Δ = 5` slice iff there exists a carrier `a` satisfying
    `Delta5CandidateSurvivesFor a n`. -/
def Delta5SliceSurvives (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta5CandidateSurvivesFor a n

/-- Relative 1-indexed carrier `u k = a (n + k - 1)` for `k ≥ 1`, with `u 0 = false`. -/
def relCarrier (a : Nat → Bool) (n : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => a (n + k)

/-- In the leading-zero region `d + r ≤ 2 * n + 1`, `reconLeft a d r = decide (d % 2 = 1)` for all `d ≥ 1`. -/
theorem reconLeft_leadZero_region (a : Nat → Bool) (n : Nat)
    (hLeadZero : ∀ i < n, a i = false) :
    ∀ (d r : Nat),
      1 ≤ d → d + r ≤ 2 * n + 1 →
      reconLeft a d r = decide (d % 2 = 1)
  | 0, _, hd, _ => by omega
  | 1, r, _, hBound => by
      dsimp only [reconLeft]
      by_cases hEven : r % 2 = 0
      · simp [hEven]
      · have hLt : r / 2 < n := by omega
        simp [hEven, hLeadZero (r / 2) hLt]
  | d + 2, r, _, hBound => by
      dsimp only [reconLeft, recoverLeftBit]
      have ih1 := reconLeft_leadZero_region a n hLeadZero (d + 1) (r + 1) (by omega) (by omega)
      have ih2 := reconLeft_leadZero_region a n hLeadZero (d + 1) r (by omega) (by omega)
      rw [ih1, ih2]
      have hOrTrue : (decide ((d + 1) % 2 = 1) || reconLeft a d r) = true := by
        cases d with
        | zero =>
            rfl
        | succ d' =>
            have ih3 := reconLeft_leadZero_region a n hLeadZero (d' + 1) r (by omega) (by omega)
            rw [ih3]
            rcases (by omega : (d' + 2) % 2 = 1 ∨ (d' + 1) % 2 = 1) with h1 | h2
            · rw [decide_eq_true h1, Bool.true_or]
            · rw [decide_eq_true h2, Bool.or_true]
      rw [hOrTrue]
      rcases (by omega : (d + 1) % 2 = 0 ∨ (d + 1) % 2 = 1) with hEven | hOdd
      · have h1 : decide ((d + 1) % 2 = 1) = false := decide_eq_false (by omega)
        have h2 : decide ((d + 2) % 2 = 1) = true := decide_eq_true (by omega)
        rw [h1, h2]; rfl
      · have h1 : decide ((d + 1) % 2 = 1) = true := decide_eq_true hOdd
        have h2 : decide ((d + 2) % 2 = 1) = false := decide_eq_false (by omega)
        rw [h1, h2]; rfl

/-- **Coordinate Identity (`reconLeft_eq_rawWave`)**:
    Under the leading-zero hypothesis `∀ i < n, a i = false`, whenever `d + r = 2 * n + delta`,
    `reconLeft a d r = rawWave (relCarrier a n) delta d`. -/
theorem reconLeft_eq_rawWave (a : Nat → Bool) (n : Nat)
    (hLeadZero : ∀ i < n, a i = false) :
    ∀ (delta d r : Nat),
      d + r = 2 * n + delta →
      reconLeft a d r = rawWave (relCarrier a n) delta d
  | 0, 0, r, hCoord => by
      dsimp only [reconLeft, rawWave]
      exact decide_eq_true (by omega)
  | 0, d + 1, r, hCoord => by
      rw [reconLeft_leadZero_region a n hLeadZero (d + 1) r (by omega) (by omega)]
      rfl
  | 1, 0, r, hCoord => by
      dsimp only [reconLeft, rawWave]
      exact decide_eq_false (by omega)
  | 1, d + 1, r, hCoord => by
      rw [reconLeft_leadZero_region a n hLeadZero (d + 1) r (by omega) (by omega)]
      rfl
  | delta + 2, 0, r, hCoord => by
      dsimp only [reconLeft, rawWave]
      have hMod : (r % 2 = 0) ↔ ((delta + 2) % 2 = 0) := by omega
      simp [hMod]
  | delta + 2, 1, r, hCoord => by
      dsimp only [reconLeft, rawWave]
      by_cases hOdd : (delta + 2) % 2 = 1
      · have hEvenR : r % 2 = 0 := by omega
        simp only [hOdd, hEvenR, ↓reduceIte]
      · have hOddR : ¬ (r % 2 = 0) := by omega
        have hDivPos : (delta + 2) / 2 = delta / 2 + 1 := by omega
        have hDivR : r / 2 = n + delta / 2 := by omega
        simp only [hOdd, hOddR, ↓reduceIte, hDivPos, hDivR, relCarrier]
  | delta + 2, d + 2, r, hCoord => by
      dsimp only [reconLeft, rawWave]
      have ih2 := reconLeft_eq_rawWave a n hLeadZero (delta + 2) (d + 1) (r + 1) (by omega)
      have ih1 := reconLeft_eq_rawWave a n hLeadZero (delta + 1) (d + 1) r (by omega)
      have ih0 := reconLeft_eq_rawWave a n hLeadZero delta d r (by omega)
      rw [ih2, ih1, ih0]

/-- **Prefix Locality for `rawWave` with Endpoint Included (`rawWave_prefix_locality`)**:
    If `u k = v k` for all `1 ≤ k` with `2 * k ≤ delta`, then `rawWave u delta d = rawWave v delta d` for all `d`. -/
theorem rawWave_prefix_locality (u v : Nat → Bool) :
    ∀ (delta d : Nat),
      (∀ k : Nat, 1 ≤ k → 2 * k ≤ delta → u k = v k) →
      rawWave u delta d = rawWave v delta d
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | 1, d, _ => by cases d <;> rfl
  | _ + 2, 0, _ => rfl
  | delta + 2, 1, hEq => by
      dsimp only [rawWave]
      by_cases hOdd : (delta + 2) % 2 = 1
      · simp only [hOdd, ↓reduceIte]
      · simp only [hOdd, ↓reduceIte]
        have h1 : 1 ≤ (delta + 2) / 2 := by omega
        have h2 : 2 * ((delta + 2) / 2) ≤ delta + 2 := by omega
        rw [hEq ((delta + 2) / 2) h1 h2]
  | delta + 2, d + 2, hEq => by
      dsimp only [rawWave]
      have ih2 := rawWave_prefix_locality u v (delta + 2) (d + 1) hEq
      have ih1 := rawWave_prefix_locality u v (delta + 1) (d + 1) (fun k hk1 hk2 => hEq k hk1 (by omega))
      have ih0 := rawWave_prefix_locality u v delta d (fun k hk1 hk2 => hEq k hk1 (by omega))
      rw [ih2, ih1, ih0]

/-- Carrier with the top bit at index `m` zeroed out (`false`). -/
def zeroTop (u : Nat → Bool) (m : Nat) : Nat → Bool :=
  fun k => if k = m then false else u k

theorem recoverLeftBit_xor_left (flip p q r : Bool) :
    recoverLeftBit (xor flip p) q r = xor flip (recoverLeftBit p q r) := by
  cases flip <;> cases p <;> cases q <;> cases r <;> rfl

/-- **Even-Column Newest-Bit Forcing Lemma (`rawWave_even_col_top_bit_xor`)**:
    On the exact domain `1 ≤ m` and `1 ≤ d`,
    `rawWave u (2 * m) d = xor (u m) (rawWave (zeroTop u m) (2 * m) d)`. -/
theorem rawWave_even_col_top_bit_xor (u : Nat → Bool) (m : Nat) (hm : 1 ≤ m) :
    ∀ d : Nat, 1 ≤ d →
      rawWave u (2 * m) d = xor (u m) (rawWave (zeroTop u m) (2 * m) d)
  | 0, hd => by omega
  | 1, _ => by
      have hCol : 2 * m = (2 * m - 2) + 2 := by omega
      rw [hCol]
      dsimp only [rawWave, zeroTop]
      have hEven : ¬ (((2 * m - 2) + 2) % 2 = 1) := by omega
      have hDiv : ((2 * m - 2) + 2) / 2 = m := by omega
      simp only [hEven, ↓reduceIte, hDiv]
      cases u m <;> rfl
  | d + 2, _ => by
      have ih := rawWave_even_col_top_bit_xor u m hm (d + 1) (by omega)
      have hCol : 2 * m = (2 * m - 2) + 2 := by omega
      have hStepL : rawWave u (2 * m) (d + 2) =
          recoverLeftBit (rawWave u (2 * m) (d + 1)) (rawWave u (2 * m - 1) (d + 1)) (rawWave u (2 * m - 2) d) := by
        conv => lhs; rw [hCol]
        dsimp only [rawWave]
        have h1 : (2 * m - 2) + 2 = 2 * m := by omega
        have h2 : (2 * m - 2) + 1 = 2 * m - 1 := by omega
        rw [h1, h2]
      have hStepR : rawWave (zeroTop u m) (2 * m) (d + 2) =
          recoverLeftBit (rawWave (zeroTop u m) (2 * m) (d + 1)) (rawWave (zeroTop u m) (2 * m - 1) (d + 1)) (rawWave (zeroTop u m) (2 * m - 2) d) := by
        conv => lhs; rw [hCol]
        dsimp only [rawWave]
        have h1 : (2 * m - 2) + 2 = 2 * m := by omega
        have h2 : (2 * m - 2) + 1 = 2 * m - 1 := by omega
        rw [h1, h2]
      have hLoc1 : rawWave u (2 * m - 1) (d + 1) = rawWave (zeroTop u m) (2 * m - 1) (d + 1) := by
        apply rawWave_prefix_locality
        intro k _hk1 hk2
        have hNe : k ≠ m := by omega
        simp [zeroTop, hNe]
      have hLoc0 : rawWave u (2 * m - 2) d = rawWave (zeroTop u m) (2 * m - 2) d := by
        apply rawWave_prefix_locality
        intro k _hk1 hk2
        have hNe : k ≠ m := by omega
        simp [zeroTop, hNe]
      rw [hStepL, hStepR, ih, hLoc1, hLoc0]
      exact recoverLeftBit_xor_left _ _ _ _

theorem rawWave_even_col_depth0 (u v : Nat → Bool) (m : Nat) (hm : 1 ≤ m) :
    rawWave u (2 * m) 0 = rawWave v (2 * m) 0 := by
  have hCol : 2 * m = (2 * m - 2) + 2 := by omega
  rw [hCol]
  rfl

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §8. Verified `PTree` Periodic Column Evaluator, Regression Tests & Stage-13 Proof
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

def stepAlignedList : Bool → List Bool → List Bool → List Bool
  | _, [], _ => []
  | _, _, [] => []
  | acc, b1 :: rest1, b0 :: rest0 =>
      match xor acc (b1 || b0) with
      | true => true :: stepAlignedList true rest1 rest0
      | false => false :: stepAlignedList false rest1 rest0

def lastBool : Bool → List Bool → Bool
  | d, [] => d
  | _, b :: bs => lastBool b bs

inductive PTree where
  | leaf : Bool → PTree
  | node : PTree → PTree → PTree
  deriving DecidableEq, Repr

def PTree.toList : PTree → List Bool
  | .leaf b => [b]
  | .node l r => l.toList ++ r.toList

def negPTree : PTree → PTree
  | PTree.leaf true => PTree.leaf false
  | PTree.leaf false => PTree.leaf true
  | PTree.node l r => PTree.node (negPTree l) (negPTree r)

def negList : List Bool → List Bool
  | [] => []
  | true :: bs => false :: negList bs
  | false :: bs => true :: negList bs

def stepPTree : Bool → PTree → PTree → (PTree × Bool)
  | acc, PTree.leaf b1, PTree.leaf b0 =>
      match xor acc (b1 || b0) with
      | true => (PTree.leaf true, true)
      | false => (PTree.leaf false, false)
  | acc, PTree.node l1 r1, PTree.node l0 r0 =>
      match stepPTree acc l1 l0 with
      | (outL, true) =>
          match stepPTree true r1 r0 with
          | (outR, accEnd) => (PTree.node outL outR, accEnd)
      | (outL, false) =>
          match stepPTree false r1 r0 with
          | (outR, accEnd) => (PTree.node outL outR, accEnd)
  | acc, _, _ => (PTree.leaf acc, acc)

def getPTree : PTree → Nat → Nat → Bool
  | PTree.leaf b, _, _ => b
  | PTree.node l r, half, idx =>
      if idx < half then
        getPTree l (half / 2) idx
      else
        getPTree r (half / 2) (idx - half)

def listGetBool : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k + 1 => listGetBool bs k

def stepPeriodicCol (delta2 p : Nat) (topBit : Bool)
    (trans0 : List Bool) (per0 : PTree) (trans1 : List Bool) (per1 : PTree) :
    (Nat × List Bool × PTree × List Bool × PTree) :=
  let c0 := decide (delta2 % 2 = 0)
  let c1 := if delta2 % 2 = 1 then true else !topBit
  let transMid := stepAlignedList c1 trans1.tail trans0
  let accStart := lastBool c1 transMid
  let trans2 := c0 :: c1 :: transMid
  let (rawPer2, accEnd) := stepPTree accStart per1 per0
  if accEnd == accStart then
    (p, trans1, per1, trans2, rawPer2)
  else
    (2 * p, trans1, PTree.node per1 per1, trans2, PTree.node rawPer2 (negPTree rawPer2))

def buildPeriodicCols (u : Nat → Bool) : Nat → Nat → Nat →
    List Bool → PTree → List Bool → PTree →
    (Nat × List Bool × PTree × List Bool × PTree)
  | 0, _, p, trans0, per0, trans1, per1 => (p, trans0, per0, trans1, per1)
  | rem + 1, delta2, p, trans0, per0, trans1, per1 =>
      match stepPeriodicCol delta2 p (u (delta2 / 2)) trans0 per0 trans1 per1 with
      | (p', t0', p0', t1', p1') =>
          buildPeriodicCols u rem (delta2 + 1) p' t0' p0' t1' p1'

def initPeriodicCols12 (u : Nat → Bool) : (Nat × List Bool × PTree × List Bool × PTree) :=
  let b1 := u 1
  let nb1 := !b1
  let per1 := PTree.node (PTree.leaf true) (PTree.leaf false)
  let per2 := PTree.node (PTree.leaf b1) (PTree.leaf nb1)
  (2, [false], per1, [true, nb1], per2)

def evalPeriodicCol (delta p : Nat) (trans : List Bool) (per : PTree) (d : Nat) : Bool :=
  if d < delta then
    listGetBool trans d
  else
    getPTree per (p / 2) ((d - delta) % p)

def flipColFrom1 (b : Bool) (trans : List Bool) (per : PTree) : (List Bool × PTree) :=
  match b with
  | false => (trans, per)
  | true =>
      match trans with
      | [] => ([], negPTree per)
      | c0 :: rest => (c0 :: negList rest, negPTree per)

/-- Prefix `10` (`u 1 = true, u 2 = false`). -/
def uPrefix10 : Nat → Bool
  | 1 => true
  | 2 => false
  | _ => false

/-- Differential regression test: Prefix `10` at depth `2` across columns `delta = 1 .. 6`. -/
theorem test_diff_prefix10_depth2 :
    let (p0, t1, p1, t2, p2) := initPeriodicCols12 uPrefix10
    let (p3, _, _, t3, p3Tree) := buildPeriodicCols uPrefix10 1 3 p0 t1 p1 t2 p2
    let (p4, _, _, t4, p4Tree) := buildPeriodicCols uPrefix10 2 3 p0 t1 p1 t2 p2
    let (p5, _, _, t5, p5Tree) := buildPeriodicCols uPrefix10 3 3 p0 t1 p1 t2 p2
    let (p6, _, _, t6, p6Tree) := buildPeriodicCols uPrefix10 4 3 p0 t1 p1 t2 p2
    (evalPeriodicCol 1 p0 t1 p1 2 == rawWave uPrefix10 1 2) &&
    (evalPeriodicCol 2 p0 t2 p2 2 == rawWave uPrefix10 2 2) &&
    (evalPeriodicCol 3 p3 t3 p3Tree 2 == rawWave uPrefix10 3 2) &&
    (evalPeriodicCol 4 p4 t4 p4Tree 2 == rawWave uPrefix10 4 2) &&
    (evalPeriodicCol 5 p5 t5 p5Tree 2 == rawWave uPrefix10 5 2) &&
    (evalPeriodicCol 6 p6 t6 p6Tree 2 == rawWave uPrefix10 6 2) = true := by
  decide

def checkColAgreementRange (u : Nat → Bool) (delta p : Nat) (trans : List Bool) (per : PTree) : Nat → Bool
  | 0 => evalPeriodicCol delta p trans per 0 == rawWave u delta 0
  | d + 1 =>
      (evalPeriodicCol delta p trans per (d + 1) == rawWave u delta (d + 1)) &&
      checkColAgreementRange u delta p trans per d

/-- Differential regression test: Prefix `10` across all depths `0 ≤ d ≤ 16` for columns `1 .. 6`. -/
theorem test_diff_prefix10_full_grid :
    let (p0, t1, p1, t2, p2) := initPeriodicCols12 uPrefix10
    let (p3, _, _, t3, p3Tree) := buildPeriodicCols uPrefix10 1 3 p0 t1 p1 t2 p2
    let (p4, _, _, t4, p4Tree) := buildPeriodicCols uPrefix10 2 3 p0 t1 p1 t2 p2
    let (p5, _, _, t5, p5Tree) := buildPeriodicCols uPrefix10 3 3 p0 t1 p1 t2 p2
    let (p6, _, _, t6, p6Tree) := buildPeriodicCols uPrefix10 4 3 p0 t1 p1 t2 p2
    checkColAgreementRange uPrefix10 1 p0 t1 p1 16 &&
    checkColAgreementRange uPrefix10 2 p0 t2 p2 16 &&
    checkColAgreementRange uPrefix10 3 p3 t3 p3Tree 16 &&
    checkColAgreementRange uPrefix10 4 p4 t4 p4Tree 16 &&
    checkColAgreementRange uPrefix10 5 p5 t5 p5Tree 16 &&
    checkColAgreementRange uPrefix10 6 p6 t6 p6Tree 16 = true := by
  decide

def ValidPTree : PTree → Nat → Prop
  | .leaf _, sz => sz = 1
  | .node l r, sz => sz % 2 = 0 ∧ 0 < sz ∧ ValidPTree l (sz / 2) ∧ ValidPTree r (sz / 2)

theorem ValidPTree.pos {t : PTree} {sz : Nat} (h : ValidPTree t sz) : 0 < sz := by
  cases t with
  | leaf _ => dsimp [ValidPTree] at h; omega
  | node _ _ => exact h.2.1

theorem ValidPTree.leaf (b : Bool) : ValidPTree (.leaf b) 1 := rfl

theorem ValidPTree.node {l r : PTree} {half : Nat}
    (hl : ValidPTree l half) (hr : ValidPTree r half) :
    ValidPTree (.node l r) (2 * half) := by
  have hPos : 0 < half := hl.pos
  have hDiv : (2 * half) / 2 = half := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hDiv]; exact hl
  · rw [hDiv]; exact hr

theorem ValidPTree.toList_length {t : PTree} {sz : Nat} (h : ValidPTree t sz) :
    t.toList.length = sz := by
  induction t generalizing sz with
  | leaf _ =>
      dsimp [ValidPTree, PTree.toList] at h ⊢
      omega
  | node l r ihL ihR =>
      rcases h with ⟨hEven, hPos, hl, hr⟩
      dsimp [PTree.toList]
      rw [List.length_append, ihL hl, ihR hr]
      omega

theorem listGetBool_append (l1 l2 : List Bool) (k : Nat) :
    listGetBool (l1 ++ l2) k =
      if k < l1.length then listGetBool l1 k else listGetBool l2 (k - l1.length) := by
  induction l1 generalizing k with
  | nil => simp
  | cons b bs ih =>
      cases k with
      | zero => rfl
      | succ k' =>
          simp only [List.cons_append, listGetBool, List.length_cons]
          rw [ih k']
          by_cases h : k' < bs.length
          · have h1 : k' + 1 < bs.length + 1 := by omega
            simp [h, h1]
          · have h1 : ¬ (k' + 1 < bs.length + 1) := by omega
            have hSub : k' + 1 - (bs.length + 1) = k' - bs.length := by omega
            simp [h, h1, hSub]

theorem getPTree_eq_listGetBool {t : PTree} {sz : Nat} (h : ValidPTree t sz) :
    ∀ idx < sz, getPTree t (sz / 2) idx = listGetBool t.toList idx := by
  induction t generalizing sz with
  | leaf b =>
      intro idx hIdx
      dsimp [ValidPTree] at h
      have h0 : idx = 0 := by omega
      subst h0; rfl
  | node l r ihL ihR =>
      rcases h with ⟨hEven, hPos, hl, hr⟩
      intro idx hIdx
      dsimp [getPTree, PTree.toList]
      rw [listGetBool_append, hl.toList_length]
      by_cases hLt : idx < sz / 2
      · simp [hLt, ihL hl idx hLt]
      · have hSubLt : idx - sz / 2 < sz / 2 := by omega
        simp [hLt, ihR hr (idx - sz / 2) hSubLt]

theorem negList_length (l : List Bool) : (negList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [negList, ih]

theorem listGetBool_negList (l : List Bool) (k : Nat) (hk : k < l.length) :
    listGetBool (negList l) k = !(listGetBool l k) := by
  induction l generalizing k with
  | nil => contradiction
  | cons b bs ih =>
      cases k with
      | zero => cases b <;> rfl
      | succ k' =>
          have hk' : k' < bs.length := by
            simp only [List.length_cons] at hk; omega
          cases b <;> exact ih k' hk'

theorem ValidPTree.neg {t : PTree} {sz : Nat} (h : ValidPTree t sz) :
    ValidPTree (negPTree t) sz := by
  induction t generalizing sz with
  | leaf b => cases b <;> exact h
  | node l r ihL ihR =>
      rcases h with ⟨hEven, hPos, hl, hr⟩
      exact ⟨hEven, hPos, ihL hl, ihR hr⟩

theorem negPTree_toList (t : PTree) : (negPTree t).toList = negList t.toList := by
  induction t with
  | leaf b => cases b <;> rfl
  | node l r ihL ihR =>
      dsimp [negPTree, PTree.toList]
      rw [ihL, ihR]
      clear ihL ihR
      induction l.toList with
      | nil => rfl
      | cons b bs ih => cases b <;> simp [negList, ih]

theorem listGetBool_tail (l : List Bool) (k : Nat) :
    listGetBool l.tail k = listGetBool l (k + 1) := by
  cases l with
  | nil => rfl
  | cons _ _ => rfl

theorem stepAlignedList_cons (acc b1 b0 : Bool) (rest1 rest0 : List Bool) :
    stepAlignedList acc (b1 :: rest1) (b0 :: rest0) =
      let next := xor acc (b1 || b0)
      next :: stepAlignedList next rest1 rest0 := by
  dsimp [stepAlignedList]
  cases xor acc (b1 || b0) <;> rfl

theorem lastBool_append (d : Bool) (l1 l2 : List Bool) :
    lastBool d (l1 ++ l2) = lastBool (lastBool d l1) l2 := by
  induction l1 generalizing d with
  | nil => rfl
  | cons b bs ih => exact ih b

theorem stepAlignedList_append (acc : Bool) (l1 r1 l0 r0 : List Bool)
    (hLen : l1.length = l0.length) :
    stepAlignedList acc (l1 ++ r1) (l0 ++ r0) =
      let outL := stepAlignedList acc l1 l0
      outL ++ stepAlignedList (lastBool acc outL) r1 r0 := by
  induction l1 generalizing acc l0 with
  | nil =>
      cases l0 with
      | nil => rfl
      | cons _ _ => contradiction
  | cons b1 bs1 ih =>
      cases l0 with
      | nil => contradiction
      | cons b0 bs0 =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
          simp only [List.cons_append, stepAlignedList_cons, lastBool]
          rw [ih (xor acc (b1 || b0)) bs0 hLen]

theorem stepPTree_spec {t1 t0 : PTree} {sz : Nat} (h1 : ValidPTree t1 sz) (h0 : ValidPTree t0 sz)
    (acc : Bool) :
    ValidPTree (stepPTree acc t1 t0).1 sz ∧
    (stepPTree acc t1 t0).1.toList = stepAlignedList acc t1.toList t0.toList ∧
    (stepPTree acc t1 t0).2 = lastBool acc (stepPTree acc t1 t0).1.toList := by
  induction t1 generalizing t0 sz acc with
  | leaf b1 =>
      dsimp [ValidPTree] at h1
      cases t0 with
      | leaf b0 =>
          subst h1
          dsimp [stepPTree, PTree.toList, stepAlignedList, lastBool, ValidPTree]
          cases xor acc (b1 || b0) <;> exact ⟨rfl, rfl, rfl⟩
      | node l0 r0 =>
          rcases h0 with ⟨hEven, hPos, _⟩
          omega
  | node l1 r1 ihL ihR =>
      rcases h1 with ⟨hEven, hPos, hl1, hr1⟩
      cases t0 with
      | leaf b0 =>
          dsimp [ValidPTree] at h0
          omega
      | node l0 r0 =>
          rcases h0 with ⟨_, _, hl0, hr0⟩
          have hUnfold :
              stepPTree acc (.node l1 r1) (.node l0 r0) =
                let resL := stepPTree acc l1 l0
                let resR := stepPTree resL.2 r1 r0
                (PTree.node resL.1 resR.1, resR.2) := by
            dsimp [stepPTree]
            rcases stepPTree acc l1 l0 with ⟨outL, accMid⟩
            cases accMid <;> rfl
          rw [hUnfold]
          dsimp only
          have ⟨hValidL, hListL, hAccL⟩ := ihL hl1 hl0 acc
          have ⟨hValidR, hListR, hAccR⟩ := ihR hr1 hr0 (stepPTree acc l1 l0).2
          refine ⟨⟨hEven, hPos, hValidL, hValidR⟩, ?_, ?_⟩
          · dsimp [PTree.toList]
            rw [hListL, hListR, hAccL, hListL]
            have hLen : l1.toList.length = l0.toList.length := by
              rw [hl1.toList_length, hl0.toList_length]
            exact (stepAlignedList_append acc l1.toList r1.toList l0.toList r0.toList hLen).symm
          · dsimp [PTree.toList]
            rw [lastBool_append, ← hAccL, hAccR]

theorem stepAlignedList_rawWave (u : Nat → Bool) (delta : Nat) :
    ∀ (l1 l0 : List Bool) (d₀ : Nat) (acc : Bool),
      l1.length = l0.length →
      acc = rawWave u (delta + 2) (d₀ + 1) →
      (∀ k < l1.length, listGetBool l1 k = rawWave u (delta + 1) (d₀ + 1 + k)) →
      (∀ k < l0.length, listGetBool l0 k = rawWave u delta (d₀ + k)) →
      (stepAlignedList acc l1 l0).length = l1.length ∧
      (∀ k < l1.length, listGetBool (stepAlignedList acc l1 l0) k = rawWave u (delta + 2) (d₀ + 2 + k)) ∧
      lastBool acc (stepAlignedList acc l1 l0) = rawWave u (delta + 2) (d₀ + 1 + l1.length)
  | [], [], d₀, acc, _, hAcc, _, _ => by
      refine ⟨rfl, ?_, ?_⟩
      · intro k hk; contradiction
      · dsimp [stepAlignedList, lastBool]
        have hEq : d₀ + 1 + 0 = d₀ + 1 := by omega
        rw [hEq, hAcc]
  | [], _ :: _, _, _, hLen, _, _, _ => by contradiction
  | _ :: _, [], _, _, hLen, _, _, _ => by contradiction
  | b1 :: rest1, b0 :: rest0, d₀, acc, hLen, hAcc, hl1, hl0 => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
      rw [stepAlignedList_cons]
      dsimp only
      have hb1 : b1 = rawWave u (delta + 1) (d₀ + 1) := by
        have h0 := hl1 0 (by simp)
        simpa [listGetBool] using h0
      have hb0 : b0 = rawWave u delta d₀ := by
        have h0 := hl0 0 (by simp)
        simpa [listGetBool] using h0
      have hNext : xor acc (b1 || b0) = rawWave u (delta + 2) ((d₀ + 1) + 1) := by
        rw [hAcc, hb1, hb0]; rfl
      have hl1' : ∀ k < rest1.length, listGetBool rest1 k = rawWave u (delta + 1) ((d₀ + 1) + 1 + k) := by
        intro k hk
        have hSucc := hl1 (k + 1) (by simp; omega)
        have hIdx : d₀ + 1 + (k + 1) = (d₀ + 1) + 1 + k := by omega
        rw [← hIdx]; exact hSucc
      have hl0' : ∀ k < rest0.length, listGetBool rest0 k = rawWave u delta ((d₀ + 1) + k) := by
        intro k hk
        have hSucc := hl0 (k + 1) (by simp; omega)
        have hIdx : d₀ + (k + 1) = (d₀ + 1) + k := by omega
        rw [← hIdx]; exact hSucc
      have ⟨ihLen, ihGet, ihLast⟩ :=
        stepAlignedList_rawWave u delta rest1 rest0 (d₀ + 1) (xor acc (b1 || b0)) hLen hNext hl1' hl0'
      refine ⟨by simp [ihLen], ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => dsimp [listGetBool]; exact hNext
        | succ k' =>
            dsimp [listGetBool]
            have hk' : k' < rest1.length := by
              simp only [List.length_cons] at hk; omega
            have hEq := ihGet k' hk'
            have hIdx : (d₀ + 1) + 2 + k' = d₀ + 2 + (k' + 1) := by omega
            rw [← hIdx]; exact hEq
      · dsimp [lastBool]
        have hIdx : (d₀ + 1) + 1 + rest1.length = d₀ + 1 + (rest1.length + 1) := by omega
        rw [← hIdx]; exact ihLast

theorem rawWave_col_xor_shift (u : Nat → Bool) (delta p : Nat)
    (hPer0 : ∀ d, delta ≤ d → rawWave u delta (d + p) = rawWave u delta d)
    (hPer1 : ∀ d, delta + 1 ≤ d → rawWave u (delta + 1) (d + p) = rawWave u (delta + 1) d) :
    ∀ k : Nat,
      rawWave u (delta + 2) (delta + 1 + k + p) =
        xor (xor (rawWave u (delta + 2) (delta + 1 + p)) (rawWave u (delta + 2) (delta + 1)))
            (rawWave u (delta + 2) (delta + 1 + k))
  | 0 => by
      have h0 : delta + 1 + 0 = delta + 1 := by omega
      rw [h0]
      cases rawWave u (delta + 2) (delta + 1 + p) <;>
      cases rawWave u (delta + 2) (delta + 1) <;> rfl
  | k + 1 => by
      have ih := rawWave_col_xor_shift u delta p hPer0 hPer1 k
      have hL : delta + 1 + (k + 1) + p = (delta + k + p) + 2 := by omega
      have hR : delta + 1 + (k + 1) = (delta + k) + 2 := by omega
      have hL1 : (delta + k + p) + 1 = delta + 1 + k + p := by omega
      have hR1 : (delta + k) + 1 = delta + 1 + k := by omega
      have h0 : delta + k + p = (delta + k) + p := by omega
      rw [hL, hR]
      dsimp [rawWave]
      rw [hL1, hR1, ih, hPer1 (delta + 1 + k) (by omega), h0, hPer0 (delta + k) (by omega)]
      exact recoverLeftBit_xor_left _ _ _ _

/-- **Formal Indexing Invariant for a Periodic Column (`ValidPeriodicCol`)**:
    For column `delta ≥ 1` and period `p`:
    1. `p` is even and `ValidPTree per p` (`per` has power-of-2 size `p > 0`),
    2. `trans` has length `delta` and stores `rawWave u delta d` for `0 ≤ d < delta`,
    3. `per.toList` has length `p` and stores `rawWave u delta (delta + k)` for `0 ≤ k < p`,
    4. `rawWave u delta (d + p) = rawWave u delta d` for all `d ≥ delta`. -/
structure ValidPeriodicCol (u : Nat → Bool) (delta p : Nat) (trans : List Bool) (per : PTree) : Prop where
  hEven : p % 2 = 0
  hTree : ValidPTree per p
  hTransLen : trans.length = delta
  hTransVal : ∀ d < delta, listGetBool trans d = rawWave u delta d
  hPerVal : ∀ k < p, listGetBool per.toList k = rawWave u delta (delta + k)
  hPeriodic : ∀ d, delta ≤ d → rawWave u delta (d + p) = rawWave u delta d

theorem ValidPeriodicCol.congr_carrier {u v : Nat → Bool} {delta p : Nat} {trans : List Bool} {per : PTree}
    (hValid : ValidPeriodicCol u delta p trans per)
    (hEq : ∀ k : Nat, 1 ≤ k → 2 * k ≤ delta → u k = v k) :
    ValidPeriodicCol v delta p trans per := by
  refine
    { hEven := hValid.hEven
      hTree := hValid.hTree
      hTransLen := hValid.hTransLen
      hTransVal := ?_
      hPerVal := ?_
      hPeriodic := ?_ }
  · intro d hd
    rw [hValid.hTransVal d hd, rawWave_prefix_locality u v delta d hEq]
  · intro k hk
    rw [hValid.hPerVal k hk, rawWave_prefix_locality u v delta (delta + k) hEq]
  · intro d hd
    rw [← rawWave_prefix_locality u v delta (d + p) hEq,
        ← rawWave_prefix_locality u v delta d hEq]
    exact hValid.hPeriodic d hd

theorem ValidPeriodicCol.periodic_mul {u : Nat → Bool} {delta p : Nat} {trans : List Bool} {per : PTree}
    (hValid : ValidPeriodicCol u delta p trans per) (d : Nat) (hd : delta ≤ d) :
    ∀ q : Nat, rawWave u delta (d + q * p) = rawWave u delta d
  | 0 => by
      have h0 : d + 0 * p = d := by omega
      rw [h0]
  | q + 1 => by
      have ih := hValid.periodic_mul d hd q
      have hSplit : d + (q + 1) * p = (d + q * p) + p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hSplit, hValid.hPeriodic (d + q * p) (by omega), ih]

/-- **Main Evaluator Correspondence Theorem (`evalPeriodicCol_eq_rawWave`)**:
    Whenever `ValidPeriodicCol u delta p trans per` holds, `evalPeriodicCol delta p trans per d`
    equals `rawWave u delta d` for **every** depth `d : Nat`. -/
theorem evalPeriodicCol_eq_rawWave {u : Nat → Bool} {delta p : Nat} {trans : List Bool} {per : PTree}
    (hValid : ValidPeriodicCol u delta p trans per) (d : Nat) :
    evalPeriodicCol delta p trans per d = rawWave u delta d := by
  unfold evalPeriodicCol
  by_cases hLt : d < delta
  · simp [hLt, hValid.hTransVal d hLt]
  · simp only [hLt, ↓reduceIte]
    have hPos : 0 < p := hValid.hTree.pos
    have hModLt : (d - delta) % p < p := Nat.mod_lt (d - delta) hPos
    rw [getPTree_eq_listGetBool hValid.hTree ((d - delta) % p) hModLt]
    rw [hValid.hPerVal ((d - delta) % p) hModLt]
    have hDivMod : d = (delta + (d - delta) % p) + ((d - delta) / p) * p := by
      have h1 := Nat.div_add_mod (d - delta) p
      have h2 : (d - delta) / p * p = p * ((d - delta) / p) := Nat.mul_comm _ _
      omega
    have hPeriod := hValid.periodic_mul (delta + (d - delta) % p) (by omega) ((d - delta) / p)
    rw [← hDivMod] at hPeriod
    exact hPeriod.symm

theorem ValidPeriodicCol.doublePeriod {u : Nat → Bool} {delta p : Nat} {trans : List Bool} {per : PTree}
    (hValid : ValidPeriodicCol u delta p trans per) :
    ValidPeriodicCol u delta (2 * p) trans (PTree.node per per) := by
  refine
    { hEven := by omega
      hTree := ValidPTree.node hValid.hTree hValid.hTree
      hTransLen := hValid.hTransLen
      hTransVal := hValid.hTransVal
      hPerVal := ?_
      hPeriodic := ?_ }
  · intro k hk
    dsimp [PTree.toList]
    rw [listGetBool_append, hValid.hTree.toList_length]
    by_cases hLt : k < p
    · simp [hLt, hValid.hPerVal k hLt]
    · have hSubLt : k - p < p := by omega
      simp only [hLt, ↓reduceIte, hValid.hPerVal (k - p) hSubLt]
      have hShift : delta + k = (delta + (k - p)) + p := by omega
      rw [hShift, hValid.hPeriodic (delta + (k - p)) (by omega)]
  · intro d hd
    have hSplit : d + 2 * p = (d + p) + p := by omega
    rw [hSplit, hValid.hPeriodic (d + p) (by omega), hValid.hPeriodic d hd]

structure ValidPeriodicPair (u : Nat → Bool) (delta : Nat)
    (s : Nat × List Bool × PTree × List Bool × PTree) : Prop where
  col0 : ValidPeriodicCol u delta s.1 s.2.1 s.2.2.1
  col1 : ValidPeriodicCol u (delta + 1) s.1 s.2.2.2.1 s.2.2.2.2

/-- **Soundness of `stepPeriodicCol` (`stepPeriodicCol_preserves_valid`)**:
    Given valid periodic representations of columns `delta` and `delta + 1` with period `p`,
    `stepPeriodicCol (delta + 2) p topBit trans0 per0 trans1 per1` produces valid periodic representations
    of columns `delta + 1` and `delta + 2` with the updated period `p'`. -/
theorem stepPeriodicCol_preserves_valid (u : Nat → Bool) (delta p : Nat) (topBit : Bool)
    (trans0 : List Bool) (per0 : PTree) (trans1 : List Bool) (per1 : PTree)
    (hTop : (delta + 2) % 2 = 0 → topBit = u ((delta + 2) / 2))
    (h0 : ValidPeriodicCol u delta p trans0 per0)
    (h1 : ValidPeriodicCol u (delta + 1) p trans1 per1) :
    ValidPeriodicPair u (delta + 1) (stepPeriodicCol (delta + 2) p topBit trans0 per0 trans1 per1) := by
  dsimp only [stepPeriodicCol]
  let c0 := decide ((delta + 2) % 2 = 0)
  let c1 := if (delta + 2) % 2 = 1 then true else !topBit
  let transMid := stepAlignedList c1 trans1.tail trans0
  let accStart := lastBool c1 transMid
  let trans2 := c0 :: c1 :: transMid
  have hc1 : c1 = rawWave u (delta + 2) 1 := by
    dsimp only [c1, rawWave]
    by_cases hOdd : (delta + 2) % 2 = 1
    · simp only [hOdd, ↓reduceIte]
    · have hEven : (delta + 2) % 2 = 0 := by omega
      simp only [hOdd, ↓reduceIte, hTop hEven]
  have hTailLen : trans1.tail.length = delta := by
    simp [List.length_tail, h1.hTransLen]
  have hTailVal : ∀ k < trans1.tail.length, listGetBool trans1.tail k = rawWave u (delta + 1) (0 + 1 + k) := by
    intro k hk
    rw [listGetBool_tail]
    have hLt : k + 1 < delta + 1 := by omega
    have hEq := h1.hTransVal (k + 1) hLt
    have hIdx : 0 + 1 + k = k + 1 := by omega
    rw [hIdx, hEq]
  have hTrans0Val : ∀ k < trans0.length, listGetBool trans0 k = rawWave u delta (0 + k) := by
    intro k hk
    rw [h0.hTransLen] at hk
    simpa using h0.hTransVal k hk
  have ⟨hMidLen, hMidVal, hAccStart⟩ :=
    stepAlignedList_rawWave u delta trans1.tail trans0 0 c1
      (by rw [hTailLen, h0.hTransLen]) hc1 hTailVal hTrans0Val
  have hMidLen' : transMid.length = delta := by
    change (stepAlignedList c1 trans1.tail trans0).length = delta
    rw [hMidLen, hTailLen]
  have hAccStartEq : accStart = rawWave u (delta + 2) (delta + 1) := by
    change lastBool c1 (stepAlignedList c1 trans1.tail trans0) = rawWave u (delta + 2) (delta + 1)
    rw [hAccStart, hTailLen]
    have hIdx : 0 + 1 + delta = delta + 1 := by omega
    rw [hIdx]
  have hTrans2Len : trans2.length = delta + 2 := by
    change transMid.length + 2 = delta + 2
    omega
  have hTrans2Val : ∀ d < delta + 2, listGetBool trans2 d = rawWave u (delta + 2) d := by
    intro d hd
    cases d with
    | zero => rfl
    | succ d1 =>
        cases d1 with
        | zero => exact hc1
        | succ k =>
            dsimp [trans2, listGetBool]
            have hk : k < trans1.tail.length := by omega
            have hEq := hMidVal k hk
            have hIdx : 0 + 2 + k = k + 2 := by omega
            rw [← hIdx]
            exact hEq
  have ⟨hRawTree, hRawList, hAccEndList⟩ := stepPTree_spec h1.hTree h0.hTree accStart
  have hPerLenEq : per1.toList.length = per0.toList.length := by
    rw [h1.hTree.toList_length, h0.hTree.toList_length]
  have hPer1Val : ∀ k < per1.toList.length, listGetBool per1.toList k = rawWave u (delta + 1) (delta + 1 + k) := by
    intro k hk
    rw [h1.hTree.toList_length] at hk
    exact h1.hPerVal k hk
  have hPer0Val : ∀ k < per0.toList.length, listGetBool per0.toList k = rawWave u delta (delta + k) := by
    intro k hk
    rw [h0.hTree.toList_length] at hk
    exact h0.hPerVal k hk
  have ⟨_, hPer2Val, hAccEndEq⟩ :=
    stepAlignedList_rawWave u delta per1.toList per0.toList delta accStart
      hPerLenEq hAccStartEq hPer1Val hPer0Val
  rw [h1.hTree.toList_length] at hPer2Val hAccEndEq
  have hRawPerVal : ∀ k < p, listGetBool (stepPTree accStart per1 per0).1.toList k = rawWave u (delta + 2) (delta + 2 + k) := by
    intro k hk
    rw [hRawList]
    exact hPer2Val k hk
  have hAccEndVal : (stepPTree accStart per1 per0).2 = rawWave u (delta + 2) (delta + 1 + p) := by
    rw [hAccEndList, hRawList]
    exact hAccEndEq
  have hXorShift := rawWave_col_xor_shift u delta p h0.hPeriodic h1.hPeriodic
  change
    ValidPeriodicPair u (delta + 1)
      (match stepPTree accStart per1 per0 with
       | (rawPer2, accEnd) =>
         if (accEnd == accStart) = true then (p, trans1, per1, trans2, rawPer2)
         else (2 * p, trans1, PTree.node per1 per1, trans2, PTree.node rawPer2 (negPTree rawPer2)))
  rcases hStepEq : stepPTree accStart per1 per0 with ⟨rawPer2, accEnd⟩
  have hRawTree' : ValidPTree rawPer2 p := by simpa [hStepEq] using hRawTree
  have hRawPerVal' : ∀ k < p, listGetBool rawPer2.toList k = rawWave u (delta + 2) (delta + 2 + k) := by
    simpa [hStepEq] using hRawPerVal
  have hAccEndVal' : accEnd = rawWave u (delta + 2) (delta + 1 + p) := by
    simpa [hStepEq] using hAccEndVal
  dsimp only
  by_cases hEq : (accEnd == accStart) = true
  · simp only [hEq, ↓reduceIte]
    have hFlipFalse : xor (rawWave u (delta + 2) (delta + 1 + p)) (rawWave u (delta + 2) (delta + 1)) = false := by
      rw [← hAccEndVal', ← hAccStartEq]
      revert hEq
      cases accEnd <;> cases accStart <;> decide
    refine ⟨h1, ?_⟩
    refine
      { hEven := h0.hEven
        hTree := hRawTree'
        hTransLen := hTrans2Len
        hTransVal := hTrans2Val
        hPerVal := hRawPerVal'
        hPeriodic := ?_ }
    intro d hd
    have hShift := hXorShift (d - (delta + 1))
    rw [hFlipFalse] at hShift
    have hIdx1 : delta + 1 + (d - (delta + 1)) + p = d + p := by omega
    have hIdx2 : delta + 1 + (d - (delta + 1)) = d := by omega
    rw [hIdx1, hIdx2] at hShift
    simpa using hShift
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    have hFlipTrue : xor (rawWave u (delta + 2) (delta + 1 + p)) (rawWave u (delta + 2) (delta + 1)) = true := by
      rw [← hAccEndVal', ← hAccStartEq]
      revert hEq
      cases accEnd <;> cases accStart <;> decide
    have hNegShift : ∀ d, delta + 1 ≤ d → rawWave u (delta + 2) (d + p) = !(rawWave u (delta + 2) d) := by
      intro d hd
      have hShift := hXorShift (d - (delta + 1))
      rw [hFlipTrue] at hShift
      have hIdx1 : delta + 1 + (d - (delta + 1)) + p = d + p := by omega
      have hIdx2 : delta + 1 + (d - (delta + 1)) = d := by omega
      rw [hIdx1, hIdx2] at hShift
      simpa using hShift
    refine ⟨h1.doublePeriod, ?_⟩
    refine
      { hEven := by omega
        hTree := ValidPTree.node hRawTree' hRawTree'.neg
        hTransLen := hTrans2Len
        hTransVal := hTrans2Val
        hPerVal := ?_
        hPeriodic := ?_ }
    · intro k hk
      dsimp [PTree.toList]
      rw [listGetBool_append, hRawTree'.toList_length]
      by_cases hLt : k < p
      · simp [hLt, hRawPerVal' k hLt]
      · have hSubLt : k - p < p := by omega
        simp only [hLt, ↓reduceIte]
        rw [negPTree_toList, listGetBool_negList rawPer2.toList (k - p) (by rw [hRawTree'.toList_length]; exact hSubLt)]
        rw [hRawPerVal' (k - p) hSubLt]
        have hIdx : delta + 2 + k = (delta + 2 + (k - p)) + p := by omega
        rw [hIdx, hNegShift (delta + 2 + (k - p)) (by omega)]
    · intro d hd
      have hSplit : d + 2 * p = (d + p) + p := by omega
      rw [hSplit, hNegShift (d + p) (by omega), hNegShift d (by omega), Bool.not_not]

/-- Soundness of `flipColFrom1`: flipping depths `d ≥ 1` of a valid periodic column for `zeroTop u m`
    by `b = u m` yields a valid periodic column for `u` at `delta = 2 * m`. -/
theorem flipColFrom1_valid (u : Nat → Bool) (m p : Nat) (hm : 1 ≤ m)
    (b : Bool) (hb : b = u m)
    (tFalse : List Bool) (pFalse : PTree)
    (hFalse : ValidPeriodicCol (zeroTop u m) (2 * m) p tFalse pFalse) :
    ValidPeriodicCol u (2 * m) p (flipColFrom1 b tFalse pFalse).1 (flipColFrom1 b tFalse pFalse).2 := by
  subst hb
  cases hBit : u m with
  | false =>
      dsimp only [flipColFrom1]
      apply hFalse.congr_carrier
      intro k _hk1 _hk2
      dsimp [zeroTop]
      by_cases hEq : k = m
      · subst hEq; simp [hBit]
      · simp [hEq]
  | true =>
      have hXor : ∀ d, 1 ≤ d → rawWave u (2 * m) d = !(rawWave (zeroTop u m) (2 * m) d) := by
        intro d hd
        have h := rawWave_even_col_top_bit_xor u m hm d hd
        rw [hBit] at h
        simpa using h
      cases hList : tFalse with
      | nil =>
          have hLen := hFalse.hTransLen
          rw [hList] at hLen
          dsimp at hLen
          omega
      | cons c0 rest =>
          dsimp only [flipColFrom1]
          have hRestLen : rest.length = 2 * m - 1 := by
            have hLen := hFalse.hTransLen
            rw [hList] at hLen
            simp only [List.length_cons] at hLen
            omega
          refine
            { hEven := hFalse.hEven
              hTree := hFalse.hTree.neg
              hTransLen := ?_
              hTransVal := ?_
              hPerVal := ?_
              hPeriodic := ?_ }
          · simp [negList_length, hRestLen]
            omega
          · intro d hd
            cases d with
            | zero =>
                have h0 := hFalse.hTransVal 0 (by omega)
                rw [hList] at h0
                dsimp [listGetBool] at h0 ⊢
                rw [h0, rawWave_even_col_depth0 (zeroTop u m) u m hm]
            | succ k =>
                dsimp [listGetBool]
                have hk : k < rest.length := by omega
                rw [listGetBool_negList rest k hk]
                have hSucc := hFalse.hTransVal (k + 1) hd
                rw [hList] at hSucc
                dsimp [listGetBool] at hSucc
                rw [hSucc, hXor (k + 1) (by omega)]
          · intro k hk
            rw [negPTree_toList, listGetBool_negList pFalse.toList k (by rw [hFalse.hTree.toList_length]; exact hk)]
            rw [hFalse.hPerVal k hk, hXor (2 * m + k) (by omega)]
          · intro d hd
            rw [hXor (d + p) (by omega), hXor d (by omega), hFalse.hPeriodic d hd]

/-- At `delta = 2`, every step `m + 2` negates `m + 1` (`rawWave u 2 (m + 2) = !(rawWave u 2 (m + 1))`). -/
theorem rawWave_col2_step_neg (u : Nat → Bool) (m : Nat) :
    rawWave u 2 (m + 2) = !(rawWave u 2 (m + 1)) := by
  dsimp [rawWave, recoverLeftBit]
  have hOne : (decide ((m + 1) % 2 = 1) || rawWave u 0 m) = true := by
    cases m with
    | zero => rfl
    | succ m' =>
        dsimp [rawWave]
        rcases (by omega : (m' + 1) % 2 = 1 ∨ (m' + 2) % 2 = 1) with hOdd1 | hOdd2
        · rw [decide_eq_true hOdd1, Bool.or_true]
        · rw [decide_eq_true hOdd2, Bool.true_or]
  rw [hOne]
  cases rawWave u 2 (m + 1) <;> rfl

/-- Base case: `initPeriodicCols12 u` satisfies `ValidPeriodicPair u 1`. -/
theorem initPeriodicCols12_valid (u : Nat → Bool) :
    ValidPeriodicPair u 1 (initPeriodicCols12 u) := by
  refine ⟨?_, ?_⟩
  · dsimp only [initPeriodicCols12]
    refine
      { hEven := rfl
        hTree := ValidPTree.node (ValidPTree.leaf true) (ValidPTree.leaf false)
        hTransLen := rfl
        hTransVal := ?_
        hPerVal := ?_
        hPeriodic := ?_ }
    · intro d hd
      have h0 : d = 0 := by omega
      subst h0; rfl
    · intro k hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
    · intro d _hd
      have h1 : rawWave u 1 (d + 2) = decide ((d + 2) % 2 = 1) := rfl
      have h2 : rawWave u 1 d = decide (d % 2 = 1) := by cases d <;> rfl
      have hMod : (d + 2) % 2 = d % 2 := by omega
      rw [h1, h2, hMod]
  · dsimp only [initPeriodicCols12]
    refine
      { hEven := rfl
        hTree := ValidPTree.node (ValidPTree.leaf (u 1)) (ValidPTree.leaf (!(u 1)))
        hTransLen := rfl
        hTransVal := ?_
        hPerVal := ?_
        hPeriodic := ?_ }
    · intro d hd
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> rfl
    · intro k hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · dsimp [PTree.toList, listGetBool, rawWave, recoverLeftBit]
        cases u 1 <;> rfl
      · dsimp [PTree.toList, listGetBool, rawWave, recoverLeftBit]
        cases u 1 <;> rfl
    · intro d hd
      have h1 := rawWave_col2_step_neg u d
      have h2 := rawWave_col2_step_neg u (d - 1)
      have hIdx1 : (d - 1) + 2 = d + 1 := by omega
      have hIdx2 : (d - 1) + 1 = d := by omega
      rw [hIdx1, hIdx2] at h2
      rw [h1, h2, Bool.not_not]

def stepPeriodicColPair (u : Nat → Bool) (delta2 : Nat)
    (s : Nat × List Bool × PTree × List Bool × PTree) :
    (Nat × List Bool × PTree × List Bool × PTree) :=
  stepPeriodicCol delta2 s.1 (u (delta2 / 2)) s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2

def buildPeriodicColsPair (u : Nat → Bool) : Nat → Nat →
    (Nat × List Bool × PTree × List Bool × PTree) →
    (Nat × List Bool × PTree × List Bool × PTree)
  | 0, _, s => s
  | rem + 1, delta2, s =>
      buildPeriodicColsPair u rem (delta2 + 1) (stepPeriodicColPair u delta2 s)

theorem stepPeriodicColPair_preserves_valid (u : Nat → Bool) (delta : Nat)
    (s : Nat × List Bool × PTree × List Bool × PTree)
    (h : ValidPeriodicPair u delta s) :
    ValidPeriodicPair u (delta + 1) (stepPeriodicColPair u (delta + 2) s) :=
  stepPeriodicCol_preserves_valid u delta s.1 (u ((delta + 2) / 2))
    s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 (fun _ => rfl) h.col0 h.col1

theorem buildPeriodicColsPair_preserves_valid (u : Nat → Bool) :
    ∀ (rem delta : Nat) (s : Nat × List Bool × PTree × List Bool × PTree),
      ValidPeriodicPair u delta s →
      ValidPeriodicPair u (delta + rem) (buildPeriodicColsPair u rem (delta + 2) s)
  | 0, delta, s, h => by
      dsimp only [buildPeriodicColsPair]
      have hEq0 : delta + 0 = delta := by omega
      rw [hEq0]
      exact h
  | rem + 1, delta, s, h => by
      dsimp only [buildPeriodicColsPair]
      have hStep := stepPeriodicColPair_preserves_valid u delta s h
      have ih := buildPeriodicColsPair_preserves_valid u rem (delta + 1) (stepPeriodicColPair u (delta + 2) s) hStep
      have hIdx0 : (delta + 1) + rem = delta + (rem + 1) := by omega
      have hIdx2 : (delta + 1) + 2 = delta + 2 + 1 := by omega
      rw [hIdx0, hIdx2] at ih
      exact ih

def checkPeriodicPairCol1 (delta targetP probeD : Nat) (expected : Bool)
    (s : Nat × List Bool × PTree × List Bool × PTree) : Bool :=
  (s.1 == targetP) && (evalPeriodicCol delta s.1 s.2.2.2.1 s.2.2.2.2 probeD == expected)

/-- General extraction lemma: from `ValidPeriodicPair u delta0 s` and
    `checkPeriodicPairCol1 (delta0 + 1) targetP probeD expected s = true`,
    concludes both the exact `rawWave u (delta0 + 1) probeD` value and the multi-period recurrence. -/
theorem extract_probe_and_period {u : Nat → Bool} {delta0 targetP probeD : Nat} {expected : Bool}
    {s : Nat × List Bool × PTree × List Bool × PTree}
    (hPair : ValidPeriodicPair u delta0 s)
    (hCheck : checkPeriodicPairCol1 (delta0 + 1) targetP probeD expected s = true) :
    rawWave u (delta0 + 1) probeD = expected ∧
    (∀ d, delta0 + 1 ≤ d → ∀ q : Nat, rawWave u (delta0 + 1) (d + q * targetP) = rawWave u (delta0 + 1) d) := by
  have hValid := hPair.col1
  dsimp [checkPeriodicPairCol1] at hCheck
  have hSplit : (s.1 == targetP) = true ∧ (evalPeriodicCol (delta0 + 1) s.1 s.2.2.2.1 s.2.2.2.2 probeD == expected) = true := by
    revert hCheck
    cases (s.1 == targetP) <;> cases (evalPeriodicCol (delta0 + 1) s.1 s.2.2.2.1 s.2.2.2.2 probeD == expected) <;> decide
  have hp : s.1 = targetP := of_decide_eq_true hSplit.1
  have hEval : evalPeriodicCol (delta0 + 1) s.1 s.2.2.2.1 s.2.2.2.2 probeD = expected :=
    of_decide_eq_true hSplit.2
  refine ⟨?_, ?_⟩
  · rw [← evalPeriodicCol_eq_rawWave hValid probeD]
    exact hEval
  · intro d hd q
    rw [← hp]
    exact hValid.periodic_mul d hd q

/-- Exact 15-bit forced prefix along the path to Stage 13 (`r = 1031` and `r = 9223` in `delta5Tree7`). -/
def uTest13 : Nat → Bool
  | 1 => true | 2 => false | 3 => false | 4 => true | 5 => false
  | 6 => false | 7 => true | 8 => false | 9 => false | 10 => false
  | 11 => true | 12 => false | 13 => true | 14 => false | 15 => true
  | _ => false

def runStage13PTree (u : Nat → Bool) : (Nat × List Bool × PTree × List Bool × PTree) :=
  buildPeriodicColsPair u 29 3 (initPeriodicCols12 u)

theorem runStage13PTree_valid (u : Nat → Bool) :
    ValidPeriodicPair u 30 (runStage13PTree u) :=
  buildPeriodicColsPair_preserves_valid u 29 1 (initPeriodicCols12 u) (initPeriodicCols12_valid u)

set_option maxRecDepth 200000
set_option maxHeartbeats 400000

/-- Kernel-checked (`decide`) evaluation of the Stage-13 column `delta = 31` (`5 + 2 * 13`):
    verifies both `p = 16384` and `evalPeriodicCol 31 p t31 p31 2080 = false`. -/
theorem test_stage13_ptree_speed :
    checkPeriodicPairCol1 31 16384 2080 false (runStage13PTree uTest13) = true := by
  decide

/-- Direct corollary on `rawWave uTest13 31`:
    1. `rawWave uTest13 31 2080 = false` (probe value at depth `2080`),
    2. `∀ d ≥ 31, ∀ q : Nat, rawWave uTest13 31 (d + q * 16384) = rawWave uTest13 31 d` (period `16384`). -/
theorem stage13_rawWave_2080_and_periodic :
    rawWave uTest13 31 2080 = false ∧
    (∀ d, 31 ≤ d → ∀ q : Nat, rawWave uTest13 31 (d + q * 16384) = rawWave uTest13 31 d) :=
  extract_probe_and_period (runStage13PTree_valid uTest13) test_stage13_ptree_speed


-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §9. Stage-Step Soundness, Leaf Soundness, and Unconditional `Δ = 5` Exclusion
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

theorem Delta5CandidateSurvivesFor.relCarrier_one {a : Nat → Bool} {n : Nat}
    (hSurv : Delta5CandidateSurvivesFor a n) :
    relCarrier a n 1 = true := by
  exact hSurv.hFirstOne

theorem Delta5CandidateSurvivesFor.relCarrier_two {a : Nat → Bool} {n : Nat}
    (hSurv : Delta5CandidateSurvivesFor a n) :
    relCarrier a n 2 = false :=
  hSurv.hSecondZero

theorem Delta5CandidateSurvivesFor.relCarrier_gm {a : Nat → Bool} {n : Nat}
    (hSurv : Delta5CandidateSurvivesFor a n) (s : Nat) :
    (relCarrier a n (2 + s) && relCarrier a n (3 + s)) = false := by
  have h1 : 2 + s = (s + 1) + 1 := by omega
  have h2 : 3 + s = (s + 2) + 1 := by omega
  rw [h1, h2]
  dsimp [relCarrier]
  have hIdx : n + (s + 2) = (n + (s + 1)) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + (s + 1))

theorem Delta5CandidateSurvivesFor.rawWave_odd_probe {a : Nat → Bool} {n : Nat}
    (hSurv : Delta5CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (5 + 2 * s) (2 * n + 5 + s) = true := by
  have h1 := (hSurv.hBoundary s).1
  unfold subDiag at h1
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (5 + 2 * s) (2 * n + 5 + s) (s + 0) (by omega)] at h1
  exact h1

theorem Delta5CandidateSurvivesFor.rawWave_even_probe {a : Nat → Bool} {n : Nat}
    (hSurv : Delta5CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (6 + 2 * s) (2 * n + 5 + s) = true := by
  have h2 := (hSurv.hBoundary s).2
  unfold subDiag at h2
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (6 + 2 * s) (2 * n + 5 + s) (s + 1) (by omega)] at h2
  exact h2

theorem Delta5CandidateSurvivesFor.even_probe_forces_bit {a : Nat → Bool} {n : Nat}
    (hSurv : Delta5CandidateSurvivesFor a n) (s : Nat) :
    relCarrier a n (3 + s) =
      !(rawWave (zeroTop (relCarrier a n) (3 + s)) (6 + 2 * s) (2 * n + 5 + s)) := by
  have hEven := hSurv.rawWave_even_probe s
  have hCol : 6 + 2 * s = 2 * (3 + s) := by omega
  rw [hCol] at hEven ⊢
  have hXor := rawWave_even_col_top_bit_xor (relCarrier a n) (3 + s) (by omega) (2 * n + 5 + s) (by omega)
  rw [hXor] at hEven
  revert hEven
  cases relCarrier a n (3 + s) <;>
  cases rawWave (zeroTop (relCarrier a n) (3 + s)) (2 * (3 + s)) (2 * n + 5 + s) <;>
  decide

theorem mul_div_exact_of_mod_eq_zero {a b : Nat} (h : a % b = 0) :
    (a / b) * b = a := by
  have h1 := Nat.div_add_mod a b
  have h2 : b * (a / b) = (a / b) * b := Nat.mul_comm _ _
  omega

theorem ValidPeriodicCol.eval_at_progression {v : Nat → Bool} {delta p : Nat}
    {trans : List Bool} {per : PTree}
    (hValid : ValidPeriodicCol v delta p trans per)
    (s r M q : Nat)
    (hBase : delta ≤ 2 * r + 5 + s)
    (hDiv : (2 * M) % p = 0) :
    rawWave v delta (2 * (r + q * M) + 5 + s) = evalPeriodicCol delta p trans per (2 * r + 5 + s) := by
  have hMul : 2 * (r + q * M) = 2 * r + q * (2 * M) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc]
  have hSplit : 2 * (r + q * M) + 5 + s = (2 * r + 5 + s) + (q * ((2 * M) / p)) * p := by
    have hExact : ((2 * M) / p) * p = 2 * M := mul_div_exact_of_mod_eq_zero hDiv
    calc
      2 * (r + q * M) + 5 + s = (2 * r + 5 + s) + q * (2 * M) := by omega
      _ = (2 * r + 5 + s) + q * (((2 * M) / p) * p) := by rw [hExact]
      _ = (2 * r + 5 + s) + (q * ((2 * M) / p)) * p := by rw [Nat.mul_assoc]
  rw [hSplit, hValid.periodic_mul (2 * r + 5 + s) hBase (q * ((2 * M) / p)),
      evalPeriodicCol_eq_rawWave hValid (2 * r + 5 + s)]

abbrev ColPairState := Nat × List Bool × PTree × List Bool × PTree
abbrev StageState := ColPairState × Bool

def stepPair (delta2 : Nat) (topBit : Bool) (s : ColPairState) : ColPairState :=
  stepPeriodicCol delta2 s.1 topBit s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2

def evalPairCol1 (delta1 : Nat) (s : ColPairState) (d : Nat) : Bool :=
  evalPeriodicCol delta1 s.1 s.2.2.2.1 s.2.2.2.2 d

def flipPairCol1 (b : Bool) (s : ColPairState) : ColPairState :=
  let (t1, p1) := flipColFrom1 b s.2.2.2.1 s.2.2.2.2
  (s.1, s.2.1, s.2.2.1, t1, p1)

theorem ValidPeriodicPair.col1_eq {u : Nat → Bool} {delta delta1 : Nat} {s : ColPairState}
    (hValid : ValidPeriodicPair u delta s)
    (hEq : delta + 1 = delta1) :
    ValidPeriodicCol u delta1 s.1 s.2.2.2.1 s.2.2.2.2 := by
  rw [← hEq]
  exact hValid.col1

theorem ValidPeriodicPair.congr_carrier {u v : Nat → Bool} {delta : Nat} {s : ColPairState}
    (hValid : ValidPeriodicPair u delta s)
    (hEq : ∀ k : Nat, 1 ≤ k → 2 * k ≤ delta + 1 → u k = v k) :
    ValidPeriodicPair v delta s :=
  ⟨hValid.col0.congr_carrier (fun k hk1 hk2 => hEq k hk1 (by omega)),
   hValid.col1.congr_carrier hEq⟩

theorem stepPair_preserves_valid (u : Nat → Bool) (delta : Nat) (topBit : Bool) (s : ColPairState)
    (hTop : (delta + 2) % 2 = 0 → topBit = u ((delta + 2) / 2))
    (hValid : ValidPeriodicPair u delta s) :
    ValidPeriodicPair u (delta + 1) (stepPair (delta + 2) topBit s) :=
  stepPeriodicCol_preserves_valid u delta s.1 topBit s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 hTop hValid.col0 hValid.col1

theorem flipPairCol1_valid (u : Nat → Bool) (m : Nat) (hm : 1 ≤ m)
    (b : Bool) (hb : b = u m) (s : ColPairState)
    (hFalse : ValidPeriodicPair (zeroTop u m) (2 * m - 1) s) :
    ValidPeriodicPair u (2 * m - 1) (flipPairCol1 b s) := by
  dsimp only [flipPairCol1]
  have hEq : 2 * m - 1 + 1 = 2 * m := by omega
  have hCol1 : ValidPeriodicCol (zeroTop u m) (2 * m) s.1 s.2.2.2.1 s.2.2.2.2 :=
    hFalse.col1_eq hEq
  have hFlipped : ValidPeriodicCol u (2 * m) s.1 (flipColFrom1 b s.2.2.2.1 s.2.2.2.2).1 (flipColFrom1 b s.2.2.2.1 s.2.2.2.2).2 :=
    flipColFrom1_valid u m s.1 hm b hb s.2.2.2.1 s.2.2.2.2 hCol1
  refine ⟨?_, ?_⟩
  · dsimp only
    apply hFalse.col0.congr_carrier
    intro k _hk1 hk2
    have hNe : k ≠ m := by omega
    simp [zeroTop, hNe]
  · dsimp only
    rw [hEq]
    exact hFlipped

def initPeriodicCols12Fixed : ColPairState :=
  let per12 := PTree.node (PTree.leaf true) (PTree.leaf false)
  (2, [false], per12, [true, false], per12)

theorem initPeriodicCols12Fixed_valid (u : Nat → Bool) (hu1 : u 1 = true) :
    ValidPeriodicPair u 1 initPeriodicCols12Fixed := by
  refine ⟨?_, ?_⟩
  · dsimp only [initPeriodicCols12Fixed]
    refine
      { hEven := rfl
        hTree := ValidPTree.node (ValidPTree.leaf true) (ValidPTree.leaf false)
        hTransLen := rfl
        hTransVal := ?_
        hPerVal := ?_
        hPeriodic := ?_ }
    · intro d hd
      have h0 : d = 0 := by omega
      subst h0; rfl
    · intro k hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
    · intro d _hd
      have h1 : rawWave u 1 (d + 2) = decide ((d + 2) % 2 = 1) := rfl
      have h2 : rawWave u 1 d = decide (d % 2 = 1) := by cases d <;> rfl
      have hMod : (d + 2) % 2 = d % 2 := by omega
      rw [h1, h2, hMod]
  · dsimp only [initPeriodicCols12Fixed]
    refine
      { hEven := rfl
        hTree := ValidPTree.node (ValidPTree.leaf true) (ValidPTree.leaf false)
        hTransLen := rfl
        hTransVal := ?_
        hPerVal := ?_
        hPeriodic := ?_ }
    · intro d hd
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · rfl
      · dsimp [listGetBool, rawWave]
        rw [hu1]; rfl
    · intro k hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · dsimp [PTree.toList, listGetBool, rawWave, recoverLeftBit]
        rw [hu1]; rfl
      · dsimp [PTree.toList, listGetBool, rawWave, recoverLeftBit]
        rw [hu1]; rfl
    · intro d hd
      have h1 := rawWave_col2_step_neg u d
      have h2 := rawWave_col2_step_neg u (d - 1)
      have hIdx1 : (d - 1) + 2 = d + 1 := by omega
      have hIdx2 : (d - 1) + 1 = d := by omega
      rw [hIdx1, hIdx2] at h2
      rw [h1, h2, Bool.not_not]

def initStage0State : ColPairState :=
  let s12 := initPeriodicCols12Fixed
  let s23 := stepPair 3 false s12
  let s34 := stepPair 4 false s23
  stepPair 5 false s34

theorem initStage0State_valid (u : Nat → Bool) (hu1 : u 1 = true) (hu2 : u 2 = false) :
    ValidPeriodicPair u 4 initStage0State := by
  have h12 : ValidPeriodicPair u 1 initPeriodicCols12Fixed := initPeriodicCols12Fixed_valid u hu1
  have h23 : ValidPeriodicPair u 2 (stepPair 3 false initPeriodicCols12Fixed) :=
    stepPair_preserves_valid u 1 false initPeriodicCols12Fixed (by omega) h12
  have h34 : ValidPeriodicPair u 3 (stepPair 4 false (stepPair 3 false initPeriodicCols12Fixed)) :=
    stepPair_preserves_valid u 2 false _ (fun _ => hu2.symm) h23
  exact stepPair_preserves_valid u 3 false _ (by omega) h34

structure ValidStageState (u : Nat → Bool) (s : Nat) (st : StageState) : Prop where
  pair : ValidPeriodicPair u (4 + 2 * s) st.1
  hPrev : st.2 = u (2 + s)

def initStage0FullState : StageState :=
  (initStage0State, false)

theorem initStage0FullState_valid {a : Nat → Bool} {n : Nat}
    (hSurv : Delta5CandidateSurvivesFor a n) :
    ValidStageState (relCarrier a n) 0 initStage0FullState :=
  ⟨initStage0State_valid (relCarrier a n) hSurv.relCarrier_one hSurv.relCarrier_two,
   hSurv.relCarrier_two.symm⟩

def advanceStageStatePair (s M r : Nat) (st : StageState) : Option StageState :=
  let deltaEven := 6 + 2 * s
  let dBase := 2 * r + 5 + s
  let sEvenFalse := stepPair deltaEven false st.1
  if decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) then
    let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
    if !(st.2 && bNext) then
      let sEvenTrue := flipPairCol1 bNext sEvenFalse
      let sNext := stepPair (7 + 2 * s) false sEvenTrue
      some (sNext, bNext)
    else
      none
  else
    none

def checkTerminalStageStatePair (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  match reason with
  | .oddProbe =>
      let deltaOdd := 5 + 2 * s
      let dBase := 2 * r + 5 + s
      decide (deltaOdd ≤ dBase) && ((2 * M) % st.1.1 == 0) &&
      (evalPairCol1 deltaOdd st.1 dBase == false)
  | .gmCollision =>
      let deltaEven := 6 + 2 * s
      let dBase := 2 * r + 5 + s
      let sEvenFalse := stepPair deltaEven false st.1
      let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
      decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) &&
      st.2 && bNext

theorem bool_and2_eq_true {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  revert h
  cases a <;> cases b <;> decide

theorem bool_and3_eq_true {a b c : Bool} (h : (a && b && c) = true) :
    a = true ∧ b = true ∧ c = true := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

theorem sEvenFalse_valid (u : Nat → Bool) (s : Nat) (pair : ColPairState)
    (hPair : ValidPeriodicPair u (4 + 2 * s) pair) :
    ValidPeriodicPair (zeroTop u (3 + s)) (5 + 2 * s) (stepPair (6 + 2 * s) false pair) := by
  have hPair0 : ValidPeriodicPair (zeroTop u (3 + s)) (4 + 2 * s) pair := by
    apply hPair.congr_carrier
    intro k _hk1 hk2
    have hNe : k ≠ 3 + s := by omega
    simp [zeroTop, hNe]
  have hStep := stepPair_preserves_valid (zeroTop u (3 + s)) (4 + 2 * s) false pair
    (fun _ => by
      have hDiv : (4 + 2 * s + 2) / 2 = 3 + s := by omega
      rw [hDiv]
      simp [zeroTop])
    hPair0
  have hEq1 : 4 + 2 * s + 1 = 5 + 2 * s := by omega
  have hEq2 : 4 + 2 * s + 2 = 6 + 2 * s := by omega
  rw [hEq1, hEq2] at hStep
  exact hStep

theorem even_probe_forces_bNext {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta5CandidateSurvivesFor a (r + q * M))
    (pair : ColPairState)
    (hPair : ValidPeriodicPair (relCarrier a (r + q * M)) (4 + 2 * s) pair)
    (hBase : 6 + 2 * s ≤ 2 * r + 5 + s)
    (hDiv : (2 * M) % (stepPair (6 + 2 * s) false pair).1 = 0) :
    (!evalPairCol1 (6 + 2 * s) (stepPair (6 + 2 * s) false pair) (2 * r + 5 + s)) =
      relCarrier a (r + q * M) (3 + s) := by
  have hFalsePair := sEvenFalse_valid (relCarrier a (r + q * M)) s pair hPair
  have hCol1 := hFalsePair.col1_eq (by omega : 5 + 2 * s + 1 = 6 + 2 * s)
  have hEval := hCol1.eval_at_progression s r M q hBase hDiv
  unfold evalPairCol1
  rw [← hEval]
  exact (hSurv.even_probe_forces_bit s).symm

/-- **Stage-Step Soundness (`advanceStageStatePair_sound`)**:
    If candidate `a` survives at `n = r + q * M` and `advanceStageStatePair s M r st = some st'`,
    then survival forces the next relative bit `u (3 + s) = bNext` and preserves `ValidStageState` at `s + 1`. -/
theorem advanceStageStatePair_sound {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta5CandidateSurvivesFor a (r + q * M))
    (st st' : StageState)
    (hValid : ValidStageState (relCarrier a (r + q * M)) s st)
    (hAdv : advanceStageStatePair s M r st = some st') :
    ValidStageState (relCarrier a (r + q * M)) (s + 1) st' := by
  unfold advanceStageStatePair at hAdv
  dsimp only at hAdv
  split at hAdv
  · rename_i hCond1
    split at hAdv
    · injection hAdv with hSt'
      subst hSt'
      have hSplit1 := bool_and2_eq_true hCond1
      have hBase : 6 + 2 * s ≤ 2 * r + 5 + s := of_decide_eq_true hSplit1.1
      have hDiv : (2 * M) % (stepPair (6 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit1.2
      let bNext := !(evalPairCol1 (6 + 2 * s) (stepPair (6 + 2 * s) false st.1) (2 * r + 5 + s))
      have hbNext : bNext = relCarrier a (r + q * M) (3 + s) :=
        even_probe_forces_bNext hSurv st.1 hValid.pair hBase hDiv
      have hFalsePair := sEvenFalse_valid (relCarrier a (r + q * M)) s st.1 hValid.pair
      have hFlip : ValidPeriodicPair (relCarrier a (r + q * M)) (5 + 2 * s)
          (flipPairCol1 bNext (stepPair (6 + 2 * s) false st.1)) := by
        have hEqOdd : 2 * (3 + s) - 1 = 5 + 2 * s := by omega
        rw [← hEqOdd] at hFalsePair ⊢
        exact flipPairCol1_valid (relCarrier a (r + q * M)) (3 + s) (by omega) bNext hbNext
          (stepPair (6 + 2 * s) false st.1) hFalsePair
      have hNextPair := stepPair_preserves_valid (relCarrier a (r + q * M)) (5 + 2 * s) false
        (flipPairCol1 bNext (stepPair (6 + 2 * s) false st.1)) (by omega) hFlip
      have hEq6 : 5 + 2 * s + 1 = 4 + 2 * (s + 1) := by omega
      have hEq7 : 5 + 2 * s + 2 = 7 + 2 * s := by omega
      rw [hEq6, hEq7] at hNextPair
      refine ⟨hNextPair, ?_⟩
      dsimp only
      have hIdx : 2 + (s + 1) = 3 + s := by omega
      rw [hIdx]
      exact hbNext
    · contradiction
  · contradiction

/-- **Terminal Contradiction Soundness (`checkTerminalStageStatePair_sound`)**:
    Whether a leaf terminates by `.oddProbe` or `.gmCollision`, `checkTerminalStageStatePair s M r reason st = true`
    refutes `Delta5CandidateSurvivesFor a (r + q * M)`. -/
theorem checkTerminalStageStatePair_sound {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta5CandidateSurvivesFor a (r + q * M))
    (reason : TerminalReason) (st : StageState)
    (hValid : ValidStageState (relCarrier a (r + q * M)) s st)
    (hTerm : checkTerminalStageStatePair s M r reason st = true) :
    False := by
  cases reason with
  | oddProbe =>
      unfold checkTerminalStageStatePair at hTerm
      dsimp only at hTerm
      have hSplit := bool_and3_eq_true hTerm
      have hBase : 5 + 2 * s ≤ 2 * r + 5 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % st.1.1 = 0 := of_decide_eq_true hSplit.2.1
      have hEvalFalse : evalPairCol1 (5 + 2 * s) st.1 (2 * r + 5 + s) = false :=
        bool_eq_false_of_beq _ hSplit.2.2
      have hCol1 := hValid.pair.col1_eq (by omega : 4 + 2 * s + 1 = 5 + 2 * s)
      have hEval := hCol1.eval_at_progression s r M q hBase hDiv
      have hTrue := hSurv.rawWave_odd_probe s
      unfold evalPairCol1 at hEvalFalse
      rw [hEval, hEvalFalse] at hTrue
      contradiction
  | gmCollision =>
      unfold checkTerminalStageStatePair at hTerm
      dsimp only at hTerm
      have hSplit := bool_and4_eq_true _ _ _ _ hTerm
      have hBase : 6 + 2 * s ≤ 2 * r + 5 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % (stepPair (6 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit.2.1
      have hbNext : (!evalPairCol1 (6 + 2 * s) (stepPair (6 + 2 * s) false st.1) (2 * r + 5 + s)) =
          relCarrier a (r + q * M) (3 + s) :=
        even_probe_forces_bNext hSurv st.1 hValid.pair hBase hDiv
      have hGM := hSurv.relCarrier_gm s
      rw [← hValid.hPrev, ← hbNext, hSplit.2.2.1, hSplit.2.2.2] at hGM
      contradiction

def runStagesToLeaf (M r : Nat) : Nat → Nat → StageState → Option StageState
  | 0, _, st => some st
  | rem + 1, k, st =>
      match advanceStageStatePair k M r st with
      | some st' => runStagesToLeaf M r rem (k + 1) st'
      | none => none

def checkLeafSem (s M r : Nat) (reason : TerminalReason) : Bool :=
  match runStagesToLeaf M r s 0 initStage0FullState with
  | some st => checkTerminalStageStatePair s M r reason st
  | none => false

theorem runStagesToLeaf_sound {a : Nat → Bool} {M r q : Nat}
    (hSurv : Delta5CandidateSurvivesFor a (r + q * M)) :
    ∀ (rem k : Nat) (st stFinal : StageState),
      ValidStageState (relCarrier a (r + q * M)) k st →
      runStagesToLeaf M r rem k st = some stFinal →
      ValidStageState (relCarrier a (r + q * M)) (k + rem) stFinal
  | 0, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf] at hRun
      injection hRun with hEq
      subst hEq
      have hAdd : k + 0 = k := by omega
      rw [hAdd]
      exact hValid
  | rem + 1, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf] at hRun
      cases hAdv : advanceStageStatePair k M r st with
      | none =>
          rw [hAdv] at hRun
          contradiction
      | some st' =>
          rw [hAdv] at hRun
          have hValid' := advanceStageStatePair_sound hSurv st st' hValid hAdv
          have ih := runStagesToLeaf_sound hSurv rem (k + 1) st' stFinal hValid' hRun
          have hAdd : (k + 1) + rem = k + (rem + 1) := by omega
          rw [hAdd] at ih
          exact ih

/-- **Concrete Leaf Soundness (`checkLeafSem_sound`)**:
    Every leaf `(s, M, r, reason)` accepted by `checkLeafSem` unconditionally excludes
    `Delta5SliceSurvives (r + q * M)` for all `q : Nat`. -/
theorem checkLeafSem_sound :
    ∀ (s M r : Nat) (reason : TerminalReason),
      checkLeafSem s M r reason = true →
      ∀ q : Nat, ¬ Delta5SliceSurvives (r + q * M) := by
  intro s M r reason hLeaf q ⟨a, hSurv⟩
  unfold checkLeafSem at hLeaf
  cases hRun : runStagesToLeaf M r s 0 initStage0FullState with
  | none =>
      rw [hRun] at hLeaf
      contradiction
  | some stFinal =>
      rw [hRun] at hLeaf
      have hInit : ValidStageState (relCarrier a (r + q * M)) 0 initStage0FullState :=
        initStage0FullState_valid hSurv
      have hFinal0 := runStagesToLeaf_sound hSurv s 0 initStage0FullState stFinal hInit hRun
      have hZeroAdd : 0 + s = s := by omega
      rw [hZeroAdd] at hFinal0
      exact checkTerminalStageStatePair_sound hSurv reason stFinal hFinal0 hLeaf

set_option maxHeartbeats 1600000

/-- Kernel-checked (`decide`) verification that all 59 terminal leaves across the 8 trees
    (`delta5Tree0 .. delta5Tree7`) pass the semantic leaf checker `checkLeafSem`. -/
theorem delta5_forest_sem_valid :
    checkMod8Forest checkLeafSem
      delta5Tree0 delta5Tree1 delta5Tree2 delta5Tree3
      delta5Tree4 delta5Tree5 delta5Tree6 delta5Tree7 = true := by
  decide

/-- **Unconditional `Δ = 5` Slice Exclusion (`delta5_slice_complete_exclusion`)**:
    Instantiating `reusable_slice_certificate_sound` with `delta5_forest_sem_valid` and
    `checkLeafSem_sound` proves that **no `n : Nat` satisfies `Delta5SliceSurvives n`**,
    with zero leaf-soundness hypotheses. -/
theorem delta5_slice_complete_exclusion :
    ∀ n : Nat, ¬ Delta5SliceSurvives n :=
  reusable_slice_certificate_sound Delta5SliceSurvives checkLeafSem
    delta5Tree0 delta5Tree1 delta5Tree2 delta5Tree3
    delta5Tree4 delta5Tree5 delta5Tree6 delta5Tree7
    delta5_forest_sem_valid checkLeafSem_sound

/-- **Unconditional `Δ = 5` Branch-A Exclusion (`delta5_branch_a_complete_exclusion`)**:
    For every carrier `a : Nat → Bool` and every leading-one index `n : Nat`,
    `¬ Delta5CandidateSurvivesFor a n`. -/
theorem delta5_branch_a_complete_exclusion (a : Nat → Bool) (n : Nat) :
    ¬ Delta5CandidateSurvivesFor a n :=
  fun hSurv => delta5_slice_complete_exclusion n ⟨a, hSurv⟩

#print axioms reconLeft_eq_rawWave
#print axioms rawWave_prefix_locality
#print axioms rawWave_even_col_top_bit_xor
#print axioms test_diff_prefix10_depth2
#print axioms test_diff_prefix10_full_grid
#print axioms evalPeriodicCol_eq_rawWave
#print axioms test_stage13_ptree_speed
#print axioms stage13_rawWave_2080_and_periodic
#print axioms checkLeafSem_sound
#print axioms delta5_forest_sem_valid
#print axioms delta5_slice_complete_exclusion
#print axioms delta5_branch_a_complete_exclusion

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §10. `Δ = 7` Port (scratch): Two-Branch Initialization, Stage Machine, Mod-16 Forest
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- Port of the Δ=5 machinery to Δ=7 following HANDOFF_PACKET.md (2026-10-28 v1).
-- Differences from Δ=5: boundary `M = 2*n + 7`; stage-0 pair is columns 6,7 and
-- depends on the free bit `u 3`, so there are TWO initial branches (`u 3 = false`
-- and `u 3 = true`), branch-specific leaf checkers/forests, and a mod-16 forest.
-- Claim boundary: this section, if it compiles, is a standalone-framework
-- exclusion in the `reconLeft`/`rawWave` framework only. It does NOT prove the
-- official kit `cell`/`Problem1` bridge.

/-- **Concrete `Δ = 7` Candidate-Survival Predicate (`Delta7CandidateSurvivesFor a n`)**:
    Same shape as `Delta5CandidateSurvivesFor` with boundary `M = 2 * n + 7`. -/
structure Delta7CandidateSurvivesFor (a : Nat → Bool) (n : Nat) : Prop where
  hBranchA : 2 ≤ n
  hLeadZero : ∀ i < n, a i = false
  hFirstOne : a n = true
  hSecondZero : a (n + 1) = false
  hGoldenMean : ∀ i : Nat, (a i && a (i + 1)) = false
  hBoundary : ∀ s : Nat,
    subDiag a (2 * n + 7) 0 s = true ∧
    subDiag a (2 * n + 7) 1 s = true

/-- Existential `Δ = 7` slice-survival predicate. -/
def Delta7SliceSurvives (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta7CandidateSurvivesFor a n

/-- `Δ = 7` slice-survival restricted to one initial branch `u 3 = b`. -/
def Delta7SliceSurvivesBranch (b : Bool) (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta7CandidateSurvivesFor a n ∧ relCarrier a n 3 = b

theorem Delta7CandidateSurvivesFor.relCarrier_one {a : Nat → Bool} {n : Nat}
    (hSurv : Delta7CandidateSurvivesFor a n) :
    relCarrier a n 1 = true :=
  hSurv.hFirstOne

theorem Delta7CandidateSurvivesFor.relCarrier_two {a : Nat → Bool} {n : Nat}
    (hSurv : Delta7CandidateSurvivesFor a n) :
    relCarrier a n 2 = false :=
  hSurv.hSecondZero

/-- Golden-Mean at the stage boundary for Δ=7: bits `3+s` and `4+s` are never both true. -/
theorem Delta7CandidateSurvivesFor.relCarrier_gm7 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta7CandidateSurvivesFor a n) (s : Nat) :
    (relCarrier a n (3 + s) && relCarrier a n (4 + s)) = false := by
  have h1 : 3 + s = (s + 2) + 1 := by omega
  have h2 : 4 + s = (s + 3) + 1 := by omega
  rw [h1, h2]
  dsimp [relCarrier]
  have hIdx : n + (s + 3) = (n + (s + 2)) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + (s + 2))

theorem Delta7CandidateSurvivesFor.rawWave_odd_probe7 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta7CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (7 + 2 * s) (2 * n + 7 + s) = true := by
  have h1 := (hSurv.hBoundary s).1
  unfold subDiag at h1
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (7 + 2 * s) (2 * n + 7 + s) (s + 0) (by omega)] at h1
  exact h1

theorem Delta7CandidateSurvivesFor.rawWave_even_probe7 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta7CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (8 + 2 * s) (2 * n + 7 + s) = true := by
  have h2 := (hSurv.hBoundary s).2
  unfold subDiag at h2
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (8 + 2 * s) (2 * n + 7 + s) (s + 1) (by omega)] at h2
  exact h2

theorem Delta7CandidateSurvivesFor.even_probe_forces_bit7 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta7CandidateSurvivesFor a n) (s : Nat) :
    relCarrier a n (4 + s) =
      !(rawWave (zeroTop (relCarrier a n) (4 + s)) (8 + 2 * s) (2 * n + 7 + s)) := by
  have hEven := hSurv.rawWave_even_probe7 s
  have hCol : 8 + 2 * s = 2 * (4 + s) := by omega
  rw [hCol] at hEven ⊢
  have hXor := rawWave_even_col_top_bit_xor (relCarrier a n) (4 + s) (by omega) (2 * n + 7 + s) (by omega)
  rw [hXor] at hEven
  revert hEven
  cases relCarrier a n (4 + s) <;>
  cases rawWave (zeroTop (relCarrier a n) (4 + s)) (2 * (4 + s)) (2 * n + 7 + s) <;>
  decide

/-- `ValidPeriodicCol.eval_at_progression` generalized from `+5` to `+7`
    (same proof; only the base-depth/progression offset changes). -/
theorem ValidPeriodicCol.eval_at_progression7 {v : Nat → Bool} {delta p : Nat}
    {trans : List Bool} {per : PTree}
    (hValid : ValidPeriodicCol v delta p trans per)
    (s r M q : Nat)
    (hBase : delta ≤ 2 * r + 7 + s)
    (hDiv : (2 * M) % p = 0) :
    rawWave v delta (2 * (r + q * M) + 7 + s) = evalPeriodicCol delta p trans per (2 * r + 7 + s) := by
  have hMul : 2 * (r + q * M) = 2 * r + q * (2 * M) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc]
  have hSplit : 2 * (r + q * M) + 7 + s = (2 * r + 7 + s) + (q * ((2 * M) / p)) * p := by
    have hExact : ((2 * M) / p) * p = 2 * M := mul_div_exact_of_mod_eq_zero hDiv
    calc
      2 * (r + q * M) + 7 + s = (2 * r + 7 + s) + q * (2 * M) := by omega
      _ = (2 * r + 7 + s) + q * (((2 * M) / p) * p) := by rw [hExact]
      _ = (2 * r + 7 + s) + (q * ((2 * M) / p)) * p := by rw [Nat.mul_assoc]
  rw [hSplit, hValid.periodic_mul (2 * r + 7 + s) hBase (q * ((2 * M) / p)),
      evalPeriodicCol_eq_rawWave hValid (2 * r + 7 + s)]

/-- Executable validator for a complete initial mod-16 certificate forest. -/
def checkMod16Forest (leafOk : Nat → Nat → Nat → TerminalReason → Bool)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : CertTree) : Bool :=
  checkCertTree leafOk t0 16 0 &&
  checkCertTree leafOk t1 16 1 &&
  checkCertTree leafOk t2 16 2 &&
  checkCertTree leafOk t3 16 3 &&
  checkCertTree leafOk t4 16 4 &&
  checkCertTree leafOk t5 16 5 &&
  checkCertTree leafOk t6 16 6 &&
  checkCertTree leafOk t7 16 7 &&
  checkCertTree leafOk t8 16 8 &&
  checkCertTree leafOk t9 16 9 &&
  checkCertTree leafOk t10 16 10 &&
  checkCertTree leafOk t11 16 11 &&
  checkCertTree leafOk t12 16 12 &&
  checkCertTree leafOk t13 16 13 &&
  checkCertTree leafOk t14 16 14 &&
  checkCertTree leafOk t15 16 15

/-- **Mod-16 Reusable Slice Certificate-Checking Theorem**:
    The mod-8 `reusable_slice_certificate_sound` generalized to 16 roots. -/
theorem reusable_slice_certificate_sound_mod16 (Survives : Nat → Prop)
    (leafOk : Nat → Nat → Nat → TerminalReason → Bool)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : CertTree)
    (hForest : checkMod16Forest leafOk t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 = true)
    (hLeafSound : ∀ s M r reason,
      leafOk s M r reason = true → ∀ q : Nat, ¬ Survives (r + q * M)) :
    ∀ n : Nat, ¬ Survives n := by
  unfold checkMod16Forest at hForest
  have hSplit :
      checkCertTree leafOk t0 16 0 = true ∧
      checkCertTree leafOk t1 16 1 = true ∧
      checkCertTree leafOk t2 16 2 = true ∧
      checkCertTree leafOk t3 16 3 = true ∧
      checkCertTree leafOk t4 16 4 = true ∧
      checkCertTree leafOk t5 16 5 = true ∧
      checkCertTree leafOk t6 16 6 = true ∧
      checkCertTree leafOk t7 16 7 = true ∧
      checkCertTree leafOk t8 16 8 = true ∧
      checkCertTree leafOk t9 16 9 = true ∧
      checkCertTree leafOk t10 16 10 = true ∧
      checkCertTree leafOk t11 16 11 = true ∧
      checkCertTree leafOk t12 16 12 = true ∧
      checkCertTree leafOk t13 16 13 = true ∧
      checkCertTree leafOk t14 16 14 = true ∧
      checkCertTree leafOk t15 16 15 = true := by
    have p15 := bool_and2_eq_true hForest
    have p14 := bool_and2_eq_true p15.1
    have p13 := bool_and2_eq_true p14.1
    have p12 := bool_and2_eq_true p13.1
    have p11 := bool_and2_eq_true p12.1
    have p10 := bool_and2_eq_true p11.1
    have p9 := bool_and2_eq_true p10.1
    have p8 := bool_and2_eq_true p9.1
    have p7 := bool_and2_eq_true p8.1
    have p6 := bool_and2_eq_true p7.1
    have p5 := bool_and2_eq_true p6.1
    have p4 := bool_and2_eq_true p5.1
    have p3 := bool_and2_eq_true p4.1
    have p2 := bool_and2_eq_true p3.1
    have p1 := bool_and2_eq_true p2.1
    exact ⟨p1.1, p1.2, p2.2, p3.2, p4.2, p5.2, p6.2, p7.2, p8.2, p9.2,
           p10.2, p11.2, p12.2, p13.2, p14.2, p15.2⟩
  have c0 := checkCertTree_sound Survives leafOk hLeafSound t0 16 0 hSplit.1
  have c1 := checkCertTree_sound Survives leafOk hLeafSound t1 16 1 hSplit.2.1
  have c2 := checkCertTree_sound Survives leafOk hLeafSound t2 16 2 hSplit.2.2.1
  have c3 := checkCertTree_sound Survives leafOk hLeafSound t3 16 3 hSplit.2.2.2.1
  have c4 := checkCertTree_sound Survives leafOk hLeafSound t4 16 4 hSplit.2.2.2.2.1
  have c5 := checkCertTree_sound Survives leafOk hLeafSound t5 16 5 hSplit.2.2.2.2.2.1
  have c6 := checkCertTree_sound Survives leafOk hLeafSound t6 16 6 hSplit.2.2.2.2.2.2.1
  have c7 := checkCertTree_sound Survives leafOk hLeafSound t7 16 7 hSplit.2.2.2.2.2.2.2.1
  have c8 := checkCertTree_sound Survives leafOk hLeafSound t8 16 8 hSplit.2.2.2.2.2.2.2.2.1
  have c9 := checkCertTree_sound Survives leafOk hLeafSound t9 16 9 hSplit.2.2.2.2.2.2.2.2.2.1
  have c10 := checkCertTree_sound Survives leafOk hLeafSound t10 16 10 hSplit.2.2.2.2.2.2.2.2.2.2.1
  have c11 := checkCertTree_sound Survives leafOk hLeafSound t11 16 11 hSplit.2.2.2.2.2.2.2.2.2.2.2.1
  have c12 := checkCertTree_sound Survives leafOk hLeafSound t12 16 12 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c13 := checkCertTree_sound Survives leafOk hLeafSound t13 16 13 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c14 := checkCertTree_sound Survives leafOk hLeafSound t14 16 14 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c15 := checkCertTree_sound Survives leafOk hLeafSound t15 16 15 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro n
  rcases (by omega : n % 16 = 0 ∨ n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 3 ∨
                     n % 16 = 4 ∨ n % 16 = 5 ∨ n % 16 = 6 ∨ n % 16 = 7 ∨
                     n % 16 = 8 ∨ n % 16 = 9 ∨ n % 16 = 10 ∨ n % 16 = 11 ∨
                     n % 16 = 12 ∨ n % 16 = 13 ∨ n % 16 = 14 ∨ n % 16 = 15) with
    r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  · have hEq : n = 0 + (n / 16) * 16 := by omega
    rw [hEq]; exact c0 (n / 16)
  · have hEq : n = 1 + (n / 16) * 16 := by omega
    rw [hEq]; exact c1 (n / 16)
  · have hEq : n = 2 + (n / 16) * 16 := by omega
    rw [hEq]; exact c2 (n / 16)
  · have hEq : n = 3 + (n / 16) * 16 := by omega
    rw [hEq]; exact c3 (n / 16)
  · have hEq : n = 4 + (n / 16) * 16 := by omega
    rw [hEq]; exact c4 (n / 16)
  · have hEq : n = 5 + (n / 16) * 16 := by omega
    rw [hEq]; exact c5 (n / 16)
  · have hEq : n = 6 + (n / 16) * 16 := by omega
    rw [hEq]; exact c6 (n / 16)
  · have hEq : n = 7 + (n / 16) * 16 := by omega
    rw [hEq]; exact c7 (n / 16)
  · have hEq : n = 8 + (n / 16) * 16 := by omega
    rw [hEq]; exact c8 (n / 16)
  · have hEq : n = 9 + (n / 16) * 16 := by omega
    rw [hEq]; exact c9 (n / 16)
  · have hEq : n = 10 + (n / 16) * 16 := by omega
    rw [hEq]; exact c10 (n / 16)
  · have hEq : n = 11 + (n / 16) * 16 := by omega
    rw [hEq]; exact c11 (n / 16)
  · have hEq : n = 12 + (n / 16) * 16 := by omega
    rw [hEq]; exact c12 (n / 16)
  · have hEq : n = 13 + (n / 16) * 16 := by omega
    rw [hEq]; exact c13 (n / 16)
  · have hEq : n = 14 + (n / 16) * 16 := by omega
    rw [hEq]; exact c14 (n / 16)
  · have hEq : n = 15 + (n / 16) * 16 := by omega
    rw [hEq]; exact c15 (n / 16)

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §10.1. Two-branch Δ=7 initialization / coverage
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Δ=7 stage state: pair of columns `6+2s, 7+2s` plus previous bit `u (3+s)`. -/
structure ValidStageState7 (u : Nat → Bool) (s : Nat) (st : StageState) : Prop where
  pair : ValidPeriodicPair u (6 + 2 * s) st.1
  hPrev : st.2 = u (3 + s)

/-- Explicit Δ=7 stage-0 column pair. The free bit `b = u 3` enters exactly at
    the `stepPair 6 b` step (even column 6, top bit `u 3`); the other even step
    uses the fixed `u 2 = false`. Proposed in HANDOFF_PACKET.md. -/
def initD7Pair (b : Bool) : ColPairState :=
  stepPair 7 false (stepPair 6 b
    (stepPair 5 false (stepPair 4 false
      (stepPair 3 false initPeriodicCols12Fixed))))

def initD7Full (b : Bool) : StageState :=
  (initD7Pair b, b)

theorem initD7Pair_valid (u : Nat → Bool) (hu1 : u 1 = true) (hu2 : u 2 = false)
    (b : Bool) (hb : b = u 3) :
    ValidPeriodicPair u 6 (initD7Pair b) := by
  have h12 : ValidPeriodicPair u 1 initPeriodicCols12Fixed :=
    initPeriodicCols12Fixed_valid u hu1
  have h23 : ValidPeriodicPair u 2 (stepPair 3 false initPeriodicCols12Fixed) :=
    stepPair_preserves_valid u 1 false initPeriodicCols12Fixed (by omega) h12
  have h34 : ValidPeriodicPair u 3 (stepPair 4 false (stepPair 3 false initPeriodicCols12Fixed)) :=
    stepPair_preserves_valid u 2 false _ (fun _ => hu2.symm) h23
  have h45 : ValidPeriodicPair u 4 (stepPair 5 false (stepPair 4 false (stepPair 3 false initPeriodicCols12Fixed))) :=
    stepPair_preserves_valid u 3 false _ (by omega) h34
  have h56 : ValidPeriodicPair u 5 (stepPair 6 b (stepPair 5 false (stepPair 4 false (stepPair 3 false initPeriodicCols12Fixed)))) :=
    stepPair_preserves_valid u 4 b _ (fun _ => hb) h45
  have h67 : ValidPeriodicPair u 6 (stepPair 7 false (stepPair 6 b (stepPair 5 false (stepPair 4 false (stepPair 3 false initPeriodicCols12Fixed))))) :=
    stepPair_preserves_valid u 5 false _ (by omega) h56
  exact h67

/-- Stage-0 validity + branch coverage for Δ=7: for every candidate, its own
    branch bit `b = relCarrier a n 3` gives a valid initial stage state.
    Case-splitting on `b = false/true` in the forest theorems below therefore
    covers both admissible `u3` values; no branch is missing. -/
theorem initD7Full_valid {a : Nat → Bool} {n : Nat}
    (hSurv : Delta7CandidateSurvivesFor a n) :
    ValidStageState7 (relCarrier a n) 0 (initD7Full (relCarrier a n 3)) :=
  ⟨initD7Pair_valid (relCarrier a n) hSurv.relCarrier_one hSurv.relCarrier_two
      (relCarrier a n 3) rfl,
   rfl⟩

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §10.2. Δ=7 stage-step / terminal soundness (Δ=5 proofs with +7 indexing)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

def advanceStageStatePair7 (s M r : Nat) (st : StageState) : Option StageState :=
  let deltaEven := 8 + 2 * s
  let dBase := 2 * r + 7 + s
  let sEvenFalse := stepPair deltaEven false st.1
  if decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) then
    let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
    if !(st.2 && bNext) then
      let sEvenTrue := flipPairCol1 bNext sEvenFalse
      let sNext := stepPair (9 + 2 * s) false sEvenTrue
      some (sNext, bNext)
    else
      none
  else
    none

def checkTerminalStageStatePair7 (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  match reason with
  | .oddProbe =>
      let deltaOdd := 7 + 2 * s
      let dBase := 2 * r + 7 + s
      decide (deltaOdd ≤ dBase) && ((2 * M) % st.1.1 == 0) &&
      (evalPairCol1 deltaOdd st.1 dBase == false)
  | .gmCollision =>
      let deltaEven := 8 + 2 * s
      let dBase := 2 * r + 7 + s
      let sEvenFalse := stepPair deltaEven false st.1
      let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
      decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) &&
      st.2 && bNext

theorem sEvenFalse_valid7 (u : Nat → Bool) (s : Nat) (pair : ColPairState)
    (hPair : ValidPeriodicPair u (6 + 2 * s) pair) :
    ValidPeriodicPair (zeroTop u (4 + s)) (7 + 2 * s) (stepPair (8 + 2 * s) false pair) := by
  have hPair0 : ValidPeriodicPair (zeroTop u (4 + s)) (6 + 2 * s) pair := by
    apply hPair.congr_carrier
    intro k _hk1 hk2
    have hNe : k ≠ 4 + s := by omega
    simp [zeroTop, hNe]
  have hStep := stepPair_preserves_valid (zeroTop u (4 + s)) (6 + 2 * s) false pair
    (fun _ => by
      have hDiv : (6 + 2 * s + 2) / 2 = 4 + s := by omega
      rw [hDiv]
      simp [zeroTop])
    hPair0
  have hEq1 : 6 + 2 * s + 1 = 7 + 2 * s := by omega
  have hEq2 : 6 + 2 * s + 2 = 8 + 2 * s := by omega
  rw [hEq1, hEq2] at hStep
  exact hStep

theorem even_probe_forces_bNext7 {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta7CandidateSurvivesFor a (r + q * M))
    (pair : ColPairState)
    (hPair : ValidPeriodicPair (relCarrier a (r + q * M)) (6 + 2 * s) pair)
    (hBase : 8 + 2 * s ≤ 2 * r + 7 + s)
    (hDiv : (2 * M) % (stepPair (8 + 2 * s) false pair).1 = 0) :
    (!evalPairCol1 (8 + 2 * s) (stepPair (8 + 2 * s) false pair) (2 * r + 7 + s)) =
      relCarrier a (r + q * M) (4 + s) := by
  have hFalsePair := sEvenFalse_valid7 (relCarrier a (r + q * M)) s pair hPair
  have hCol1 := hFalsePair.col1_eq (by omega : 7 + 2 * s + 1 = 8 + 2 * s)
  have hEval := hCol1.eval_at_progression7 s r M q hBase hDiv
  unfold evalPairCol1
  rw [← hEval]
  exact (hSurv.even_probe_forces_bit7 s).symm

theorem advanceStageStatePair7_sound {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta7CandidateSurvivesFor a (r + q * M))
    (st st' : StageState)
    (hValid : ValidStageState7 (relCarrier a (r + q * M)) s st)
    (hAdv : advanceStageStatePair7 s M r st = some st') :
    ValidStageState7 (relCarrier a (r + q * M)) (s + 1) st' := by
  unfold advanceStageStatePair7 at hAdv
  dsimp only at hAdv
  split at hAdv
  · rename_i hCond1
    split at hAdv
    · injection hAdv with hSt'
      subst hSt'
      have hSplit1 := bool_and2_eq_true hCond1
      have hBase : 8 + 2 * s ≤ 2 * r + 7 + s := of_decide_eq_true hSplit1.1
      have hDiv : (2 * M) % (stepPair (8 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit1.2
      let bNext := !(evalPairCol1 (8 + 2 * s) (stepPair (8 + 2 * s) false st.1) (2 * r + 7 + s))
      have hbNext : bNext = relCarrier a (r + q * M) (4 + s) :=
        even_probe_forces_bNext7 hSurv st.1 hValid.pair hBase hDiv
      have hFalsePair := sEvenFalse_valid7 (relCarrier a (r + q * M)) s st.1 hValid.pair
      have hFlip : ValidPeriodicPair (relCarrier a (r + q * M)) (7 + 2 * s)
          (flipPairCol1 bNext (stepPair (8 + 2 * s) false st.1)) := by
        have hEqOdd : 2 * (4 + s) - 1 = 7 + 2 * s := by omega
        rw [← hEqOdd] at hFalsePair ⊢
        exact flipPairCol1_valid (relCarrier a (r + q * M)) (4 + s) (by omega) bNext hbNext
          (stepPair (8 + 2 * s) false st.1) hFalsePair
      have hNextPair := stepPair_preserves_valid (relCarrier a (r + q * M)) (7 + 2 * s) false
        (flipPairCol1 bNext (stepPair (8 + 2 * s) false st.1)) (by omega) hFlip
      have hEq6 : 7 + 2 * s + 1 = 6 + 2 * (s + 1) := by omega
      have hEq7 : 7 + 2 * s + 2 = 9 + 2 * s := by omega
      rw [hEq6, hEq7] at hNextPair
      refine ⟨hNextPair, ?_⟩
      dsimp only
      have hIdx : 3 + (s + 1) = 4 + s := by omega
      rw [hIdx]
      exact hbNext
    · contradiction
  · contradiction

theorem checkTerminalStageStatePair7_sound {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta7CandidateSurvivesFor a (r + q * M))
    (reason : TerminalReason) (st : StageState)
    (hValid : ValidStageState7 (relCarrier a (r + q * M)) s st)
    (hTerm : checkTerminalStageStatePair7 s M r reason st = true) :
    False := by
  cases reason with
  | oddProbe =>
      unfold checkTerminalStageStatePair7 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and3_eq_true hTerm
      have hBase : 7 + 2 * s ≤ 2 * r + 7 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % st.1.1 = 0 := of_decide_eq_true hSplit.2.1
      have hEvalFalse : evalPairCol1 (7 + 2 * s) st.1 (2 * r + 7 + s) = false :=
        bool_eq_false_of_beq _ hSplit.2.2
      have hCol1 := hValid.pair.col1_eq (by omega : 6 + 2 * s + 1 = 7 + 2 * s)
      have hEval := hCol1.eval_at_progression7 s r M q hBase hDiv
      have hTrue := hSurv.rawWave_odd_probe7 s
      unfold evalPairCol1 at hEvalFalse
      rw [hEval, hEvalFalse] at hTrue
      contradiction
  | gmCollision =>
      unfold checkTerminalStageStatePair7 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and4_eq_true _ _ _ _ hTerm
      have hBase : 8 + 2 * s ≤ 2 * r + 7 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % (stepPair (8 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit.2.1
      have hbNext : (!evalPairCol1 (8 + 2 * s) (stepPair (8 + 2 * s) false st.1) (2 * r + 7 + s)) =
          relCarrier a (r + q * M) (4 + s) :=
        even_probe_forces_bNext7 hSurv st.1 hValid.pair hBase hDiv
      have hGM := hSurv.relCarrier_gm7 s
      rw [← hValid.hPrev, ← hbNext, hSplit.2.2.1, hSplit.2.2.2] at hGM
      contradiction

def runStagesToLeaf7 (M r : Nat) : Nat → Nat → StageState → Option StageState
  | 0, _, st => some st
  | rem + 1, k, st =>
      match advanceStageStatePair7 k M r st with
      | some st' => runStagesToLeaf7 M r rem (k + 1) st'
      | none => none

/-- Branch-specific Δ=7 semantic leaf checker: stages are run from
    `initD7Full b`, so the `u3 = false` and `u3 = true` forests never share
    a leaf checker and cross-branch duplicate leaf keys are never merged. -/
def checkLeafSemD7 (b : Bool) (s M r : Nat) (reason : TerminalReason) : Bool :=
  match runStagesToLeaf7 M r s 0 (initD7Full b) with
  | some st => checkTerminalStageStatePair7 s M r reason st
  | none => false

theorem runStagesToLeaf7_sound {a : Nat → Bool} {M r q : Nat}
    (hSurv : Delta7CandidateSurvivesFor a (r + q * M)) :
    ∀ (rem k : Nat) (st stFinal : StageState),
      ValidStageState7 (relCarrier a (r + q * M)) k st →
      runStagesToLeaf7 M r rem k st = some stFinal →
      ValidStageState7 (relCarrier a (r + q * M)) (k + rem) stFinal
  | 0, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf7] at hRun
      injection hRun with hEq
      subst hEq
      have hAdd : k + 0 = k := by omega
      rw [hAdd]
      exact hValid
  | rem + 1, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf7] at hRun
      cases hAdv : advanceStageStatePair7 k M r st with
      | none =>
          rw [hAdv] at hRun
          contradiction
      | some st' =>
          rw [hAdv] at hRun
          have hValid' := advanceStageStatePair7_sound hSurv st st' hValid hAdv
          have ih := runStagesToLeaf7_sound hSurv rem (k + 1) st' stFinal hValid' hRun
          have hAdd : (k + 1) + rem = k + (rem + 1) := by omega
          rw [hAdd] at ih
          exact ih

/-- **Branch Leaf Soundness (`checkLeafSemD7`)**:
    A leaf accepted by the branch-`b` checker refutes every Δ=7 candidate in
    its progression whose initial branch bit `u 3` equals `b`. -/
theorem checkLeafSemD7_sound :
    ∀ (b : Bool) (s M r : Nat) (reason : TerminalReason),
      checkLeafSemD7 b s M r reason = true →
      ∀ q : Nat, ¬ Delta7SliceSurvivesBranch b (r + q * M) := by
  intro b s M r reason hLeaf q ⟨a, hSurv, hb⟩
  unfold checkLeafSemD7 at hLeaf
  cases hRun : runStagesToLeaf7 M r s 0 (initD7Full b) with
  | none =>
      rw [hRun] at hLeaf
      contradiction
  | some stFinal =>
      rw [hRun] at hLeaf
      have hInit : ValidStageState7 (relCarrier a (r + q * M)) 0 (initD7Full b) := by
        rw [← hb]
        exact initD7Full_valid hSurv
      have hFinal0 := runStagesToLeaf7_sound hSurv s 0 (initD7Full b) stFinal hInit hRun
      have hZeroAdd : 0 + s = s := by omega
      rw [hZeroAdd] at hFinal0
      exact checkTerminalStageStatePair7_sound hSurv reason stFinal hFinal0 hLeaf

/-- **Lifted branch leaf checker (`checkLeafSemD7Lift`)**:
    For `r = 0` progressions the probe depth `2*r + 7 + s` is one step too
    shallow for the even column `8 + 2*s`, so the plain checker conservatively
    rejects two genuine Wolfram leaves (F: stage 1, M 32, r 0, oddProbe;
    T: stage 0, M 16, r 0, gmCollision). Wolfram's BFS handled this with its
    `nEval` lift. Here, only when `r = 0`, we also accept the plain checker
    evaluated at the lifted representative `r + M`. Acceptance conditions are
    unchanged; the soundness lemma below discharges `q = 0` via `2 ≤ n`. -/
def checkLeafSemD7Lift (b : Bool) (s M r : Nat) (reason : TerminalReason) : Bool :=
  checkLeafSemD7 b s M r reason ||
  (decide (r = 0) && checkLeafSemD7 b s M (r + M) reason)

theorem checkLeafSemD7Lift_sound :
    ∀ (b : Bool) (s M r : Nat) (reason : TerminalReason),
      checkLeafSemD7Lift b s M r reason = true →
      ∀ q : Nat, ¬ Delta7SliceSurvivesBranch b (r + q * M) := by
  intro b s M r reason h q hSurv
  by_cases h1 : checkLeafSemD7 b s M r reason = true
  · exact checkLeafSemD7_sound b s M r reason h1 q hSurv
  · have hor : checkLeafSemD7 b s M r reason = true ∨
        (decide (r = 0) && checkLeafSemD7 b s M (r + M) reason) = true := by
      unfold checkLeafSemD7Lift at h
      cases hc : checkLeafSemD7 b s M r reason with
      | true => exact Or.inl rfl
      | false =>
          cases hd : (decide (r = 0) && checkLeafSemD7 b s M (r + M) reason) with
          | true => exact Or.inr rfl
          | false =>
              rw [hc, hd] at h
              simp at h
    have h2 : (decide (r = 0) && checkLeafSemD7 b s M (r + M) reason) = true := by
      cases hor with
      | inl hA => exact absurd hA h1
      | inr hB => exact hB
    have hAnd := bool_and2_eq_true h2
    have hr : r = 0 := of_decide_eq_true hAnd.1
    subst hr
    cases q with
    | zero =>
        obtain ⟨a, hCand, -⟩ := hSurv
        have h2le := hCand.hBranchA
        simp at h2le
    | succ q' =>
        have hLift := checkLeafSemD7_sound b s M (0 + M) reason hAnd.2 q'
        have hEq : 0 + (q' + 1) * M = (0 + M) + q' * M := by
          rw [Nat.succ_mul]
          omega
        rw [hEq] at hSurv
        exact hLift hSurv

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §10.3. Generated branch-specific leaf tables + 16 trees per branch
-- (from delta7_bfs_rows.csv via generate_delta7_trees.py; branch labels
--  retained: F = u3=0 with 48 leaves / 83 rows, T = u3=1 with 56 / 102)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

def delta7LeafOkF (stage M r : Nat) (reason : TerminalReason) : Bool :=
  match stage, M, r, reason with
  | 0, 16, 2, .oddProbe => true
  | 0, 16, 5, .oddProbe => true
  | 0, 16, 6, .oddProbe => true
  | 0, 16, 7, .oddProbe => true
  | 0, 16, 8, .oddProbe => true
  | 0, 16, 9, .oddProbe => true
  | 0, 16, 11, .oddProbe => true
  | 0, 16, 12, .oddProbe => true
  | 1, 32, 0, .oddProbe => true
  | 1, 32, 1, .oddProbe => true
  | 1, 32, 3, .gmCollision => true
  | 1, 32, 10, .oddProbe => true
  | 1, 32, 19, .oddProbe => true
  | 1, 32, 20, .oddProbe => true
  | 1, 32, 29, .oddProbe => true
  | 1, 32, 30, .oddProbe => true
  | 1, 32, 31, .oddProbe => true
  | 2, 64, 13, .gmCollision => true
  | 2, 64, 15, .oddProbe => true
  | 2, 64, 16, .oddProbe => true
  | 2, 64, 17, .gmCollision => true
  | 2, 64, 26, .oddProbe => true
  | 2, 64, 47, .oddProbe => true
  | 2, 64, 48, .oddProbe => true
  | 2, 64, 58, .oddProbe => true
  | 3, 128, 4, .oddProbe => true
  | 3, 128, 36, .oddProbe => true
  | 3, 128, 45, .oddProbe => true
  | 3, 128, 78, .oddProbe => true
  | 3, 128, 100, .gmCollision => true
  | 3, 128, 110, .oddProbe => true
  | 3, 128, 113, .oddProbe => true
  | 4, 128, 68, .oddProbe => true
  | 4, 128, 109, .oddProbe => true
  | 4, 256, 14, .oddProbe => true
  | 4, 256, 174, .oddProbe => true
  | 5, 256, 49, .oddProbe => true
  | 5, 256, 177, .gmCollision => true
  | 5, 512, 46, .oddProbe => true
  | 5, 512, 302, .oddProbe => true
  | 6, 1024, 398, .gmCollision => true
  | 6, 1024, 654, .oddProbe => true
  | 6, 1024, 910, .oddProbe => true
  | 7, 2048, 1166, .oddProbe => true
  | 8, 4096, 2190, .gmCollision => true
  | 9, 8192, 142, .oddProbe => true
  | 10, 16384, 4238, .oddProbe => true
  | 10, 16384, 12430, .oddProbe => true
  | _, _, _, _ => false

def delta7TreeF0 : CertTree :=
  .split2 0 16 0 (.leaf 1 32 0 .oddProbe) (.split2 1 32 16 (.leaf 2 64 16 .oddProbe) (.leaf 2 64 48 .oddProbe))

def delta7TreeF1 : CertTree :=
  .split2 0 16 1 (.leaf 1 32 1 .oddProbe) (.split2 1 32 17 (.leaf 2 64 17 .gmCollision) (.split2 2 64 49 (.step1 3 128 49 (.split2 4 128 49 (.leaf 5 256 49 .oddProbe) (.leaf 5 256 177 .gmCollision))) (.leaf 3 128 113 .oddProbe)))

def delta7TreeF2 : CertTree :=
  .leaf 0 16 2 .oddProbe

def delta7TreeF3 : CertTree :=
  .split2 0 16 3 (.leaf 1 32 3 .gmCollision) (.leaf 1 32 19 .oddProbe)

def delta7TreeF4 : CertTree :=
  .split2 0 16 4 (.split2 1 32 4 (.split2 2 64 4 (.leaf 3 128 4 .oddProbe) (.step1 3 128 68 (.leaf 4 128 68 .oddProbe))) (.split2 2 64 36 (.leaf 3 128 36 .oddProbe) (.leaf 3 128 100 .gmCollision))) (.leaf 1 32 20 .oddProbe)

def delta7TreeF5 : CertTree :=
  .leaf 0 16 5 .oddProbe

def delta7TreeF6 : CertTree :=
  .leaf 0 16 6 .oddProbe

def delta7TreeF7 : CertTree :=
  .leaf 0 16 7 .oddProbe

def delta7TreeF8 : CertTree :=
  .leaf 0 16 8 .oddProbe

def delta7TreeF9 : CertTree :=
  .leaf 0 16 9 .oddProbe

def delta7TreeF10 : CertTree :=
  .split2 0 16 10 (.leaf 1 32 10 .oddProbe) (.split2 1 32 26 (.leaf 2 64 26 .oddProbe) (.leaf 2 64 58 .oddProbe))

def delta7TreeF11 : CertTree :=
  .leaf 0 16 11 .oddProbe

def delta7TreeF12 : CertTree :=
  .leaf 0 16 12 .oddProbe

def delta7TreeF13 : CertTree :=
  .split2 0 16 13 (.split2 1 32 13 (.leaf 2 64 13 .gmCollision) (.split2 2 64 45 (.leaf 3 128 45 .oddProbe) (.step1 3 128 109 (.leaf 4 128 109 .oddProbe)))) (.leaf 1 32 29 .oddProbe)

def delta7TreeF14 : CertTree :=
  .split2 0 16 14 (.split2 1 32 14 (.split2 2 64 14 (.split2 3 128 14 (.leaf 4 256 14 .oddProbe) (.split2 4 256 142 (.split2 5 512 142 (.split2 6 1024 142 (.split2 7 2048 142 (.split2 8 4096 142 (.leaf 9 8192 142 .oddProbe) (.split2 9 8192 4238 (.leaf 10 16384 4238 .oddProbe) (.leaf 10 16384 12430 .oddProbe))) (.leaf 8 4096 2190 .gmCollision)) (.leaf 7 2048 1166 .oddProbe)) (.leaf 6 1024 654 .oddProbe)) (.split2 5 512 398 (.leaf 6 1024 398 .gmCollision) (.leaf 6 1024 910 .oddProbe)))) (.leaf 3 128 78 .oddProbe)) (.split2 2 64 46 (.split2 3 128 46 (.split2 4 256 46 (.leaf 5 512 46 .oddProbe) (.leaf 5 512 302 .oddProbe)) (.leaf 4 256 174 .oddProbe)) (.leaf 3 128 110 .oddProbe))) (.leaf 1 32 30 .oddProbe)

def delta7TreeF15 : CertTree :=
  .split2 0 16 15 (.split2 1 32 15 (.leaf 2 64 15 .oddProbe) (.leaf 2 64 47 .oddProbe)) (.leaf 1 32 31 .oddProbe)

def delta7LeafOkT (stage M r : Nat) (reason : TerminalReason) : Bool :=
  match stage, M, r, reason with
  | 0, 16, 0, .gmCollision => true
  | 0, 16, 1, .oddProbe => true
  | 0, 16, 2, .oddProbe => true
  | 0, 16, 3, .oddProbe => true
  | 0, 16, 4, .oddProbe => true
  | 0, 16, 5, .oddProbe => true
  | 0, 16, 6, .gmCollision => true
  | 0, 16, 7, .oddProbe => true
  | 0, 16, 8, .oddProbe => true
  | 0, 16, 14, .oddProbe => true
  | 0, 16, 15, .gmCollision => true
  | 1, 32, 25, .oddProbe => true
  | 1, 32, 26, .oddProbe => true
  | 1, 32, 27, .oddProbe => true
  | 1, 32, 28, .oddProbe => true
  | 1, 32, 29, .oddProbe => true
  | 2, 64, 9, .gmCollision => true
  | 2, 64, 11, .oddProbe => true
  | 2, 64, 12, .oddProbe => true
  | 2, 64, 13, .gmCollision => true
  | 2, 64, 43, .oddProbe => true
  | 2, 64, 44, .oddProbe => true
  | 3, 128, 41, .oddProbe => true
  | 3, 128, 74, .oddProbe => true
  | 3, 128, 106, .oddProbe => true
  | 3, 128, 109, .oddProbe => true
  | 4, 128, 45, .gmCollision => true
  | 4, 128, 105, .oddProbe => true
  | 4, 256, 10, .oddProbe => true
  | 4, 256, 170, .oddProbe => true
  | 6, 1024, 42, .oddProbe => true
  | 6, 1024, 298, .oddProbe => true
  | 6, 1024, 394, .oddProbe => true
  | 6, 1024, 650, .oddProbe => true
  | 7, 2048, 554, .oddProbe => true
  | 7, 2048, 906, .oddProbe => true
  | 7, 2048, 1162, .oddProbe => true
  | 7, 2048, 1834, .oddProbe => true
  | 8, 4096, 810, .oddProbe => true
  | 8, 4096, 2186, .gmCollision => true
  | 8, 4096, 2858, .oddProbe => true
  | 9, 8192, 138, .oddProbe => true
  | 9, 8192, 1578, .oddProbe => true
  | 9, 8192, 1930, .oddProbe => true
  | 9, 8192, 3978, .gmCollision => true
  | 9, 8192, 7722, .oddProbe => true
  | 9, 8192, 8074, .oddProbe => true
  | 10, 16384, 4234, .oddProbe => true
  | 10, 16384, 5674, .gmCollision => true
  | 10, 16384, 12426, .oddProbe => true
  | 10, 16384, 14218, .gmCollision => true
  | 11, 16384, 3626, .oddProbe => true
  | 11, 16384, 11818, .oddProbe => true
  | 11, 16384, 13866, .oddProbe => true
  | 12, 32768, 6026, .oddProbe => true
  | 12, 32768, 22410, .oddProbe => true
  | _, _, _, _ => false

def delta7TreeT0 : CertTree :=
  .leaf 0 16 0 .gmCollision

def delta7TreeT1 : CertTree :=
  .leaf 0 16 1 .oddProbe

def delta7TreeT2 : CertTree :=
  .leaf 0 16 2 .oddProbe

def delta7TreeT3 : CertTree :=
  .leaf 0 16 3 .oddProbe

def delta7TreeT4 : CertTree :=
  .leaf 0 16 4 .oddProbe

def delta7TreeT5 : CertTree :=
  .leaf 0 16 5 .oddProbe

def delta7TreeT6 : CertTree :=
  .leaf 0 16 6 .gmCollision

def delta7TreeT7 : CertTree :=
  .leaf 0 16 7 .oddProbe

def delta7TreeT8 : CertTree :=
  .leaf 0 16 8 .oddProbe

def delta7TreeT9 : CertTree :=
  .split2 0 16 9 (.split2 1 32 9 (.leaf 2 64 9 .gmCollision) (.split2 2 64 41 (.leaf 3 128 41 .oddProbe) (.step1 3 128 105 (.leaf 4 128 105 .oddProbe)))) (.leaf 1 32 25 .oddProbe)

def delta7TreeT10 : CertTree :=
  .split2 0 16 10 (.split2 1 32 10 (.split2 2 64 10 (.split2 3 128 10 (.leaf 4 256 10 .oddProbe) (.split2 4 256 138 (.split2 5 512 138 (.split2 6 1024 138 (.split2 7 2048 138 (.split2 8 4096 138 (.leaf 9 8192 138 .oddProbe) (.split2 9 8192 4234 (.leaf 10 16384 4234 .oddProbe) (.leaf 10 16384 12426 .oddProbe))) (.leaf 8 4096 2186 .gmCollision)) (.leaf 7 2048 1162 .oddProbe)) (.leaf 6 1024 650 .oddProbe)) (.split2 5 512 394 (.leaf 6 1024 394 .oddProbe) (.split2 6 1024 906 (.leaf 7 2048 906 .oddProbe) (.split2 7 2048 1930 (.split2 8 4096 1930 (.leaf 9 8192 1930 .oddProbe) (.split2 9 8192 6026 (.step1 10 16384 6026 (.split2 11 16384 6026 (.leaf 12 32768 6026 .oddProbe) (.leaf 12 32768 22410 .oddProbe))) (.leaf 10 16384 14218 .gmCollision))) (.split2 8 4096 3978 (.leaf 9 8192 3978 .gmCollision) (.leaf 9 8192 8074 .oddProbe))))))) (.leaf 3 128 74 .oddProbe)) (.split2 2 64 42 (.split2 3 128 42 (.split2 4 256 42 (.split2 5 512 42 (.leaf 6 1024 42 .oddProbe) (.split2 6 1024 554 (.leaf 7 2048 554 .oddProbe) (.split2 7 2048 1578 (.split2 8 4096 1578 (.leaf 9 8192 1578 .oddProbe) (.split2 9 8192 5674 (.leaf 10 16384 5674 .gmCollision) (.step1 10 16384 13866 (.leaf 11 16384 13866 .oddProbe)))) (.split2 8 4096 3626 (.split2 9 8192 3626 (.step1 10 16384 3626 (.leaf 11 16384 3626 .oddProbe)) (.step1 10 16384 11818 (.leaf 11 16384 11818 .oddProbe))) (.leaf 9 8192 7722 .oddProbe))))) (.split2 5 512 298 (.leaf 6 1024 298 .oddProbe) (.split2 6 1024 810 (.split2 7 2048 810 (.leaf 8 4096 810 .oddProbe) (.leaf 8 4096 2858 .oddProbe)) (.leaf 7 2048 1834 .oddProbe)))) (.leaf 4 256 170 .oddProbe)) (.leaf 3 128 106 .oddProbe))) (.leaf 1 32 26 .oddProbe)

def delta7TreeT11 : CertTree :=
  .split2 0 16 11 (.split2 1 32 11 (.leaf 2 64 11 .oddProbe) (.leaf 2 64 43 .oddProbe)) (.leaf 1 32 27 .oddProbe)

def delta7TreeT12 : CertTree :=
  .split2 0 16 12 (.split2 1 32 12 (.leaf 2 64 12 .oddProbe) (.leaf 2 64 44 .oddProbe)) (.leaf 1 32 28 .oddProbe)

def delta7TreeT13 : CertTree :=
  .split2 0 16 13 (.split2 1 32 13 (.leaf 2 64 13 .gmCollision) (.split2 2 64 45 (.step1 3 128 45 (.leaf 4 128 45 .gmCollision)) (.leaf 3 128 109 .oddProbe))) (.leaf 1 32 29 .oddProbe)

def delta7TreeT14 : CertTree :=
  .leaf 0 16 14 .oddProbe

def delta7TreeT15 : CertTree :=
  .leaf 0 16 15 .gmCollision

theorem delta7_forestF_node_count_eq_83 :
    treeNodeCount delta7TreeF0 + treeNodeCount delta7TreeF1 +
    treeNodeCount delta7TreeF2 + treeNodeCount delta7TreeF3 +
    treeNodeCount delta7TreeF4 + treeNodeCount delta7TreeF5 +
    treeNodeCount delta7TreeF6 + treeNodeCount delta7TreeF7 +
    treeNodeCount delta7TreeF8 + treeNodeCount delta7TreeF9 +
    treeNodeCount delta7TreeF10 + treeNodeCount delta7TreeF11 +
    treeNodeCount delta7TreeF12 + treeNodeCount delta7TreeF13 +
    treeNodeCount delta7TreeF14 + treeNodeCount delta7TreeF15 = 83 := rfl

theorem delta7_forestT_node_count_eq_102 :
    treeNodeCount delta7TreeT0 + treeNodeCount delta7TreeT1 +
    treeNodeCount delta7TreeT2 + treeNodeCount delta7TreeT3 +
    treeNodeCount delta7TreeT4 + treeNodeCount delta7TreeT5 +
    treeNodeCount delta7TreeT6 + treeNodeCount delta7TreeT7 +
    treeNodeCount delta7TreeT8 + treeNodeCount delta7TreeT9 +
    treeNodeCount delta7TreeT10 + treeNodeCount delta7TreeT11 +
    treeNodeCount delta7TreeT12 + treeNodeCount delta7TreeT13 +
    treeNodeCount delta7TreeT14 + treeNodeCount delta7TreeT15 = 102 := rfl

/-- Generated forest node-count identity: 83 + 102 = 185 Wolfram rows,
    with branch labels retained (98 unique leaves = 48 + 56 across branches;
    the 6 cross-branch duplicate keys stay in separate branch forests). -/
theorem delta7_forests_node_count_eq_185 :
    (treeNodeCount delta7TreeF0 + treeNodeCount delta7TreeF1 +
    treeNodeCount delta7TreeF2 + treeNodeCount delta7TreeF3 +
    treeNodeCount delta7TreeF4 + treeNodeCount delta7TreeF5 +
    treeNodeCount delta7TreeF6 + treeNodeCount delta7TreeF7 +
    treeNodeCount delta7TreeF8 + treeNodeCount delta7TreeF9 +
    treeNodeCount delta7TreeF10 + treeNodeCount delta7TreeF11 +
    treeNodeCount delta7TreeF12 + treeNodeCount delta7TreeF13 +
    treeNodeCount delta7TreeF14 + treeNodeCount delta7TreeF15) +
    (treeNodeCount delta7TreeT0 + treeNodeCount delta7TreeT1 +
    treeNodeCount delta7TreeT2 + treeNodeCount delta7TreeT3 +
    treeNodeCount delta7TreeT4 + treeNodeCount delta7TreeT5 +
    treeNodeCount delta7TreeT6 + treeNodeCount delta7TreeT7 +
    treeNodeCount delta7TreeT8 + treeNodeCount delta7TreeT9 +
    treeNodeCount delta7TreeT10 + treeNodeCount delta7TreeT11 +
    treeNodeCount delta7TreeT12 + treeNodeCount delta7TreeT13 +
    treeNodeCount delta7TreeT14 + treeNodeCount delta7TreeT15) = 185 := rfl

theorem delta7_forestF_valid :
    checkMod16Forest delta7LeafOkF
      delta7TreeF0 delta7TreeF1 delta7TreeF2 delta7TreeF3
      delta7TreeF4 delta7TreeF5 delta7TreeF6 delta7TreeF7
      delta7TreeF8 delta7TreeF9 delta7TreeF10 delta7TreeF11
      delta7TreeF12 delta7TreeF13 delta7TreeF14 delta7TreeF15 = true := by
  decide

theorem delta7_forestT_valid :
    checkMod16Forest delta7LeafOkT
      delta7TreeT0 delta7TreeT1 delta7TreeT2 delta7TreeT3
      delta7TreeT4 delta7TreeT5 delta7TreeT6 delta7TreeT7
      delta7TreeT8 delta7TreeT9 delta7TreeT10 delta7TreeT11
      delta7TreeT12 delta7TreeT13 delta7TreeT14 delta7TreeT15 = true := by
  decide

set_option maxHeartbeats 1600000

theorem delta7_forestF_sem_valid :
    checkMod16Forest (checkLeafSemD7Lift false)
      delta7TreeF0 delta7TreeF1 delta7TreeF2 delta7TreeF3
      delta7TreeF4 delta7TreeF5 delta7TreeF6 delta7TreeF7
      delta7TreeF8 delta7TreeF9 delta7TreeF10 delta7TreeF11
      delta7TreeF12 delta7TreeF13 delta7TreeF14 delta7TreeF15 = true := by
  decide

theorem delta7_forestT_sem_valid :
    checkMod16Forest (checkLeafSemD7Lift true)
      delta7TreeT0 delta7TreeT1 delta7TreeT2 delta7TreeT3
      delta7TreeT4 delta7TreeT5 delta7TreeT6 delta7TreeT7
      delta7TreeT8 delta7TreeT9 delta7TreeT10 delta7TreeT11
      delta7TreeT12 delta7TreeT13 delta7TreeT14 delta7TreeT15 = true := by
  decide

/-- **Unconditional `Δ = 7` Branch Exclusions (standalone framework)**:
    No candidate in the `u3 = false` branch, and none in the `u3 = true`
    branch, survives. Together (case split on `u 3`) this is branch coverage. -/
theorem delta7_branch_false_complete_exclusion :
    ∀ n : Nat, ¬ Delta7SliceSurvivesBranch false n :=
  reusable_slice_certificate_sound_mod16 (Delta7SliceSurvivesBranch false) (checkLeafSemD7Lift false)
    delta7TreeF0 delta7TreeF1 delta7TreeF2 delta7TreeF3
    delta7TreeF4 delta7TreeF5 delta7TreeF6 delta7TreeF7
    delta7TreeF8 delta7TreeF9 delta7TreeF10 delta7TreeF11
    delta7TreeF12 delta7TreeF13 delta7TreeF14 delta7TreeF15
    delta7_forestF_sem_valid (checkLeafSemD7Lift_sound false)

theorem delta7_branch_true_complete_exclusion :
    ∀ n : Nat, ¬ Delta7SliceSurvivesBranch true n :=
  reusable_slice_certificate_sound_mod16 (Delta7SliceSurvivesBranch true) (checkLeafSemD7Lift true)
    delta7TreeT0 delta7TreeT1 delta7TreeT2 delta7TreeT3
    delta7TreeT4 delta7TreeT5 delta7TreeT6 delta7TreeT7
    delta7TreeT8 delta7TreeT9 delta7TreeT10 delta7TreeT11
    delta7TreeT12 delta7TreeT13 delta7TreeT14 delta7TreeT15
    delta7_forestT_sem_valid (checkLeafSemD7Lift_sound true)

/-- **Unconditional `Δ = 7` Slice Exclusion (standalone framework only)**:
    Case split on the candidate's free bit `u 3`: both branches are excluded
    by their branch-specific forests, so no `n` survives Δ=7. This does NOT
    prove the official `Problem1`; the `reconLeft`/`rawWave`-to-`cell` bridge
    remains open (see HANDOFF_PACKET.md claim boundary). -/
theorem delta7_slice_complete_exclusion :
    ∀ n : Nat, ¬ Delta7SliceSurvives n := by
  intro n ⟨a, hSurv⟩
  cases hb : relCarrier a n 3 with
  | false =>
      exact delta7_branch_false_complete_exclusion n ⟨a, hSurv, hb⟩
  | true =>
      exact delta7_branch_true_complete_exclusion n ⟨a, hSurv, hb⟩

theorem delta7_branch_a_complete_exclusion (a : Nat → Bool) (n : Nat) :
    ¬ Delta7CandidateSurvivesFor a n :=
  fun hSurv => delta7_slice_complete_exclusion n ⟨a, hSurv⟩

#print axioms ValidPeriodicCol.eval_at_progression7
#print axioms reusable_slice_certificate_sound_mod16
#print axioms initD7Full_valid
#print axioms checkLeafSemD7_sound
#print axioms checkLeafSemD7Lift_sound
#print axioms delta7_forestF_sem_valid
#print axioms delta7_forestT_sem_valid
#print axioms delta7_slice_complete_exclusion
#print axioms delta7_branch_a_complete_exclusion

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §11. Δ=8 slice exclusion (EVEN D; boundary 2*n+8)
-- Ported from the Wolfram Δ=8 certificate (run_delta8_rows.wls,
-- HANDOFF_PACKET.md in scratch/delta8_lean_port_handoff_20261028_v1).
-- Differences from Δ=7: survival boundary `2*n+8`; even probe is column
-- `8+2*s` (boundary component .1) and odd probe is column `9+2*s`
-- (component .2); the odd terminal check is TWO-STEP (build the flipped
-- even intermediate, then evaluate column `9+2*s`); stage-0 modulus is 32.
-- The stage pair is still columns (6+2*s, 7+2*s) with previous bit
-- `u (3+s)`, and the initial pair construction is the Δ=7 one — reused
-- below as a VERIFIED conjecture (its validity proof is re-proved here
-- against Δ=8 candidates, using only u1=true, u2=false, b=u3).
-- Claim boundary: standalone `reconLeft`/`rawWave` framework only; this
-- does NOT prove the official kit `cell`/`Problem1` bridge.
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Concrete `Δ = 8` Candidate-Survival Predicate (`Delta8CandidateSurvivesFor a n`)**:
    Same shape as `Delta5CandidateSurvivesFor` with boundary `M = 2 * n + 8`. -/
structure Delta8CandidateSurvivesFor (a : Nat → Bool) (n : Nat) : Prop where
  hBranchA : 2 ≤ n
  hLeadZero : ∀ i < n, a i = false
  hFirstOne : a n = true
  hSecondZero : a (n + 1) = false
  hGoldenMean : ∀ i : Nat, (a i && a (i + 1)) = false
  hBoundary : ∀ s : Nat,
    subDiag a (2 * n + 8) 0 s = true ∧
    subDiag a (2 * n + 8) 1 s = true

/-- Existential `Δ = 8` slice-survival predicate. -/
def Delta8SliceSurvives (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta8CandidateSurvivesFor a n

/-- `Δ = 8` slice-survival restricted to one initial branch `u 3 = b`. -/
def Delta8SliceSurvivesBranch (b : Bool) (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta8CandidateSurvivesFor a n ∧ relCarrier a n 3 = b

theorem Delta8CandidateSurvivesFor.relCarrier_one {a : Nat → Bool} {n : Nat}
    (hSurv : Delta8CandidateSurvivesFor a n) :
    relCarrier a n 1 = true :=
  hSurv.hFirstOne

theorem Delta8CandidateSurvivesFor.relCarrier_two {a : Nat → Bool} {n : Nat}
    (hSurv : Delta8CandidateSurvivesFor a n) :
    relCarrier a n 2 = false :=
  hSurv.hSecondZero

/-- Golden-Mean at the stage boundary for Δ=8: bits `3+s` and `4+s` are never both true. -/
theorem Delta8CandidateSurvivesFor.relCarrier_gm8 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta8CandidateSurvivesFor a n) (s : Nat) :
    (relCarrier a n (3 + s) && relCarrier a n (4 + s)) = false := by
  have h1 : 3 + s = (s + 2) + 1 := by omega
  have h2 : 4 + s = (s + 3) + 1 := by omega
  rw [h1, h2]
  dsimp [relCarrier]
  have hIdx : n + (s + 3) = (n + (s + 2)) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + (s + 2))

/-- Even probe for Δ=8 is boundary component `.1`: column `8 + 2*s`. -/
theorem Delta8CandidateSurvivesFor.rawWave_even_probe8 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta8CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (8 + 2 * s) (2 * n + 8 + s) = true := by
  have h1 := (hSurv.hBoundary s).1
  unfold subDiag at h1
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (8 + 2 * s) (2 * n + 8 + s) (s + 0) (by omega)] at h1
  exact h1

/-- Odd probe for Δ=8 is boundary component `.2`: column `9 + 2*s`. -/
theorem Delta8CandidateSurvivesFor.rawWave_odd_probe8 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta8CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (9 + 2 * s) (2 * n + 8 + s) = true := by
  have h2 := (hSurv.hBoundary s).2
  unfold subDiag at h2
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (9 + 2 * s) (2 * n + 8 + s) (s + 1) (by omega)] at h2
  exact h2

theorem Delta8CandidateSurvivesFor.even_probe_forces_bit8 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta8CandidateSurvivesFor a n) (s : Nat) :
    relCarrier a n (4 + s) =
      !(rawWave (zeroTop (relCarrier a n) (4 + s)) (8 + 2 * s) (2 * n + 8 + s)) := by
  have hEven := hSurv.rawWave_even_probe8 s
  have hCol : 8 + 2 * s = 2 * (4 + s) := by omega
  rw [hCol] at hEven ⊢
  have hXor := rawWave_even_col_top_bit_xor (relCarrier a n) (4 + s) (by omega) (2 * n + 8 + s) (by omega)
  rw [hXor] at hEven
  revert hEven
  cases relCarrier a n (4 + s) <;>
  cases rawWave (zeroTop (relCarrier a n) (4 + s)) (2 * (4 + s)) (2 * n + 8 + s) <;>
  decide

/-- `ValidPeriodicCol.eval_at_progression` generalized from `+5`/`+7` to `+8`
    (same proof; only the base-depth/progression offset changes). -/
theorem ValidPeriodicCol.eval_at_progression8 {v : Nat → Bool} {delta p : Nat}
    {trans : List Bool} {per : PTree}
    (hValid : ValidPeriodicCol v delta p trans per)
    (s r M q : Nat)
    (hBase : delta ≤ 2 * r + 8 + s)
    (hDiv : (2 * M) % p = 0) :
    rawWave v delta (2 * (r + q * M) + 8 + s) = evalPeriodicCol delta p trans per (2 * r + 8 + s) := by
  have hMul : 2 * (r + q * M) = 2 * r + q * (2 * M) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc]
  have hSplit : 2 * (r + q * M) + 8 + s = (2 * r + 8 + s) + (q * ((2 * M) / p)) * p := by
    have hExact : ((2 * M) / p) * p = 2 * M := mul_div_exact_of_mod_eq_zero hDiv
    calc
      2 * (r + q * M) + 8 + s = (2 * r + 8 + s) + q * (2 * M) := by omega
      _ = (2 * r + 8 + s) + q * (((2 * M) / p) * p) := by rw [hExact]
      _ = (2 * r + 8 + s) + (q * ((2 * M) / p)) * p := by rw [Nat.mul_assoc]
  rw [hSplit, hValid.periodic_mul (2 * r + 8 + s) hBase (q * ((2 * M) / p)),
      evalPeriodicCol_eq_rawWave hValid (2 * r + 8 + s)]

theorem bool_and5_eq_true {a b c d e : Bool} (h : (a && b && c && d && e) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §11.1. Two-branch Δ=8 initialization / coverage
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Δ=8 stage state: pair of columns `6+2s, 7+2s` plus previous bit `u (3+s)`. -/
structure ValidStageState8 (u : Nat → Bool) (s : Nat) (st : StageState) : Prop where
  pair : ValidPeriodicPair u (6 + 2 * s) st.1
  hPrev : st.2 = u (3 + s)

/-- Δ=8 stage-0 column pair. CONJECTURE (from HANDOFF_PACKET.md) verified
    below: for even D=8 the initial prefix length is again 3 (`100`/`101`),
    so the Δ=7 initial-pair construction is reused literally. The free bit
    `b = u 3` enters exactly at the `stepPair 6 b` step inside `initD7Pair`. -/
def initD8Pair (b : Bool) : ColPairState :=
  initD7Pair b

def initD8Full (b : Bool) : StageState :=
  (initD8Pair b, b)

/-- Verification of the init-reuse conjecture: pair validity for `initD8Pair`
    is exactly `initD7Pair_valid`, whose proof uses only `u 1 = true`,
    `u 2 = false`, `b = u 3` — all available for Δ=8 candidates. -/
theorem initD8Pair_valid (u : Nat → Bool) (hu1 : u 1 = true) (hu2 : u 2 = false)
    (b : Bool) (hb : b = u 3) :
    ValidPeriodicPair u 6 (initD8Pair b) :=
  initD7Pair_valid u hu1 hu2 b hb

/-- Stage-0 validity + branch coverage for Δ=8: for every candidate, its own
    branch bit `b = relCarrier a n 3` gives a valid initial stage state.
    Case-splitting on `b = false/true` in the forest theorems below therefore
    covers both admissible `u3` values; no branch is missing. -/
theorem initD8Full_valid {a : Nat → Bool} {n : Nat}
    (hSurv : Delta8CandidateSurvivesFor a n) :
    ValidStageState8 (relCarrier a n) 0 (initD8Full (relCarrier a n 3)) :=
  ⟨initD8Pair_valid (relCarrier a n) hSurv.relCarrier_one hSurv.relCarrier_two
      (relCarrier a n 3) rfl,
   rfl⟩

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §11.2. Δ=8 stage-step / terminal soundness
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

def advanceStageStatePair8 (s M r : Nat) (st : StageState) : Option StageState :=
  let deltaEven := 8 + 2 * s
  let dBase := 2 * r + 8 + s
  let sEvenFalse := stepPair deltaEven false st.1
  if decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) then
    let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
    if !(st.2 && bNext) then
      let sEvenTrue := flipPairCol1 bNext sEvenFalse
      let sNext := stepPair (9 + 2 * s) false sEvenTrue
      some (sNext, bNext)
    else
      none
  else
    none

def checkTerminalStageStatePair8 (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  match reason with
  | .oddProbe =>
      let dBase := 2 * r + 8 + s
      let sEvenFalse := stepPair (8 + 2 * s) false st.1
      let bNext := !(evalPairCol1 (8 + 2 * s) sEvenFalse dBase)
      let sOdd := stepPair (9 + 2 * s) false (flipPairCol1 bNext sEvenFalse)
      decide (8 + 2 * s ≤ dBase) && decide (9 + 2 * s ≤ dBase) &&
      ((2 * M) % sEvenFalse.1 == 0) && ((2 * M) % sOdd.1 == 0) &&
      (evalPairCol1 (9 + 2 * s) sOdd dBase == false)
  | .gmCollision =>
      let deltaEven := 8 + 2 * s
      let dBase := 2 * r + 8 + s
      let sEvenFalse := stepPair deltaEven false st.1
      let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
      decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) &&
      st.2 && bNext

theorem even_probe_forces_bNext8 {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta8CandidateSurvivesFor a (r + q * M))
    (pair : ColPairState)
    (hPair : ValidPeriodicPair (relCarrier a (r + q * M)) (6 + 2 * s) pair)
    (hBase : 8 + 2 * s ≤ 2 * r + 8 + s)
    (hDiv : (2 * M) % (stepPair (8 + 2 * s) false pair).1 = 0) :
    (!evalPairCol1 (8 + 2 * s) (stepPair (8 + 2 * s) false pair) (2 * r + 8 + s)) =
      relCarrier a (r + q * M) (4 + s) := by
  have hFalsePair := sEvenFalse_valid7 (relCarrier a (r + q * M)) s pair hPair
  have hCol1 := hFalsePair.col1_eq (by omega : 7 + 2 * s + 1 = 8 + 2 * s)
  have hEval := hCol1.eval_at_progression8 s r M q hBase hDiv
  unfold evalPairCol1
  rw [← hEval]
  exact (hSurv.even_probe_forces_bit8 s).symm

theorem advanceStageStatePair8_sound {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta8CandidateSurvivesFor a (r + q * M))
    (st st' : StageState)
    (hValid : ValidStageState8 (relCarrier a (r + q * M)) s st)
    (hAdv : advanceStageStatePair8 s M r st = some st') :
    ValidStageState8 (relCarrier a (r + q * M)) (s + 1) st' := by
  unfold advanceStageStatePair8 at hAdv
  dsimp only at hAdv
  split at hAdv
  · rename_i hCond1
    split at hAdv
    · injection hAdv with hSt'
      subst hSt'
      have hSplit1 := bool_and2_eq_true hCond1
      have hBase : 8 + 2 * s ≤ 2 * r + 8 + s := of_decide_eq_true hSplit1.1
      have hDiv : (2 * M) % (stepPair (8 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit1.2
      let bNext := !(evalPairCol1 (8 + 2 * s) (stepPair (8 + 2 * s) false st.1) (2 * r + 8 + s))
      have hbNext : bNext = relCarrier a (r + q * M) (4 + s) :=
        even_probe_forces_bNext8 hSurv st.1 hValid.pair hBase hDiv
      have hFalsePair := sEvenFalse_valid7 (relCarrier a (r + q * M)) s st.1 hValid.pair
      have hFlip : ValidPeriodicPair (relCarrier a (r + q * M)) (7 + 2 * s)
          (flipPairCol1 bNext (stepPair (8 + 2 * s) false st.1)) := by
        have hEqOdd : 2 * (4 + s) - 1 = 7 + 2 * s := by omega
        rw [← hEqOdd] at hFalsePair ⊢
        exact flipPairCol1_valid (relCarrier a (r + q * M)) (4 + s) (by omega) bNext hbNext
          (stepPair (8 + 2 * s) false st.1) hFalsePair
      have hNextPair := stepPair_preserves_valid (relCarrier a (r + q * M)) (7 + 2 * s) false
        (flipPairCol1 bNext (stepPair (8 + 2 * s) false st.1)) (by omega) hFlip
      have hEq6 : 7 + 2 * s + 1 = 6 + 2 * (s + 1) := by omega
      have hEq7 : 7 + 2 * s + 2 = 9 + 2 * s := by omega
      rw [hEq6, hEq7] at hNextPair
      refine ⟨hNextPair, ?_⟩
      dsimp only
      have hIdx : 3 + (s + 1) = 4 + s := by omega
      rw [hIdx]
      exact hbNext
    · contradiction
  · contradiction

theorem checkTerminalStageStatePair8_sound {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta8CandidateSurvivesFor a (r + q * M))
    (reason : TerminalReason) (st : StageState)
    (hValid : ValidStageState8 (relCarrier a (r + q * M)) s st)
    (hTerm : checkTerminalStageStatePair8 s M r reason st = true) :
    False := by
  cases reason with
  | oddProbe =>
      unfold checkTerminalStageStatePair8 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and5_eq_true hTerm
      have hBaseE : 8 + 2 * s ≤ 2 * r + 8 + s := of_decide_eq_true hSplit.1
      have hBaseO : 9 + 2 * s ≤ 2 * r + 8 + s := of_decide_eq_true hSplit.2.1
      have hDivE : (2 * M) % (stepPair (8 + 2 * s) false st.1).1 = 0 :=
        of_decide_eq_true hSplit.2.2.1
      have hDivO : (2 * M) % (stepPair (9 + 2 * s) false
          (flipPairCol1 (!evalPairCol1 (8 + 2 * s) (stepPair (8 + 2 * s) false st.1) (2 * r + 8 + s))
            (stepPair (8 + 2 * s) false st.1))).1 = 0 :=
        of_decide_eq_true hSplit.2.2.2.1
      have hEvalFalse : evalPairCol1 (9 + 2 * s)
          (stepPair (9 + 2 * s) false
            (flipPairCol1 (!evalPairCol1 (8 + 2 * s) (stepPair (8 + 2 * s) false st.1) (2 * r + 8 + s))
              (stepPair (8 + 2 * s) false st.1))) (2 * r + 8 + s) = false :=
        bool_eq_false_of_beq _ hSplit.2.2.2.2
      have hbNext : (!evalPairCol1 (8 + 2 * s) (stepPair (8 + 2 * s) false st.1) (2 * r + 8 + s)) =
          relCarrier a (r + q * M) (4 + s) :=
        even_probe_forces_bNext8 hSurv st.1 hValid.pair hBaseE hDivE
      have hFalsePair := sEvenFalse_valid7 (relCarrier a (r + q * M)) s st.1 hValid.pair
      have hFlip : ValidPeriodicPair (relCarrier a (r + q * M)) (7 + 2 * s)
          (flipPairCol1 (!evalPairCol1 (8 + 2 * s) (stepPair (8 + 2 * s) false st.1) (2 * r + 8 + s))
            (stepPair (8 + 2 * s) false st.1)) := by
        have hEqOdd : 2 * (4 + s) - 1 = 7 + 2 * s := by omega
        rw [← hEqOdd] at hFalsePair ⊢
        exact flipPairCol1_valid (relCarrier a (r + q * M)) (4 + s) (by omega) _ hbNext
          (stepPair (8 + 2 * s) false st.1) hFalsePair
      have hOddPair := stepPair_preserves_valid (relCarrier a (r + q * M)) (7 + 2 * s) false
        (flipPairCol1 (!evalPairCol1 (8 + 2 * s) (stepPair (8 + 2 * s) false st.1) (2 * r + 8 + s))
          (stepPair (8 + 2 * s) false st.1)) (by omega) hFlip
      have hEq8 : 7 + 2 * s + 1 = 8 + 2 * s := by omega
      have hEq9 : 7 + 2 * s + 2 = 9 + 2 * s := by omega
      rw [hEq8, hEq9] at hOddPair
      have hCol1 := hOddPair.col1_eq (by omega : 8 + 2 * s + 1 = 9 + 2 * s)
      have hEval := hCol1.eval_at_progression8 s r M q hBaseO hDivO
      have hTrue := hSurv.rawWave_odd_probe8 s
      have hEvalFalse2 : evalPeriodicCol (9 + 2 * s) _ _ _ (2 * r + 8 + s) = false := hEvalFalse
      rw [hEval, hEvalFalse2] at hTrue
      contradiction
  | gmCollision =>
      unfold checkTerminalStageStatePair8 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and4_eq_true _ _ _ _ hTerm
      have hBase : 8 + 2 * s ≤ 2 * r + 8 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % (stepPair (8 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit.2.1
      have hbNext : (!evalPairCol1 (8 + 2 * s) (stepPair (8 + 2 * s) false st.1) (2 * r + 8 + s)) =
          relCarrier a (r + q * M) (4 + s) :=
        even_probe_forces_bNext8 hSurv st.1 hValid.pair hBase hDiv
      have hGM := hSurv.relCarrier_gm8 s
      rw [← hValid.hPrev, ← hbNext, hSplit.2.2.1, hSplit.2.2.2] at hGM
      contradiction

def runStagesToLeaf8 (M r : Nat) : Nat → Nat → StageState → Option StageState
  | 0, _, st => some st
  | rem + 1, k, st =>
      match advanceStageStatePair8 k M r st with
      | some st' => runStagesToLeaf8 M r rem (k + 1) st'
      | none => none

/-- Branch-specific Δ=8 semantic leaf checker: stages are run from
    `initD8Full b`, so the `u3 = false` and `u3 = true` forests never share
    a leaf checker and cross-branch duplicate leaf keys are never merged. -/
def checkLeafSemD8 (b : Bool) (s M r : Nat) (reason : TerminalReason) : Bool :=
  match runStagesToLeaf8 M r s 0 (initD8Full b) with
  | some st => checkTerminalStageStatePair8 s M r reason st
  | none => false

theorem runStagesToLeaf8_sound {a : Nat → Bool} {M r q : Nat}
    (hSurv : Delta8CandidateSurvivesFor a (r + q * M)) :
    ∀ (rem k : Nat) (st stFinal : StageState),
      ValidStageState8 (relCarrier a (r + q * M)) k st →
      runStagesToLeaf8 M r rem k st = some stFinal →
      ValidStageState8 (relCarrier a (r + q * M)) (k + rem) stFinal
  | 0, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf8] at hRun
      injection hRun with hEq
      subst hEq
      have hAdd : k + 0 = k := by omega
      rw [hAdd]
      exact hValid
  | rem + 1, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf8] at hRun
      cases hAdv : advanceStageStatePair8 k M r st with
      | none =>
          rw [hAdv] at hRun
          contradiction
      | some st' =>
          rw [hAdv] at hRun
          have hValid' := advanceStageStatePair8_sound hSurv st st' hValid hAdv
          have ih := runStagesToLeaf8_sound hSurv rem (k + 1) st' stFinal hValid' hRun
          have hAdd : (k + 1) + rem = k + (rem + 1) := by omega
          rw [hAdd] at ih
          exact ih

/-- **Branch Leaf Soundness (`checkLeafSemD8`)**:
    A leaf accepted by the branch-`b` checker refutes every Δ=8 candidate in
    its progression whose initial branch bit `u 3` equals `b`. -/
theorem checkLeafSemD8_sound :
    ∀ (b : Bool) (s M r : Nat) (reason : TerminalReason),
      checkLeafSemD8 b s M r reason = true →
      ∀ q : Nat, ¬ Delta8SliceSurvivesBranch b (r + q * M) := by
  intro b s M r reason hLeaf q ⟨a, hSurv, hb⟩
  unfold checkLeafSemD8 at hLeaf
  cases hRun : runStagesToLeaf8 M r s 0 (initD8Full b) with
  | none =>
      rw [hRun] at hLeaf
      contradiction
  | some stFinal =>
      rw [hRun] at hLeaf
      have hInit : ValidStageState8 (relCarrier a (r + q * M)) 0 (initD8Full b) := by
        rw [← hb]
        exact initD8Full_valid hSurv
      have hFinal0 := runStagesToLeaf8_sound hSurv s 0 (initD8Full b) stFinal hInit hRun
      have hZeroAdd : 0 + s = s := by omega
      rw [hZeroAdd] at hFinal0
      exact checkTerminalStageStatePair8_sound hSurv reason stFinal hFinal0 hLeaf



-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §11.3. Generated branch-specific leaf tables + 32 trees per branch
-- (from delta8_bfs_rows.csv via generate_delta8_trees.py; branch labels
--  retained: F = u3=0 with 75 leaves / 138 rows, T = u3=1 with 54 / 84;
--  the three cross-branch duplicate stage-0 keys stay in both forests)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

def delta8LeafOkF (stage M r : Nat) (reason : TerminalReason) : Bool :=
  match stage, M, r, reason with
  | 0, 32, 0, .oddProbe => true
  | 0, 32, 3, .oddProbe => true
  | 0, 32, 4, .oddProbe => true
  | 0, 32, 5, .oddProbe => true
  | 0, 32, 6, .oddProbe => true
  | 0, 32, 9, .oddProbe => true
  | 0, 32, 13, .oddProbe => true
  | 0, 32, 15, .oddProbe => true
  | 0, 32, 17, .oddProbe => true
  | 0, 32, 18, .oddProbe => true
  | 0, 32, 23, .oddProbe => true
  | 0, 32, 24, .oddProbe => true
  | 0, 32, 26, .oddProbe => true
  | 0, 32, 27, .oddProbe => true
  | 0, 32, 28, .oddProbe => true
  | 0, 32, 30, .oddProbe => true
  | 1, 32, 2, .oddProbe => true
  | 1, 32, 7, .oddProbe => true
  | 1, 32, 10, .oddProbe => true
  | 1, 32, 12, .oddProbe => true
  | 1, 32, 14, .oddProbe => true
  | 1, 32, 16, .gmCollision => true
  | 1, 32, 19, .oddProbe => true
  | 1, 32, 21, .oddProbe => true
  | 1, 32, 25, .gmCollision => true
  | 1, 32, 31, .gmCollision => true
  | 2, 128, 1, .oddProbe => true
  | 2, 128, 20, .gmCollision => true
  | 2, 128, 33, .oddProbe => true
  | 2, 128, 72, .oddProbe => true
  | 2, 128, 75, .oddProbe => true
  | 2, 128, 84, .gmCollision => true
  | 2, 128, 86, .oddProbe => true
  | 2, 128, 93, .oddProbe => true
  | 2, 128, 104, .oddProbe => true
  | 2, 128, 107, .oddProbe => true
  | 2, 128, 116, .oddProbe => true
  | 2, 128, 118, .oddProbe => true
  | 2, 128, 125, .oddProbe => true
  | 3, 128, 61, .gmCollision => true
  | 3, 128, 97, .gmCollision => true
  | 3, 256, 40, .oddProbe => true
  | 3, 256, 43, .oddProbe => true
  | 3, 256, 136, .oddProbe => true
  | 3, 256, 139, .oddProbe => true
  | 4, 128, 29, .gmCollision => true
  | 4, 128, 65, .gmCollision => true
  | 4, 256, 8, .gmCollision => true
  | 4, 256, 11, .oddProbe => true
  | 4, 256, 22, .oddProbe => true
  | 4, 256, 52, .oddProbe => true
  | 4, 256, 54, .oddProbe => true
  | 5, 512, 150, .oddProbe => true
  | 5, 512, 180, .oddProbe => true
  | 5, 512, 438, .oddProbe => true
  | 5, 1024, 168, .oddProbe => true
  | 5, 1024, 171, .oddProbe => true
  | 5, 1024, 424, .oddProbe => true
  | 5, 1024, 427, .gmCollision => true
  | 5, 1024, 939, .gmCollision => true
  | 6, 1024, 436, .oddProbe => true
  | 6, 1024, 694, .oddProbe => true
  | 6, 1024, 918, .oddProbe => true
  | 6, 1024, 936, .gmCollision => true
  | 6, 2048, 1707, .oddProbe => true
  | 7, 1024, 680, .oddProbe => true
  | 7, 2048, 182, .gmCollision => true
  | 7, 2048, 406, .oddProbe => true
  | 7, 2048, 683, .oddProbe => true
  | 8, 2048, 1206, .oddProbe => true
  | 8, 2048, 1430, .oddProbe => true
  | 8, 4096, 2996, .oddProbe => true
  | 8, 4096, 4020, .oddProbe => true
  | 9, 4096, 948, .oddProbe => true
  | 9, 4096, 1972, .oddProbe => true
  | _, _, _, _ => false

def delta8TreeF0 : CertTree :=
  .leaf 0 32 0 .oddProbe

def delta8TreeF1 : CertTree :=
  .step1 0 32 1 (.split4 1 32 1 (.leaf 2 128 1 .oddProbe) (.leaf 2 128 33 .oddProbe) (.step1 2 128 65 (.step1 3 128 65 (.leaf 4 128 65 .gmCollision))) (.step1 2 128 97 (.leaf 3 128 97 .gmCollision)))

def delta8TreeF2 : CertTree :=
  .step1 0 32 2 (.leaf 1 32 2 .oddProbe)

def delta8TreeF3 : CertTree :=
  .leaf 0 32 3 .oddProbe

def delta8TreeF4 : CertTree :=
  .leaf 0 32 4 .oddProbe

def delta8TreeF5 : CertTree :=
  .leaf 0 32 5 .oddProbe

def delta8TreeF6 : CertTree :=
  .leaf 0 32 6 .oddProbe

def delta8TreeF7 : CertTree :=
  .step1 0 32 7 (.leaf 1 32 7 .oddProbe)

def delta8TreeF8 : CertTree :=
  .step1 0 32 8 (.split4 1 32 8 (.split2 2 128 8 (.step1 3 256 8 (.leaf 4 256 8 .gmCollision)) (.leaf 3 256 136 .oddProbe)) (.split2 2 128 40 (.leaf 3 256 40 .oddProbe) (.step1 3 256 168 (.split4 4 256 168 (.leaf 5 1024 168 .oddProbe) (.leaf 5 1024 424 .oddProbe) (.step1 5 1024 680 (.step1 6 1024 680 (.leaf 7 1024 680 .oddProbe))) (.step1 5 1024 936 (.leaf 6 1024 936 .gmCollision))))) (.leaf 2 128 72 .oddProbe) (.leaf 2 128 104 .oddProbe))

def delta8TreeF9 : CertTree :=
  .leaf 0 32 9 .oddProbe

def delta8TreeF10 : CertTree :=
  .step1 0 32 10 (.leaf 1 32 10 .oddProbe)

def delta8TreeF11 : CertTree :=
  .step1 0 32 11 (.split4 1 32 11 (.split2 2 128 11 (.step1 3 256 11 (.leaf 4 256 11 .oddProbe)) (.leaf 3 256 139 .oddProbe)) (.split2 2 128 43 (.leaf 3 256 43 .oddProbe) (.step1 3 256 171 (.split4 4 256 171 (.leaf 5 1024 171 .oddProbe) (.leaf 5 1024 427 .gmCollision) (.split2 5 1024 683 (.step1 6 2048 683 (.leaf 7 2048 683 .oddProbe)) (.leaf 6 2048 1707 .oddProbe)) (.leaf 5 1024 939 .gmCollision)))) (.leaf 2 128 75 .oddProbe) (.leaf 2 128 107 .oddProbe))

def delta8TreeF12 : CertTree :=
  .step1 0 32 12 (.leaf 1 32 12 .oddProbe)

def delta8TreeF13 : CertTree :=
  .leaf 0 32 13 .oddProbe

def delta8TreeF14 : CertTree :=
  .step1 0 32 14 (.leaf 1 32 14 .oddProbe)

def delta8TreeF15 : CertTree :=
  .leaf 0 32 15 .oddProbe

def delta8TreeF16 : CertTree :=
  .step1 0 32 16 (.leaf 1 32 16 .gmCollision)

def delta8TreeF17 : CertTree :=
  .leaf 0 32 17 .oddProbe

def delta8TreeF18 : CertTree :=
  .leaf 0 32 18 .oddProbe

def delta8TreeF19 : CertTree :=
  .step1 0 32 19 (.leaf 1 32 19 .oddProbe)

def delta8TreeF20 : CertTree :=
  .step1 0 32 20 (.split4 1 32 20 (.leaf 2 128 20 .gmCollision) (.step1 2 128 52 (.split2 3 128 52 (.leaf 4 256 52 .oddProbe) (.split2 4 256 180 (.leaf 5 512 180 .oddProbe) (.split2 5 512 436 (.leaf 6 1024 436 .oddProbe) (.step1 6 1024 948 (.split4 7 1024 948 (.step1 8 4096 948 (.leaf 9 4096 948 .oddProbe)) (.step1 8 4096 1972 (.leaf 9 4096 1972 .oddProbe)) (.leaf 8 4096 2996 .oddProbe) (.leaf 8 4096 4020 .oddProbe))))))) (.leaf 2 128 84 .gmCollision) (.leaf 2 128 116 .oddProbe))

def delta8TreeF21 : CertTree :=
  .step1 0 32 21 (.leaf 1 32 21 .oddProbe)

def delta8TreeF22 : CertTree :=
  .step1 0 32 22 (.split4 1 32 22 (.step1 2 128 22 (.split2 3 128 22 (.leaf 4 256 22 .oddProbe) (.split2 4 256 150 (.leaf 5 512 150 .oddProbe) (.split2 5 512 406 (.split2 6 1024 406 (.leaf 7 2048 406 .oddProbe) (.step1 7 2048 1430 (.leaf 8 2048 1430 .oddProbe))) (.leaf 6 1024 918 .oddProbe))))) (.step1 2 128 54 (.split2 3 128 54 (.leaf 4 256 54 .oddProbe) (.split2 4 256 182 (.split2 5 512 182 (.split2 6 1024 182 (.leaf 7 2048 182 .gmCollision) (.step1 7 2048 1206 (.leaf 8 2048 1206 .oddProbe))) (.leaf 6 1024 694 .oddProbe)) (.leaf 5 512 438 .oddProbe)))) (.leaf 2 128 86 .oddProbe) (.leaf 2 128 118 .oddProbe))

def delta8TreeF23 : CertTree :=
  .leaf 0 32 23 .oddProbe

def delta8TreeF24 : CertTree :=
  .leaf 0 32 24 .oddProbe

def delta8TreeF25 : CertTree :=
  .step1 0 32 25 (.leaf 1 32 25 .gmCollision)

def delta8TreeF26 : CertTree :=
  .leaf 0 32 26 .oddProbe

def delta8TreeF27 : CertTree :=
  .leaf 0 32 27 .oddProbe

def delta8TreeF28 : CertTree :=
  .leaf 0 32 28 .oddProbe

def delta8TreeF29 : CertTree :=
  .step1 0 32 29 (.split4 1 32 29 (.step1 2 128 29 (.step1 3 128 29 (.leaf 4 128 29 .gmCollision))) (.step1 2 128 61 (.leaf 3 128 61 .gmCollision)) (.leaf 2 128 93 .oddProbe) (.leaf 2 128 125 .oddProbe))

def delta8TreeF30 : CertTree :=
  .leaf 0 32 30 .oddProbe

def delta8TreeF31 : CertTree :=
  .step1 0 32 31 (.leaf 1 32 31 .gmCollision)

def delta8LeafOkT (stage M r : Nat) (reason : TerminalReason) : Bool :=
  match stage, M, r, reason with
  | 0, 32, 0, .oddProbe => true
  | 0, 32, 1, .oddProbe => true
  | 0, 32, 2, .gmCollision => true
  | 0, 32, 5, .gmCollision => true
  | 0, 32, 9, .gmCollision => true
  | 0, 32, 10, .gmCollision => true
  | 0, 32, 11, .gmCollision => true
  | 0, 32, 12, .gmCollision => true
  | 0, 32, 13, .gmCollision => true
  | 0, 32, 14, .gmCollision => true
  | 0, 32, 18, .gmCollision => true
  | 0, 32, 19, .oddProbe => true
  | 0, 32, 20, .oddProbe => true
  | 0, 32, 21, .gmCollision => true
  | 0, 32, 22, .oddProbe => true
  | 0, 32, 23, .oddProbe => true
  | 0, 32, 24, .oddProbe => true
  | 0, 32, 25, .gmCollision => true
  | 0, 32, 26, .gmCollision => true
  | 0, 32, 27, .gmCollision => true
  | 0, 32, 28, .gmCollision => true
  | 0, 32, 29, .gmCollision => true
  | 0, 32, 30, .gmCollision => true
  | 0, 32, 31, .oddProbe => true
  | 1, 32, 3, .oddProbe => true
  | 1, 32, 6, .oddProbe => true
  | 1, 32, 8, .oddProbe => true
  | 1, 32, 15, .oddProbe => true
  | 1, 32, 17, .oddProbe => true
  | 2, 128, 16, .gmCollision => true
  | 2, 128, 68, .oddProbe => true
  | 2, 128, 71, .oddProbe => true
  | 2, 128, 80, .gmCollision => true
  | 2, 128, 100, .oddProbe => true
  | 2, 128, 103, .oddProbe => true
  | 2, 128, 112, .oddProbe => true
  | 3, 256, 36, .oddProbe => true
  | 3, 256, 39, .oddProbe => true
  | 3, 256, 132, .oddProbe => true
  | 3, 256, 135, .oddProbe => true
  | 4, 256, 4, .gmCollision => true
  | 4, 256, 7, .oddProbe => true
  | 4, 256, 48, .oddProbe => true
  | 4, 256, 167, .oddProbe => true
  | 5, 512, 176, .oddProbe => true
  | 5, 1024, 164, .oddProbe => true
  | 5, 1024, 420, .gmCollision => true
  | 5, 1024, 932, .gmCollision => true
  | 6, 1024, 432, .oddProbe => true
  | 7, 1024, 676, .oddProbe => true
  | 8, 4096, 2992, .oddProbe => true
  | 8, 4096, 4016, .oddProbe => true
  | 9, 4096, 944, .oddProbe => true
  | 9, 4096, 1968, .oddProbe => true
  | _, _, _, _ => false

def delta8TreeT0 : CertTree :=
  .leaf 0 32 0 .oddProbe

def delta8TreeT1 : CertTree :=
  .leaf 0 32 1 .oddProbe

def delta8TreeT2 : CertTree :=
  .leaf 0 32 2 .gmCollision

def delta8TreeT3 : CertTree :=
  .step1 0 32 3 (.leaf 1 32 3 .oddProbe)

def delta8TreeT4 : CertTree :=
  .step1 0 32 4 (.split4 1 32 4 (.split2 2 128 4 (.step1 3 256 4 (.leaf 4 256 4 .gmCollision)) (.leaf 3 256 132 .oddProbe)) (.split2 2 128 36 (.leaf 3 256 36 .oddProbe) (.step1 3 256 164 (.split4 4 256 164 (.leaf 5 1024 164 .oddProbe) (.leaf 5 1024 420 .gmCollision) (.step1 5 1024 676 (.step1 6 1024 676 (.leaf 7 1024 676 .oddProbe))) (.leaf 5 1024 932 .gmCollision)))) (.leaf 2 128 68 .oddProbe) (.leaf 2 128 100 .oddProbe))

def delta8TreeT5 : CertTree :=
  .leaf 0 32 5 .gmCollision

def delta8TreeT6 : CertTree :=
  .step1 0 32 6 (.leaf 1 32 6 .oddProbe)

def delta8TreeT7 : CertTree :=
  .step1 0 32 7 (.split4 1 32 7 (.split2 2 128 7 (.step1 3 256 7 (.leaf 4 256 7 .oddProbe)) (.leaf 3 256 135 .oddProbe)) (.split2 2 128 39 (.leaf 3 256 39 .oddProbe) (.step1 3 256 167 (.leaf 4 256 167 .oddProbe))) (.leaf 2 128 71 .oddProbe) (.leaf 2 128 103 .oddProbe))

def delta8TreeT8 : CertTree :=
  .step1 0 32 8 (.leaf 1 32 8 .oddProbe)

def delta8TreeT9 : CertTree :=
  .leaf 0 32 9 .gmCollision

def delta8TreeT10 : CertTree :=
  .leaf 0 32 10 .gmCollision

def delta8TreeT11 : CertTree :=
  .leaf 0 32 11 .gmCollision

def delta8TreeT12 : CertTree :=
  .leaf 0 32 12 .gmCollision

def delta8TreeT13 : CertTree :=
  .leaf 0 32 13 .gmCollision

def delta8TreeT14 : CertTree :=
  .leaf 0 32 14 .gmCollision

def delta8TreeT15 : CertTree :=
  .step1 0 32 15 (.leaf 1 32 15 .oddProbe)

def delta8TreeT16 : CertTree :=
  .step1 0 32 16 (.split4 1 32 16 (.leaf 2 128 16 .gmCollision) (.step1 2 128 48 (.split2 3 128 48 (.leaf 4 256 48 .oddProbe) (.split2 4 256 176 (.leaf 5 512 176 .oddProbe) (.split2 5 512 432 (.leaf 6 1024 432 .oddProbe) (.step1 6 1024 944 (.split4 7 1024 944 (.step1 8 4096 944 (.leaf 9 4096 944 .oddProbe)) (.step1 8 4096 1968 (.leaf 9 4096 1968 .oddProbe)) (.leaf 8 4096 2992 .oddProbe) (.leaf 8 4096 4016 .oddProbe))))))) (.leaf 2 128 80 .gmCollision) (.leaf 2 128 112 .oddProbe))

def delta8TreeT17 : CertTree :=
  .step1 0 32 17 (.leaf 1 32 17 .oddProbe)

def delta8TreeT18 : CertTree :=
  .leaf 0 32 18 .gmCollision

def delta8TreeT19 : CertTree :=
  .leaf 0 32 19 .oddProbe

def delta8TreeT20 : CertTree :=
  .leaf 0 32 20 .oddProbe

def delta8TreeT21 : CertTree :=
  .leaf 0 32 21 .gmCollision

def delta8TreeT22 : CertTree :=
  .leaf 0 32 22 .oddProbe

def delta8TreeT23 : CertTree :=
  .leaf 0 32 23 .oddProbe

def delta8TreeT24 : CertTree :=
  .leaf 0 32 24 .oddProbe

def delta8TreeT25 : CertTree :=
  .leaf 0 32 25 .gmCollision

def delta8TreeT26 : CertTree :=
  .leaf 0 32 26 .gmCollision

def delta8TreeT27 : CertTree :=
  .leaf 0 32 27 .gmCollision

def delta8TreeT28 : CertTree :=
  .leaf 0 32 28 .gmCollision

def delta8TreeT29 : CertTree :=
  .leaf 0 32 29 .gmCollision

def delta8TreeT30 : CertTree :=
  .leaf 0 32 30 .gmCollision

def delta8TreeT31 : CertTree :=
  .leaf 0 32 31 .oddProbe

/-- Executable validator for a complete initial mod-32 certificate forest. -/
def checkMod32Forest (leafOk : Nat → Nat → Nat → TerminalReason → Bool)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 : CertTree) : Bool :=
  checkCertTree leafOk t0 32 0 &&
  checkCertTree leafOk t1 32 1 &&
  checkCertTree leafOk t2 32 2 &&
  checkCertTree leafOk t3 32 3 &&
  checkCertTree leafOk t4 32 4 &&
  checkCertTree leafOk t5 32 5 &&
  checkCertTree leafOk t6 32 6 &&
  checkCertTree leafOk t7 32 7 &&
  checkCertTree leafOk t8 32 8 &&
  checkCertTree leafOk t9 32 9 &&
  checkCertTree leafOk t10 32 10 &&
  checkCertTree leafOk t11 32 11 &&
  checkCertTree leafOk t12 32 12 &&
  checkCertTree leafOk t13 32 13 &&
  checkCertTree leafOk t14 32 14 &&
  checkCertTree leafOk t15 32 15 &&
  checkCertTree leafOk t16 32 16 &&
  checkCertTree leafOk t17 32 17 &&
  checkCertTree leafOk t18 32 18 &&
  checkCertTree leafOk t19 32 19 &&
  checkCertTree leafOk t20 32 20 &&
  checkCertTree leafOk t21 32 21 &&
  checkCertTree leafOk t22 32 22 &&
  checkCertTree leafOk t23 32 23 &&
  checkCertTree leafOk t24 32 24 &&
  checkCertTree leafOk t25 32 25 &&
  checkCertTree leafOk t26 32 26 &&
  checkCertTree leafOk t27 32 27 &&
  checkCertTree leafOk t28 32 28 &&
  checkCertTree leafOk t29 32 29 &&
  checkCertTree leafOk t30 32 30 &&
  checkCertTree leafOk t31 32 31

/-- **Mod-32 Reusable Slice Certificate-Checking Theorem**:
    The mod-16 `reusable_slice_certificate_sound_mod16` generalized to 32 roots. -/
theorem reusable_slice_certificate_sound_mod32 (Survives : Nat → Prop)
    (leafOk : Nat → Nat → Nat → TerminalReason → Bool)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 : CertTree)
    (hForest : checkMod32Forest leafOk t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 = true)
    (hLeafSound : ∀ s M r reason,
      leafOk s M r reason = true → ∀ q : Nat, ¬ Survives (r + q * M)) :
    ∀ n : Nat, ¬ Survives n := by
  unfold checkMod32Forest at hForest
  have hSplit :
      checkCertTree leafOk t0 32 0 = true ∧
      checkCertTree leafOk t1 32 1 = true ∧
      checkCertTree leafOk t2 32 2 = true ∧
      checkCertTree leafOk t3 32 3 = true ∧
      checkCertTree leafOk t4 32 4 = true ∧
      checkCertTree leafOk t5 32 5 = true ∧
      checkCertTree leafOk t6 32 6 = true ∧
      checkCertTree leafOk t7 32 7 = true ∧
      checkCertTree leafOk t8 32 8 = true ∧
      checkCertTree leafOk t9 32 9 = true ∧
      checkCertTree leafOk t10 32 10 = true ∧
      checkCertTree leafOk t11 32 11 = true ∧
      checkCertTree leafOk t12 32 12 = true ∧
      checkCertTree leafOk t13 32 13 = true ∧
      checkCertTree leafOk t14 32 14 = true ∧
      checkCertTree leafOk t15 32 15 = true ∧
      checkCertTree leafOk t16 32 16 = true ∧
      checkCertTree leafOk t17 32 17 = true ∧
      checkCertTree leafOk t18 32 18 = true ∧
      checkCertTree leafOk t19 32 19 = true ∧
      checkCertTree leafOk t20 32 20 = true ∧
      checkCertTree leafOk t21 32 21 = true ∧
      checkCertTree leafOk t22 32 22 = true ∧
      checkCertTree leafOk t23 32 23 = true ∧
      checkCertTree leafOk t24 32 24 = true ∧
      checkCertTree leafOk t25 32 25 = true ∧
      checkCertTree leafOk t26 32 26 = true ∧
      checkCertTree leafOk t27 32 27 = true ∧
      checkCertTree leafOk t28 32 28 = true ∧
      checkCertTree leafOk t29 32 29 = true ∧
      checkCertTree leafOk t30 32 30 = true ∧
      checkCertTree leafOk t31 32 31 = true := by
    have p31 := bool_and2_eq_true hForest
    have p30 := bool_and2_eq_true p31.1
    have p29 := bool_and2_eq_true p30.1
    have p28 := bool_and2_eq_true p29.1
    have p27 := bool_and2_eq_true p28.1
    have p26 := bool_and2_eq_true p27.1
    have p25 := bool_and2_eq_true p26.1
    have p24 := bool_and2_eq_true p25.1
    have p23 := bool_and2_eq_true p24.1
    have p22 := bool_and2_eq_true p23.1
    have p21 := bool_and2_eq_true p22.1
    have p20 := bool_and2_eq_true p21.1
    have p19 := bool_and2_eq_true p20.1
    have p18 := bool_and2_eq_true p19.1
    have p17 := bool_and2_eq_true p18.1
    have p16 := bool_and2_eq_true p17.1
    have p15 := bool_and2_eq_true p16.1
    have p14 := bool_and2_eq_true p15.1
    have p13 := bool_and2_eq_true p14.1
    have p12 := bool_and2_eq_true p13.1
    have p11 := bool_and2_eq_true p12.1
    have p10 := bool_and2_eq_true p11.1
    have p9 := bool_and2_eq_true p10.1
    have p8 := bool_and2_eq_true p9.1
    have p7 := bool_and2_eq_true p8.1
    have p6 := bool_and2_eq_true p7.1
    have p5 := bool_and2_eq_true p6.1
    have p4 := bool_and2_eq_true p5.1
    have p3 := bool_and2_eq_true p4.1
    have p2 := bool_and2_eq_true p3.1
    have p1 := bool_and2_eq_true p2.1
    exact ⟨p1.1, p1.2, p2.2, p3.2, p4.2, p5.2, p6.2, p7.2, p8.2, p9.2, p10.2, p11.2, p12.2, p13.2, p14.2, p15.2, p16.2, p17.2, p18.2, p19.2, p20.2, p21.2, p22.2, p23.2, p24.2, p25.2, p26.2, p27.2, p28.2, p29.2, p30.2, p31.2⟩
  have c0 := checkCertTree_sound Survives leafOk hLeafSound t0 32 0 hSplit.1
  have c1 := checkCertTree_sound Survives leafOk hLeafSound t1 32 1 hSplit.2.1
  have c2 := checkCertTree_sound Survives leafOk hLeafSound t2 32 2 hSplit.2.2.1
  have c3 := checkCertTree_sound Survives leafOk hLeafSound t3 32 3 hSplit.2.2.2.1
  have c4 := checkCertTree_sound Survives leafOk hLeafSound t4 32 4 hSplit.2.2.2.2.1
  have c5 := checkCertTree_sound Survives leafOk hLeafSound t5 32 5 hSplit.2.2.2.2.2.1
  have c6 := checkCertTree_sound Survives leafOk hLeafSound t6 32 6 hSplit.2.2.2.2.2.2.1
  have c7 := checkCertTree_sound Survives leafOk hLeafSound t7 32 7 hSplit.2.2.2.2.2.2.2.1
  have c8 := checkCertTree_sound Survives leafOk hLeafSound t8 32 8 hSplit.2.2.2.2.2.2.2.2.1
  have c9 := checkCertTree_sound Survives leafOk hLeafSound t9 32 9 hSplit.2.2.2.2.2.2.2.2.2.1
  have c10 := checkCertTree_sound Survives leafOk hLeafSound t10 32 10 hSplit.2.2.2.2.2.2.2.2.2.2.1
  have c11 := checkCertTree_sound Survives leafOk hLeafSound t11 32 11 hSplit.2.2.2.2.2.2.2.2.2.2.2.1
  have c12 := checkCertTree_sound Survives leafOk hLeafSound t12 32 12 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c13 := checkCertTree_sound Survives leafOk hLeafSound t13 32 13 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c14 := checkCertTree_sound Survives leafOk hLeafSound t14 32 14 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c15 := checkCertTree_sound Survives leafOk hLeafSound t15 32 15 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c16 := checkCertTree_sound Survives leafOk hLeafSound t16 32 16 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c17 := checkCertTree_sound Survives leafOk hLeafSound t17 32 17 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c18 := checkCertTree_sound Survives leafOk hLeafSound t18 32 18 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c19 := checkCertTree_sound Survives leafOk hLeafSound t19 32 19 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c20 := checkCertTree_sound Survives leafOk hLeafSound t20 32 20 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c21 := checkCertTree_sound Survives leafOk hLeafSound t21 32 21 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c22 := checkCertTree_sound Survives leafOk hLeafSound t22 32 22 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c23 := checkCertTree_sound Survives leafOk hLeafSound t23 32 23 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c24 := checkCertTree_sound Survives leafOk hLeafSound t24 32 24 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c25 := checkCertTree_sound Survives leafOk hLeafSound t25 32 25 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c26 := checkCertTree_sound Survives leafOk hLeafSound t26 32 26 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c27 := checkCertTree_sound Survives leafOk hLeafSound t27 32 27 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c28 := checkCertTree_sound Survives leafOk hLeafSound t28 32 28 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c29 := checkCertTree_sound Survives leafOk hLeafSound t29 32 29 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c30 := checkCertTree_sound Survives leafOk hLeafSound t30 32 30 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c31 := checkCertTree_sound Survives leafOk hLeafSound t31 32 31 hSplit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro n
  rcases (by omega : n % 32 = 0 ∨ n % 32 = 1 ∨ n % 32 = 2 ∨ n % 32 = 3 ∨ n % 32 = 4 ∨ n % 32 = 5 ∨ n % 32 = 6 ∨ n % 32 = 7 ∨ n % 32 = 8 ∨ n % 32 = 9 ∨ n % 32 = 10 ∨ n % 32 = 11 ∨ n % 32 = 12 ∨ n % 32 = 13 ∨ n % 32 = 14 ∨ n % 32 = 15 ∨ n % 32 = 16 ∨ n % 32 = 17 ∨ n % 32 = 18 ∨ n % 32 = 19 ∨ n % 32 = 20 ∨ n % 32 = 21 ∨ n % 32 = 22 ∨ n % 32 = 23 ∨ n % 32 = 24 ∨ n % 32 = 25 ∨ n % 32 = 26 ∨ n % 32 = 27 ∨ n % 32 = 28 ∨ n % 32 = 29 ∨ n % 32 = 30 ∨ n % 32 = 31) with
    r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15 | r16 | r17 | r18 | r19 | r20 | r21 | r22 | r23 | r24 | r25 | r26 | r27 | r28 | r29 | r30 | r31
  · have hEq : n = 0 + (n / 32) * 32 := by omega
    rw [hEq]; exact c0 (n / 32)
  · have hEq : n = 1 + (n / 32) * 32 := by omega
    rw [hEq]; exact c1 (n / 32)
  · have hEq : n = 2 + (n / 32) * 32 := by omega
    rw [hEq]; exact c2 (n / 32)
  · have hEq : n = 3 + (n / 32) * 32 := by omega
    rw [hEq]; exact c3 (n / 32)
  · have hEq : n = 4 + (n / 32) * 32 := by omega
    rw [hEq]; exact c4 (n / 32)
  · have hEq : n = 5 + (n / 32) * 32 := by omega
    rw [hEq]; exact c5 (n / 32)
  · have hEq : n = 6 + (n / 32) * 32 := by omega
    rw [hEq]; exact c6 (n / 32)
  · have hEq : n = 7 + (n / 32) * 32 := by omega
    rw [hEq]; exact c7 (n / 32)
  · have hEq : n = 8 + (n / 32) * 32 := by omega
    rw [hEq]; exact c8 (n / 32)
  · have hEq : n = 9 + (n / 32) * 32 := by omega
    rw [hEq]; exact c9 (n / 32)
  · have hEq : n = 10 + (n / 32) * 32 := by omega
    rw [hEq]; exact c10 (n / 32)
  · have hEq : n = 11 + (n / 32) * 32 := by omega
    rw [hEq]; exact c11 (n / 32)
  · have hEq : n = 12 + (n / 32) * 32 := by omega
    rw [hEq]; exact c12 (n / 32)
  · have hEq : n = 13 + (n / 32) * 32 := by omega
    rw [hEq]; exact c13 (n / 32)
  · have hEq : n = 14 + (n / 32) * 32 := by omega
    rw [hEq]; exact c14 (n / 32)
  · have hEq : n = 15 + (n / 32) * 32 := by omega
    rw [hEq]; exact c15 (n / 32)
  · have hEq : n = 16 + (n / 32) * 32 := by omega
    rw [hEq]; exact c16 (n / 32)
  · have hEq : n = 17 + (n / 32) * 32 := by omega
    rw [hEq]; exact c17 (n / 32)
  · have hEq : n = 18 + (n / 32) * 32 := by omega
    rw [hEq]; exact c18 (n / 32)
  · have hEq : n = 19 + (n / 32) * 32 := by omega
    rw [hEq]; exact c19 (n / 32)
  · have hEq : n = 20 + (n / 32) * 32 := by omega
    rw [hEq]; exact c20 (n / 32)
  · have hEq : n = 21 + (n / 32) * 32 := by omega
    rw [hEq]; exact c21 (n / 32)
  · have hEq : n = 22 + (n / 32) * 32 := by omega
    rw [hEq]; exact c22 (n / 32)
  · have hEq : n = 23 + (n / 32) * 32 := by omega
    rw [hEq]; exact c23 (n / 32)
  · have hEq : n = 24 + (n / 32) * 32 := by omega
    rw [hEq]; exact c24 (n / 32)
  · have hEq : n = 25 + (n / 32) * 32 := by omega
    rw [hEq]; exact c25 (n / 32)
  · have hEq : n = 26 + (n / 32) * 32 := by omega
    rw [hEq]; exact c26 (n / 32)
  · have hEq : n = 27 + (n / 32) * 32 := by omega
    rw [hEq]; exact c27 (n / 32)
  · have hEq : n = 28 + (n / 32) * 32 := by omega
    rw [hEq]; exact c28 (n / 32)
  · have hEq : n = 29 + (n / 32) * 32 := by omega
    rw [hEq]; exact c29 (n / 32)
  · have hEq : n = 30 + (n / 32) * 32 := by omega
    rw [hEq]; exact c30 (n / 32)
  · have hEq : n = 31 + (n / 32) * 32 := by omega
    rw [hEq]; exact c31 (n / 32)

theorem delta8_forestF_node_count_eq_138 :
    treeNodeCount delta8TreeF0 +
    treeNodeCount delta8TreeF1 +
    treeNodeCount delta8TreeF2 +
    treeNodeCount delta8TreeF3 +
    treeNodeCount delta8TreeF4 +
    treeNodeCount delta8TreeF5 +
    treeNodeCount delta8TreeF6 +
    treeNodeCount delta8TreeF7 +
    treeNodeCount delta8TreeF8 +
    treeNodeCount delta8TreeF9 +
    treeNodeCount delta8TreeF10 +
    treeNodeCount delta8TreeF11 +
    treeNodeCount delta8TreeF12 +
    treeNodeCount delta8TreeF13 +
    treeNodeCount delta8TreeF14 +
    treeNodeCount delta8TreeF15 +
    treeNodeCount delta8TreeF16 +
    treeNodeCount delta8TreeF17 +
    treeNodeCount delta8TreeF18 +
    treeNodeCount delta8TreeF19 +
    treeNodeCount delta8TreeF20 +
    treeNodeCount delta8TreeF21 +
    treeNodeCount delta8TreeF22 +
    treeNodeCount delta8TreeF23 +
    treeNodeCount delta8TreeF24 +
    treeNodeCount delta8TreeF25 +
    treeNodeCount delta8TreeF26 +
    treeNodeCount delta8TreeF27 +
    treeNodeCount delta8TreeF28 +
    treeNodeCount delta8TreeF29 +
    treeNodeCount delta8TreeF30 +
    treeNodeCount delta8TreeF31 = 138 := rfl

theorem delta8_forestF_valid :
    checkMod32Forest delta8LeafOkF
      delta8TreeF0 delta8TreeF1 delta8TreeF2 delta8TreeF3
      delta8TreeF4 delta8TreeF5 delta8TreeF6 delta8TreeF7
      delta8TreeF8 delta8TreeF9 delta8TreeF10 delta8TreeF11
      delta8TreeF12 delta8TreeF13 delta8TreeF14 delta8TreeF15
      delta8TreeF16 delta8TreeF17 delta8TreeF18 delta8TreeF19
      delta8TreeF20 delta8TreeF21 delta8TreeF22 delta8TreeF23
      delta8TreeF24 delta8TreeF25 delta8TreeF26 delta8TreeF27
      delta8TreeF28 delta8TreeF29 delta8TreeF30 delta8TreeF31 = true := by
  decide

theorem delta8_forestT_node_count_eq_84 :
    treeNodeCount delta8TreeT0 +
    treeNodeCount delta8TreeT1 +
    treeNodeCount delta8TreeT2 +
    treeNodeCount delta8TreeT3 +
    treeNodeCount delta8TreeT4 +
    treeNodeCount delta8TreeT5 +
    treeNodeCount delta8TreeT6 +
    treeNodeCount delta8TreeT7 +
    treeNodeCount delta8TreeT8 +
    treeNodeCount delta8TreeT9 +
    treeNodeCount delta8TreeT10 +
    treeNodeCount delta8TreeT11 +
    treeNodeCount delta8TreeT12 +
    treeNodeCount delta8TreeT13 +
    treeNodeCount delta8TreeT14 +
    treeNodeCount delta8TreeT15 +
    treeNodeCount delta8TreeT16 +
    treeNodeCount delta8TreeT17 +
    treeNodeCount delta8TreeT18 +
    treeNodeCount delta8TreeT19 +
    treeNodeCount delta8TreeT20 +
    treeNodeCount delta8TreeT21 +
    treeNodeCount delta8TreeT22 +
    treeNodeCount delta8TreeT23 +
    treeNodeCount delta8TreeT24 +
    treeNodeCount delta8TreeT25 +
    treeNodeCount delta8TreeT26 +
    treeNodeCount delta8TreeT27 +
    treeNodeCount delta8TreeT28 +
    treeNodeCount delta8TreeT29 +
    treeNodeCount delta8TreeT30 +
    treeNodeCount delta8TreeT31 = 84 := rfl

theorem delta8_forestT_valid :
    checkMod32Forest delta8LeafOkT
      delta8TreeT0 delta8TreeT1 delta8TreeT2 delta8TreeT3
      delta8TreeT4 delta8TreeT5 delta8TreeT6 delta8TreeT7
      delta8TreeT8 delta8TreeT9 delta8TreeT10 delta8TreeT11
      delta8TreeT12 delta8TreeT13 delta8TreeT14 delta8TreeT15
      delta8TreeT16 delta8TreeT17 delta8TreeT18 delta8TreeT19
      delta8TreeT20 delta8TreeT21 delta8TreeT22 delta8TreeT23
      delta8TreeT24 delta8TreeT25 delta8TreeT26 delta8TreeT27
      delta8TreeT28 delta8TreeT29 delta8TreeT30 delta8TreeT31 = true := by
  decide

theorem delta8_forests_node_count_total :
    (treeNodeCount delta8TreeF0 +
    treeNodeCount delta8TreeF1 +
    treeNodeCount delta8TreeF2 +
    treeNodeCount delta8TreeF3 +
    treeNodeCount delta8TreeF4 +
    treeNodeCount delta8TreeF5 +
    treeNodeCount delta8TreeF6 +
    treeNodeCount delta8TreeF7 +
    treeNodeCount delta8TreeF8 +
    treeNodeCount delta8TreeF9 +
    treeNodeCount delta8TreeF10 +
    treeNodeCount delta8TreeF11 +
    treeNodeCount delta8TreeF12 +
    treeNodeCount delta8TreeF13 +
    treeNodeCount delta8TreeF14 +
    treeNodeCount delta8TreeF15 +
    treeNodeCount delta8TreeF16 +
    treeNodeCount delta8TreeF17 +
    treeNodeCount delta8TreeF18 +
    treeNodeCount delta8TreeF19 +
    treeNodeCount delta8TreeF20 +
    treeNodeCount delta8TreeF21 +
    treeNodeCount delta8TreeF22 +
    treeNodeCount delta8TreeF23 +
    treeNodeCount delta8TreeF24 +
    treeNodeCount delta8TreeF25 +
    treeNodeCount delta8TreeF26 +
    treeNodeCount delta8TreeF27 +
    treeNodeCount delta8TreeF28 +
    treeNodeCount delta8TreeF29 +
    treeNodeCount delta8TreeF30 +
    treeNodeCount delta8TreeF31) +
    (treeNodeCount delta8TreeT0 +
    treeNodeCount delta8TreeT1 +
    treeNodeCount delta8TreeT2 +
    treeNodeCount delta8TreeT3 +
    treeNodeCount delta8TreeT4 +
    treeNodeCount delta8TreeT5 +
    treeNodeCount delta8TreeT6 +
    treeNodeCount delta8TreeT7 +
    treeNodeCount delta8TreeT8 +
    treeNodeCount delta8TreeT9 +
    treeNodeCount delta8TreeT10 +
    treeNodeCount delta8TreeT11 +
    treeNodeCount delta8TreeT12 +
    treeNodeCount delta8TreeT13 +
    treeNodeCount delta8TreeT14 +
    treeNodeCount delta8TreeT15 +
    treeNodeCount delta8TreeT16 +
    treeNodeCount delta8TreeT17 +
    treeNodeCount delta8TreeT18 +
    treeNodeCount delta8TreeT19 +
    treeNodeCount delta8TreeT20 +
    treeNodeCount delta8TreeT21 +
    treeNodeCount delta8TreeT22 +
    treeNodeCount delta8TreeT23 +
    treeNodeCount delta8TreeT24 +
    treeNodeCount delta8TreeT25 +
    treeNodeCount delta8TreeT26 +
    treeNodeCount delta8TreeT27 +
    treeNodeCount delta8TreeT28 +
    treeNodeCount delta8TreeT29 +
    treeNodeCount delta8TreeT30 +
    treeNodeCount delta8TreeT31) = 222 := rfl

#print axioms ValidPeriodicCol.eval_at_progression8
#print axioms reusable_slice_certificate_sound_mod32
#print axioms initD8Full_valid
#print axioms checkLeafSemD8_sound

-- Per-leaf diagnostics (scratch debug only; not part of the certificate).
def dbgRun8 (M r : Nat) : Nat → Nat → StageState → String
  | 0, _, _ => "run-ok"
  | rem + 1, k, st =>
      match advanceStageStatePair8 k M r st with
      | some st' => dbgRun8 M r rem (k + 1) st'
      | none =>
          let dBase := 2 * r + 8 + k
          let sEvenFalse := stepPair (8 + 2 * k) false st.1
          let bNext := !(evalPairCol1 (8 + 2 * k) sEvenFalse dBase)
          s!"ADV_FAIL k={k} base={decide (8 + 2 * k ≤ dBase)} div={((2 * M) % sEvenFalse.1 == 0)} gmBlock={st.2 && bNext} st2={st.2} bNext={bNext} per={sEvenFalse.1} dBase={dBase} colEven={8 + 2 * k}"

def dbgTerm8 (s M r : Nat) (reason : TerminalReason) (st : StageState) : String :=
  let dBase := 2 * r + 8 + s
  let sEvenFalse := stepPair (8 + 2 * s) false st.1
  let bNext := !(evalPairCol1 (8 + 2 * s) sEvenFalse dBase)
  match reason with
  | .gmCollision =>
      s!"GM base={decide (8 + 2 * s ≤ dBase)} div={((2 * M) % sEvenFalse.1 == 0)} st2={st.2} bNext={bNext} per={sEvenFalse.1} dBase={dBase}"
  | .oddProbe =>
      let sOdd := stepPair (9 + 2 * s) false (flipPairCol1 bNext sEvenFalse)
      s!"ODD baseE={decide (8 + 2 * s ≤ dBase)} baseO={decide (9 + 2 * s ≤ dBase)} divE={((2 * M) % sEvenFalse.1 == 0)} divO={((2 * M) % sOdd.1 == 0)} evalOdd={evalPairCol1 (9 + 2 * s) sOdd dBase} perE={sEvenFalse.1} perO={sOdd.1} dBase={dBase}"

def dbgLeaf8 (b : Bool) (s M r : Nat) (reason : TerminalReason) : String :=
  if checkLeafSemD8 b s M r reason then s!"OK b={b} s={s} M={M} r={r} {repr reason}"
  else match runStagesToLeaf8 M r s 0 (initD8Full b) with
    | none => s!"FAIL b={b} s={s} M={M} r={r} {repr reason} " ++ dbgRun8 M r s 0 (initD8Full b)
    | some st => s!"FAIL b={b} s={s} M={M} r={r} {repr reason} " ++ dbgTerm8 s M r reason st

def dbgAll8 : List String := [
  dbgLeaf8 false 0 32 0 .oddProbe,
  dbgLeaf8 false 0 32 3 .oddProbe,
  dbgLeaf8 false 0 32 4 .oddProbe,
  dbgLeaf8 false 0 32 5 .oddProbe,
  dbgLeaf8 false 0 32 6 .oddProbe,
  dbgLeaf8 false 0 32 9 .oddProbe,
  dbgLeaf8 false 0 32 13 .oddProbe,
  dbgLeaf8 false 0 32 15 .oddProbe,
  dbgLeaf8 false 0 32 17 .oddProbe,
  dbgLeaf8 false 0 32 18 .oddProbe,
  dbgLeaf8 false 0 32 23 .oddProbe,
  dbgLeaf8 false 0 32 24 .oddProbe,
  dbgLeaf8 false 0 32 26 .oddProbe,
  dbgLeaf8 false 0 32 27 .oddProbe,
  dbgLeaf8 false 0 32 28 .oddProbe,
  dbgLeaf8 false 0 32 30 .oddProbe,
  dbgLeaf8 false 1 32 2 .oddProbe,
  dbgLeaf8 false 1 32 7 .oddProbe,
  dbgLeaf8 false 1 32 10 .oddProbe,
  dbgLeaf8 false 1 32 12 .oddProbe,
  dbgLeaf8 false 1 32 14 .oddProbe,
  dbgLeaf8 false 1 32 16 .gmCollision,
  dbgLeaf8 false 1 32 19 .oddProbe,
  dbgLeaf8 false 1 32 21 .oddProbe,
  dbgLeaf8 false 1 32 25 .gmCollision,
  dbgLeaf8 false 1 32 31 .gmCollision,
  dbgLeaf8 false 2 128 1 .oddProbe,
  dbgLeaf8 false 2 128 20 .gmCollision,
  dbgLeaf8 false 2 128 33 .oddProbe,
  dbgLeaf8 false 2 128 72 .oddProbe,
  dbgLeaf8 false 2 128 75 .oddProbe,
  dbgLeaf8 false 2 128 84 .gmCollision,
  dbgLeaf8 false 2 128 86 .oddProbe,
  dbgLeaf8 false 2 128 93 .oddProbe,
  dbgLeaf8 false 2 128 104 .oddProbe,
  dbgLeaf8 false 2 128 107 .oddProbe,
  dbgLeaf8 false 2 128 116 .oddProbe,
  dbgLeaf8 false 2 128 118 .oddProbe,
  dbgLeaf8 false 2 128 125 .oddProbe,
  dbgLeaf8 false 3 128 61 .gmCollision,
  dbgLeaf8 false 3 128 97 .gmCollision,
  dbgLeaf8 false 3 256 40 .oddProbe,
  dbgLeaf8 false 3 256 43 .oddProbe,
  dbgLeaf8 false 3 256 136 .oddProbe,
  dbgLeaf8 false 3 256 139 .oddProbe,
  dbgLeaf8 false 4 128 29 .gmCollision,
  dbgLeaf8 false 4 128 65 .gmCollision,
  dbgLeaf8 false 4 256 8 .gmCollision,
  dbgLeaf8 false 4 256 11 .oddProbe,
  dbgLeaf8 false 4 256 22 .oddProbe,
  dbgLeaf8 false 4 256 52 .oddProbe,
  dbgLeaf8 false 4 256 54 .oddProbe,
  dbgLeaf8 false 5 512 150 .oddProbe,
  dbgLeaf8 false 5 512 180 .oddProbe,
  dbgLeaf8 false 5 512 438 .oddProbe,
  dbgLeaf8 false 5 1024 168 .oddProbe,
  dbgLeaf8 false 5 1024 171 .oddProbe,
  dbgLeaf8 false 5 1024 424 .oddProbe,
  dbgLeaf8 false 5 1024 427 .gmCollision,
  dbgLeaf8 false 5 1024 939 .gmCollision,
  dbgLeaf8 false 6 1024 436 .oddProbe,
  dbgLeaf8 false 6 1024 694 .oddProbe,
  dbgLeaf8 false 6 1024 918 .oddProbe,
  dbgLeaf8 false 6 1024 936 .gmCollision,
  dbgLeaf8 false 6 2048 1707 .oddProbe,
  dbgLeaf8 false 7 1024 680 .oddProbe,
  dbgLeaf8 false 7 2048 182 .gmCollision,
  dbgLeaf8 false 7 2048 406 .oddProbe,
  dbgLeaf8 false 7 2048 683 .oddProbe,
  dbgLeaf8 false 8 2048 1206 .oddProbe,
  dbgLeaf8 false 8 2048 1430 .oddProbe,
  dbgLeaf8 false 8 4096 2996 .oddProbe,
  dbgLeaf8 false 8 4096 4020 .oddProbe,
  dbgLeaf8 false 9 4096 948 .oddProbe,
  dbgLeaf8 false 9 4096 1972 .oddProbe,
  dbgLeaf8 true 0 32 0 .oddProbe,
  dbgLeaf8 true 0 32 1 .oddProbe,
  dbgLeaf8 true 0 32 2 .gmCollision,
  dbgLeaf8 true 0 32 5 .gmCollision,
  dbgLeaf8 true 0 32 9 .gmCollision,
  dbgLeaf8 true 0 32 10 .gmCollision,
  dbgLeaf8 true 0 32 11 .gmCollision,
  dbgLeaf8 true 0 32 12 .gmCollision,
  dbgLeaf8 true 0 32 13 .gmCollision,
  dbgLeaf8 true 0 32 14 .gmCollision,
  dbgLeaf8 true 0 32 18 .gmCollision,
  dbgLeaf8 true 0 32 19 .oddProbe,
  dbgLeaf8 true 0 32 20 .oddProbe,
  dbgLeaf8 true 0 32 21 .gmCollision,
  dbgLeaf8 true 0 32 22 .oddProbe,
  dbgLeaf8 true 0 32 23 .oddProbe,
  dbgLeaf8 true 0 32 24 .oddProbe,
  dbgLeaf8 true 0 32 25 .gmCollision,
  dbgLeaf8 true 0 32 26 .gmCollision,
  dbgLeaf8 true 0 32 27 .gmCollision,
  dbgLeaf8 true 0 32 28 .gmCollision,
  dbgLeaf8 true 0 32 29 .gmCollision,
  dbgLeaf8 true 0 32 30 .gmCollision,
  dbgLeaf8 true 0 32 31 .oddProbe,
  dbgLeaf8 true 1 32 3 .oddProbe,
  dbgLeaf8 true 1 32 6 .oddProbe,
  dbgLeaf8 true 1 32 8 .oddProbe,
  dbgLeaf8 true 1 32 15 .oddProbe,
  dbgLeaf8 true 1 32 17 .oddProbe,
  dbgLeaf8 true 2 128 16 .gmCollision,
  dbgLeaf8 true 2 128 68 .oddProbe,
  dbgLeaf8 true 2 128 71 .oddProbe,
  dbgLeaf8 true 2 128 80 .gmCollision,
  dbgLeaf8 true 2 128 100 .oddProbe,
  dbgLeaf8 true 2 128 103 .oddProbe,
  dbgLeaf8 true 2 128 112 .oddProbe,
  dbgLeaf8 true 3 256 36 .oddProbe,
  dbgLeaf8 true 3 256 39 .oddProbe,
  dbgLeaf8 true 3 256 132 .oddProbe,
  dbgLeaf8 true 3 256 135 .oddProbe,
  dbgLeaf8 true 4 256 4 .gmCollision,
  dbgLeaf8 true 4 256 7 .oddProbe,
  dbgLeaf8 true 4 256 48 .oddProbe,
  dbgLeaf8 true 4 256 167 .oddProbe,
  dbgLeaf8 true 5 512 176 .oddProbe,
  dbgLeaf8 true 5 1024 164 .oddProbe,
  dbgLeaf8 true 5 1024 420 .gmCollision,
  dbgLeaf8 true 5 1024 932 .gmCollision,
  dbgLeaf8 true 6 1024 432 .oddProbe,
  dbgLeaf8 true 7 1024 676 .oddProbe,
  dbgLeaf8 true 8 4096 2992 .oddProbe,
  dbgLeaf8 true 8 4096 4016 .oddProbe,
  dbgLeaf8 true 9 4096 944 .oddProbe,
  dbgLeaf8 true 9 4096 1968 .oddProbe
]

#eval dbgAll8.forM IO.println

end WolframRule30CertificateSoundness
