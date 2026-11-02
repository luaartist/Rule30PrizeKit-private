/-!
# Rule 30 `Δ = 11` Slice Certificate Checker (`M = 2 * n + 11`, 1,367 Rows, 5 Golden-Mean Branches)
Pure Lean 4 Core Prelude (`leanprover/lean4:v4.35.0`, Zero External Dependencies, Zero Custom Axioms, Zero `sorry`, Zero `native_decide`).
-/

namespace WolframRule30CertificateSoundnessD11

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


theorem bool_and4_eq_true (a b c d : Bool) (h : (a && b && c && d) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem bool_eq_false_of_beq (b : Bool) (h : (b == false) = true) : b = false := by
  revert h
  cases b <;> decide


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


/-- Sub-diagonal `j` at boundary `M` and stage `s` (`reconLeft a (M + s) (s + j)`). -/
def subDiag (a : Nat → Bool) (M j s : Nat) : Bool :=
  reconLeft a (M + s) (s + j)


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


theorem mul_div_exact_of_mod_eq_zero {a b : Nat} (h : a % b = 0) :
    (a / b) * b = a := by
  have h1 := Nat.div_add_mod a b
  have h2 : b * (a / b) = (a / b) * b := Nat.mul_comm _ _
  omega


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


theorem bool_and2_eq_true {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  revert h
  cases a <;> cases b <;> decide

theorem bool_and3_eq_true {a b c : Bool} (h : (a && b && c) = true) :
    a = true ∧ b = true ∧ c = true := by
  revert h
  cases a <;> cases b <;> cases c <;> decide


set_option maxRecDepth 200000
set_option maxHeartbeats 0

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


-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §10. `Δ = 11` Port: Five-Branch Initialization (`10000`..`10101`), Stage Machine, Mod-64 Forest
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

structure Delta11CandidateSurvivesFor (a : Nat → Bool) (n : Nat) : Prop where
  hBranchA : 2 ≤ n
  hLeadZero : ∀ i < n, a i = false
  hFirstOne : a n = true
  hSecondZero : a (n + 1) = false
  hGoldenMean : ∀ i : Nat, (a i && a (i + 1)) = false
  hBoundary : ∀ s : Nat,
    subDiag a (2 * n + 11) 0 s = true ∧
    subDiag a (2 * n + 11) 1 s = true

def Delta11SliceSurvives (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta11CandidateSurvivesFor a n

def Delta11SliceSurvivesBranch (b3 b4 b5 : Bool) (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta11CandidateSurvivesFor a n ∧
    relCarrier a n 3 = b3 ∧ relCarrier a n 4 = b4 ∧ relCarrier a n 5 = b5

theorem Delta11CandidateSurvivesFor.relCarrier_one {a : Nat → Bool} {n : Nat}
    (hSurv : Delta11CandidateSurvivesFor a n) :
    relCarrier a n 1 = true :=
  hSurv.hFirstOne

theorem Delta11CandidateSurvivesFor.relCarrier_two {a : Nat → Bool} {n : Nat}
    (hSurv : Delta11CandidateSurvivesFor a n) :
    relCarrier a n 2 = false :=
  hSurv.hSecondZero

theorem Delta11CandidateSurvivesFor.relCarrier_gm34 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta11CandidateSurvivesFor a n) :
    (relCarrier a n 3 && relCarrier a n 4) = false := by
  dsimp [relCarrier]
  have hIdx : n + 3 = (n + 2) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + 2)

theorem Delta11CandidateSurvivesFor.relCarrier_gm45 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta11CandidateSurvivesFor a n) :
    (relCarrier a n 4 && relCarrier a n 5) = false := by
  dsimp [relCarrier]
  have hIdx : n + 4 = (n + 3) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + 3)

theorem Delta11CandidateSurvivesFor.relCarrier_gm11 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta11CandidateSurvivesFor a n) (s : Nat) :
    (relCarrier a n (5 + s) && relCarrier a n (6 + s)) = false := by
  have h1 : 5 + s = (s + 4) + 1 := by omega
  have h2 : 6 + s = (s + 5) + 1 := by omega
  rw [h1, h2]
  dsimp [relCarrier]
  have hIdx : n + (s + 5) = (n + (s + 4)) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + (s + 4))

theorem Delta11CandidateSurvivesFor.rawWave_odd_probe11 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta11CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (11 + 2 * s) (2 * n + 11 + s) = true := by
  have h1 := (hSurv.hBoundary s).1
  unfold subDiag at h1
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (11 + 2 * s) (2 * n + 11 + s) (s + 0) (by omega)] at h1
  exact h1

theorem Delta11CandidateSurvivesFor.rawWave_even_probe11 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta11CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (12 + 2 * s) (2 * n + 11 + s) = true := by
  have h2 := (hSurv.hBoundary s).2
  unfold subDiag at h2
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (12 + 2 * s) (2 * n + 11 + s) (s + 1) (by omega)] at h2
  exact h2

theorem Delta11CandidateSurvivesFor.even_probe_forces_bit11 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta11CandidateSurvivesFor a n) (s : Nat) :
    relCarrier a n (6 + s) =
      !(rawWave (zeroTop (relCarrier a n) (6 + s)) (12 + 2 * s) (2 * n + 11 + s)) := by
  have hEven := hSurv.rawWave_even_probe11 s
  have hCol : 12 + 2 * s = 2 * (6 + s) := by omega
  rw [hCol] at hEven ⊢
  have hXor := rawWave_even_col_top_bit_xor (relCarrier a n) (6 + s) (by omega) (2 * n + 11 + s) (by omega)
  rw [hXor] at hEven
  revert hEven
  cases relCarrier a n (6 + s) <;>
  cases rawWave (zeroTop (relCarrier a n) (6 + s)) (2 * (6 + s)) (2 * n + 11 + s) <;>
  decide

theorem ValidPeriodicCol.eval_at_progression11 {v : Nat → Bool} {delta p : Nat}
    {trans : List Bool} {per : PTree}
    (hValid : ValidPeriodicCol v delta p trans per)
    (s r M q : Nat)
    (hBase : delta ≤ 2 * r + 11 + s)
    (hDiv : (2 * M) % p = 0) :
    rawWave v delta (2 * (r + q * M) + 11 + s) = evalPeriodicCol delta p trans per (2 * r + 11 + s) := by
  have hMul : 2 * (r + q * M) = 2 * r + q * (2 * M) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc]
  have hSplit : 2 * (r + q * M) + 11 + s = (2 * r + 11 + s) + (q * ((2 * M) / p)) * p := by
    have hExact : ((2 * M) / p) * p = 2 * M := mul_div_exact_of_mod_eq_zero hDiv
    calc
      2 * (r + q * M) + 11 + s = (2 * r + 11 + s) + q * (2 * M) := by omega
      _ = (2 * r + 11 + s) + q * (((2 * M) / p) * p) := by rw [hExact]
      _ = (2 * r + 11 + s) + (q * ((2 * M) / p)) * p := by rw [Nat.mul_assoc]
  rw [hSplit, hValid.periodic_mul (2 * r + 11 + s) hBase (q * ((2 * M) / p)),
      evalPeriodicCol_eq_rawWave hValid (2 * r + 11 + s)]

/-- Executable validator for a complete initial mod-64 certificate forest. -/
def checkMod64Forest (leafOk : Nat → Nat → Nat → TerminalReason → Bool)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50 t51 t52 t53 t54 t55 t56 t57 t58 t59 t60 t61 t62 t63 : CertTree) : Bool :=
  checkCertTree leafOk t0 64 0 &&
  checkCertTree leafOk t1 64 1 &&
  checkCertTree leafOk t2 64 2 &&
  checkCertTree leafOk t3 64 3 &&
  checkCertTree leafOk t4 64 4 &&
  checkCertTree leafOk t5 64 5 &&
  checkCertTree leafOk t6 64 6 &&
  checkCertTree leafOk t7 64 7 &&
  checkCertTree leafOk t8 64 8 &&
  checkCertTree leafOk t9 64 9 &&
  checkCertTree leafOk t10 64 10 &&
  checkCertTree leafOk t11 64 11 &&
  checkCertTree leafOk t12 64 12 &&
  checkCertTree leafOk t13 64 13 &&
  checkCertTree leafOk t14 64 14 &&
  checkCertTree leafOk t15 64 15 &&
  checkCertTree leafOk t16 64 16 &&
  checkCertTree leafOk t17 64 17 &&
  checkCertTree leafOk t18 64 18 &&
  checkCertTree leafOk t19 64 19 &&
  checkCertTree leafOk t20 64 20 &&
  checkCertTree leafOk t21 64 21 &&
  checkCertTree leafOk t22 64 22 &&
  checkCertTree leafOk t23 64 23 &&
  checkCertTree leafOk t24 64 24 &&
  checkCertTree leafOk t25 64 25 &&
  checkCertTree leafOk t26 64 26 &&
  checkCertTree leafOk t27 64 27 &&
  checkCertTree leafOk t28 64 28 &&
  checkCertTree leafOk t29 64 29 &&
  checkCertTree leafOk t30 64 30 &&
  checkCertTree leafOk t31 64 31 &&
  checkCertTree leafOk t32 64 32 &&
  checkCertTree leafOk t33 64 33 &&
  checkCertTree leafOk t34 64 34 &&
  checkCertTree leafOk t35 64 35 &&
  checkCertTree leafOk t36 64 36 &&
  checkCertTree leafOk t37 64 37 &&
  checkCertTree leafOk t38 64 38 &&
  checkCertTree leafOk t39 64 39 &&
  checkCertTree leafOk t40 64 40 &&
  checkCertTree leafOk t41 64 41 &&
  checkCertTree leafOk t42 64 42 &&
  checkCertTree leafOk t43 64 43 &&
  checkCertTree leafOk t44 64 44 &&
  checkCertTree leafOk t45 64 45 &&
  checkCertTree leafOk t46 64 46 &&
  checkCertTree leafOk t47 64 47 &&
  checkCertTree leafOk t48 64 48 &&
  checkCertTree leafOk t49 64 49 &&
  checkCertTree leafOk t50 64 50 &&
  checkCertTree leafOk t51 64 51 &&
  checkCertTree leafOk t52 64 52 &&
  checkCertTree leafOk t53 64 53 &&
  checkCertTree leafOk t54 64 54 &&
  checkCertTree leafOk t55 64 55 &&
  checkCertTree leafOk t56 64 56 &&
  checkCertTree leafOk t57 64 57 &&
  checkCertTree leafOk t58 64 58 &&
  checkCertTree leafOk t59 64 59 &&
  checkCertTree leafOk t60 64 60 &&
  checkCertTree leafOk t61 64 61 &&
  checkCertTree leafOk t62 64 62 &&
  checkCertTree leafOk t63 64 63

/-- **Mod-64 Reusable Slice Certificate-Checking Theorem**:
    Generalized to 64 roots (`0 .. 63 mod 64`). -/
theorem reusable_slice_certificate_sound_mod64 (Survives : Nat → Prop)
    (leafOk : Nat → Nat → Nat → TerminalReason → Bool)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50 t51 t52 t53 t54 t55 t56 t57 t58 t59 t60 t61 t62 t63 : CertTree)
    (hForest : checkMod64Forest leafOk t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50 t51 t52 t53 t54 t55 t56 t57 t58 t59 t60 t61 t62 t63 = true)
    (hLeafSound : ∀ s M r reason,
      leafOk s M r reason = true → ∀ q : Nat, ¬ Survives (r + q * M)) :
    ∀ n : Nat, ¬ Survives n := by
  unfold checkMod64Forest at hForest
  have p63 := bool_and2_eq_true hForest
  have p62 := bool_and2_eq_true p63.1
  have p61 := bool_and2_eq_true p62.1
  have p60 := bool_and2_eq_true p61.1
  have p59 := bool_and2_eq_true p60.1
  have p58 := bool_and2_eq_true p59.1
  have p57 := bool_and2_eq_true p58.1
  have p56 := bool_and2_eq_true p57.1
  have p55 := bool_and2_eq_true p56.1
  have p54 := bool_and2_eq_true p55.1
  have p53 := bool_and2_eq_true p54.1
  have p52 := bool_and2_eq_true p53.1
  have p51 := bool_and2_eq_true p52.1
  have p50 := bool_and2_eq_true p51.1
  have p49 := bool_and2_eq_true p50.1
  have p48 := bool_and2_eq_true p49.1
  have p47 := bool_and2_eq_true p48.1
  have p46 := bool_and2_eq_true p47.1
  have p45 := bool_and2_eq_true p46.1
  have p44 := bool_and2_eq_true p45.1
  have p43 := bool_and2_eq_true p44.1
  have p42 := bool_and2_eq_true p43.1
  have p41 := bool_and2_eq_true p42.1
  have p40 := bool_and2_eq_true p41.1
  have p39 := bool_and2_eq_true p40.1
  have p38 := bool_and2_eq_true p39.1
  have p37 := bool_and2_eq_true p38.1
  have p36 := bool_and2_eq_true p37.1
  have p35 := bool_and2_eq_true p36.1
  have p34 := bool_and2_eq_true p35.1
  have p33 := bool_and2_eq_true p34.1
  have p32 := bool_and2_eq_true p33.1
  have p31 := bool_and2_eq_true p32.1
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
  have c0_64 := checkCertTree_sound Survives leafOk hLeafSound t0 64 0 p1.1
  have c1_64 := checkCertTree_sound Survives leafOk hLeafSound t1 64 1 p1.2
  have c2_64 := checkCertTree_sound Survives leafOk hLeafSound t2 64 2 p2.2
  have c3_64 := checkCertTree_sound Survives leafOk hLeafSound t3 64 3 p3.2
  have c4_64 := checkCertTree_sound Survives leafOk hLeafSound t4 64 4 p4.2
  have c5_64 := checkCertTree_sound Survives leafOk hLeafSound t5 64 5 p5.2
  have c6_64 := checkCertTree_sound Survives leafOk hLeafSound t6 64 6 p6.2
  have c7_64 := checkCertTree_sound Survives leafOk hLeafSound t7 64 7 p7.2
  have c8_64 := checkCertTree_sound Survives leafOk hLeafSound t8 64 8 p8.2
  have c9_64 := checkCertTree_sound Survives leafOk hLeafSound t9 64 9 p9.2
  have c10_64 := checkCertTree_sound Survives leafOk hLeafSound t10 64 10 p10.2
  have c11_64 := checkCertTree_sound Survives leafOk hLeafSound t11 64 11 p11.2
  have c12_64 := checkCertTree_sound Survives leafOk hLeafSound t12 64 12 p12.2
  have c13_64 := checkCertTree_sound Survives leafOk hLeafSound t13 64 13 p13.2
  have c14_64 := checkCertTree_sound Survives leafOk hLeafSound t14 64 14 p14.2
  have c15_64 := checkCertTree_sound Survives leafOk hLeafSound t15 64 15 p15.2
  have c16_64 := checkCertTree_sound Survives leafOk hLeafSound t16 64 16 p16.2
  have c17_64 := checkCertTree_sound Survives leafOk hLeafSound t17 64 17 p17.2
  have c18_64 := checkCertTree_sound Survives leafOk hLeafSound t18 64 18 p18.2
  have c19_64 := checkCertTree_sound Survives leafOk hLeafSound t19 64 19 p19.2
  have c20_64 := checkCertTree_sound Survives leafOk hLeafSound t20 64 20 p20.2
  have c21_64 := checkCertTree_sound Survives leafOk hLeafSound t21 64 21 p21.2
  have c22_64 := checkCertTree_sound Survives leafOk hLeafSound t22 64 22 p22.2
  have c23_64 := checkCertTree_sound Survives leafOk hLeafSound t23 64 23 p23.2
  have c24_64 := checkCertTree_sound Survives leafOk hLeafSound t24 64 24 p24.2
  have c25_64 := checkCertTree_sound Survives leafOk hLeafSound t25 64 25 p25.2
  have c26_64 := checkCertTree_sound Survives leafOk hLeafSound t26 64 26 p26.2
  have c27_64 := checkCertTree_sound Survives leafOk hLeafSound t27 64 27 p27.2
  have c28_64 := checkCertTree_sound Survives leafOk hLeafSound t28 64 28 p28.2
  have c29_64 := checkCertTree_sound Survives leafOk hLeafSound t29 64 29 p29.2
  have c30_64 := checkCertTree_sound Survives leafOk hLeafSound t30 64 30 p30.2
  have c31_64 := checkCertTree_sound Survives leafOk hLeafSound t31 64 31 p31.2
  have c32_64 := checkCertTree_sound Survives leafOk hLeafSound t32 64 32 p32.2
  have c33_64 := checkCertTree_sound Survives leafOk hLeafSound t33 64 33 p33.2
  have c34_64 := checkCertTree_sound Survives leafOk hLeafSound t34 64 34 p34.2
  have c35_64 := checkCertTree_sound Survives leafOk hLeafSound t35 64 35 p35.2
  have c36_64 := checkCertTree_sound Survives leafOk hLeafSound t36 64 36 p36.2
  have c37_64 := checkCertTree_sound Survives leafOk hLeafSound t37 64 37 p37.2
  have c38_64 := checkCertTree_sound Survives leafOk hLeafSound t38 64 38 p38.2
  have c39_64 := checkCertTree_sound Survives leafOk hLeafSound t39 64 39 p39.2
  have c40_64 := checkCertTree_sound Survives leafOk hLeafSound t40 64 40 p40.2
  have c41_64 := checkCertTree_sound Survives leafOk hLeafSound t41 64 41 p41.2
  have c42_64 := checkCertTree_sound Survives leafOk hLeafSound t42 64 42 p42.2
  have c43_64 := checkCertTree_sound Survives leafOk hLeafSound t43 64 43 p43.2
  have c44_64 := checkCertTree_sound Survives leafOk hLeafSound t44 64 44 p44.2
  have c45_64 := checkCertTree_sound Survives leafOk hLeafSound t45 64 45 p45.2
  have c46_64 := checkCertTree_sound Survives leafOk hLeafSound t46 64 46 p46.2
  have c47_64 := checkCertTree_sound Survives leafOk hLeafSound t47 64 47 p47.2
  have c48_64 := checkCertTree_sound Survives leafOk hLeafSound t48 64 48 p48.2
  have c49_64 := checkCertTree_sound Survives leafOk hLeafSound t49 64 49 p49.2
  have c50_64 := checkCertTree_sound Survives leafOk hLeafSound t50 64 50 p50.2
  have c51_64 := checkCertTree_sound Survives leafOk hLeafSound t51 64 51 p51.2
  have c52_64 := checkCertTree_sound Survives leafOk hLeafSound t52 64 52 p52.2
  have c53_64 := checkCertTree_sound Survives leafOk hLeafSound t53 64 53 p53.2
  have c54_64 := checkCertTree_sound Survives leafOk hLeafSound t54 64 54 p54.2
  have c55_64 := checkCertTree_sound Survives leafOk hLeafSound t55 64 55 p55.2
  have c56_64 := checkCertTree_sound Survives leafOk hLeafSound t56 64 56 p56.2
  have c57_64 := checkCertTree_sound Survives leafOk hLeafSound t57 64 57 p57.2
  have c58_64 := checkCertTree_sound Survives leafOk hLeafSound t58 64 58 p58.2
  have c59_64 := checkCertTree_sound Survives leafOk hLeafSound t59 64 59 p59.2
  have c60_64 := checkCertTree_sound Survives leafOk hLeafSound t60 64 60 p60.2
  have c61_64 := checkCertTree_sound Survives leafOk hLeafSound t61 64 61 p61.2
  have c62_64 := checkCertTree_sound Survives leafOk hLeafSound t62 64 62 p62.2
  have c63_64 := checkCertTree_sound Survives leafOk hLeafSound t63 64 63 p63.2
  have c0_32 : ∀ k : Nat, ¬ Survives (0 + k * 32) := residueLift_dyadic_sound Survives 32 0 c0_64 c32_64
  have c1_32 : ∀ k : Nat, ¬ Survives (1 + k * 32) := residueLift_dyadic_sound Survives 32 1 c1_64 c33_64
  have c2_32 : ∀ k : Nat, ¬ Survives (2 + k * 32) := residueLift_dyadic_sound Survives 32 2 c2_64 c34_64
  have c3_32 : ∀ k : Nat, ¬ Survives (3 + k * 32) := residueLift_dyadic_sound Survives 32 3 c3_64 c35_64
  have c4_32 : ∀ k : Nat, ¬ Survives (4 + k * 32) := residueLift_dyadic_sound Survives 32 4 c4_64 c36_64
  have c5_32 : ∀ k : Nat, ¬ Survives (5 + k * 32) := residueLift_dyadic_sound Survives 32 5 c5_64 c37_64
  have c6_32 : ∀ k : Nat, ¬ Survives (6 + k * 32) := residueLift_dyadic_sound Survives 32 6 c6_64 c38_64
  have c7_32 : ∀ k : Nat, ¬ Survives (7 + k * 32) := residueLift_dyadic_sound Survives 32 7 c7_64 c39_64
  have c8_32 : ∀ k : Nat, ¬ Survives (8 + k * 32) := residueLift_dyadic_sound Survives 32 8 c8_64 c40_64
  have c9_32 : ∀ k : Nat, ¬ Survives (9 + k * 32) := residueLift_dyadic_sound Survives 32 9 c9_64 c41_64
  have c10_32 : ∀ k : Nat, ¬ Survives (10 + k * 32) := residueLift_dyadic_sound Survives 32 10 c10_64 c42_64
  have c11_32 : ∀ k : Nat, ¬ Survives (11 + k * 32) := residueLift_dyadic_sound Survives 32 11 c11_64 c43_64
  have c12_32 : ∀ k : Nat, ¬ Survives (12 + k * 32) := residueLift_dyadic_sound Survives 32 12 c12_64 c44_64
  have c13_32 : ∀ k : Nat, ¬ Survives (13 + k * 32) := residueLift_dyadic_sound Survives 32 13 c13_64 c45_64
  have c14_32 : ∀ k : Nat, ¬ Survives (14 + k * 32) := residueLift_dyadic_sound Survives 32 14 c14_64 c46_64
  have c15_32 : ∀ k : Nat, ¬ Survives (15 + k * 32) := residueLift_dyadic_sound Survives 32 15 c15_64 c47_64
  have c16_32 : ∀ k : Nat, ¬ Survives (16 + k * 32) := residueLift_dyadic_sound Survives 32 16 c16_64 c48_64
  have c17_32 : ∀ k : Nat, ¬ Survives (17 + k * 32) := residueLift_dyadic_sound Survives 32 17 c17_64 c49_64
  have c18_32 : ∀ k : Nat, ¬ Survives (18 + k * 32) := residueLift_dyadic_sound Survives 32 18 c18_64 c50_64
  have c19_32 : ∀ k : Nat, ¬ Survives (19 + k * 32) := residueLift_dyadic_sound Survives 32 19 c19_64 c51_64
  have c20_32 : ∀ k : Nat, ¬ Survives (20 + k * 32) := residueLift_dyadic_sound Survives 32 20 c20_64 c52_64
  have c21_32 : ∀ k : Nat, ¬ Survives (21 + k * 32) := residueLift_dyadic_sound Survives 32 21 c21_64 c53_64
  have c22_32 : ∀ k : Nat, ¬ Survives (22 + k * 32) := residueLift_dyadic_sound Survives 32 22 c22_64 c54_64
  have c23_32 : ∀ k : Nat, ¬ Survives (23 + k * 32) := residueLift_dyadic_sound Survives 32 23 c23_64 c55_64
  have c24_32 : ∀ k : Nat, ¬ Survives (24 + k * 32) := residueLift_dyadic_sound Survives 32 24 c24_64 c56_64
  have c25_32 : ∀ k : Nat, ¬ Survives (25 + k * 32) := residueLift_dyadic_sound Survives 32 25 c25_64 c57_64
  have c26_32 : ∀ k : Nat, ¬ Survives (26 + k * 32) := residueLift_dyadic_sound Survives 32 26 c26_64 c58_64
  have c27_32 : ∀ k : Nat, ¬ Survives (27 + k * 32) := residueLift_dyadic_sound Survives 32 27 c27_64 c59_64
  have c28_32 : ∀ k : Nat, ¬ Survives (28 + k * 32) := residueLift_dyadic_sound Survives 32 28 c28_64 c60_64
  have c29_32 : ∀ k : Nat, ¬ Survives (29 + k * 32) := residueLift_dyadic_sound Survives 32 29 c29_64 c61_64
  have c30_32 : ∀ k : Nat, ¬ Survives (30 + k * 32) := residueLift_dyadic_sound Survives 32 30 c30_64 c62_64
  have c31_32 : ∀ k : Nat, ¬ Survives (31 + k * 32) := residueLift_dyadic_sound Survives 32 31 c31_64 c63_64
  have c0_16 : ∀ k : Nat, ¬ Survives (0 + k * 16) := residueLift_dyadic_sound Survives 16 0 c0_32 c16_32
  have c1_16 : ∀ k : Nat, ¬ Survives (1 + k * 16) := residueLift_dyadic_sound Survives 16 1 c1_32 c17_32
  have c2_16 : ∀ k : Nat, ¬ Survives (2 + k * 16) := residueLift_dyadic_sound Survives 16 2 c2_32 c18_32
  have c3_16 : ∀ k : Nat, ¬ Survives (3 + k * 16) := residueLift_dyadic_sound Survives 16 3 c3_32 c19_32
  have c4_16 : ∀ k : Nat, ¬ Survives (4 + k * 16) := residueLift_dyadic_sound Survives 16 4 c4_32 c20_32
  have c5_16 : ∀ k : Nat, ¬ Survives (5 + k * 16) := residueLift_dyadic_sound Survives 16 5 c5_32 c21_32
  have c6_16 : ∀ k : Nat, ¬ Survives (6 + k * 16) := residueLift_dyadic_sound Survives 16 6 c6_32 c22_32
  have c7_16 : ∀ k : Nat, ¬ Survives (7 + k * 16) := residueLift_dyadic_sound Survives 16 7 c7_32 c23_32
  have c8_16 : ∀ k : Nat, ¬ Survives (8 + k * 16) := residueLift_dyadic_sound Survives 16 8 c8_32 c24_32
  have c9_16 : ∀ k : Nat, ¬ Survives (9 + k * 16) := residueLift_dyadic_sound Survives 16 9 c9_32 c25_32
  have c10_16 : ∀ k : Nat, ¬ Survives (10 + k * 16) := residueLift_dyadic_sound Survives 16 10 c10_32 c26_32
  have c11_16 : ∀ k : Nat, ¬ Survives (11 + k * 16) := residueLift_dyadic_sound Survives 16 11 c11_32 c27_32
  have c12_16 : ∀ k : Nat, ¬ Survives (12 + k * 16) := residueLift_dyadic_sound Survives 16 12 c12_32 c28_32
  have c13_16 : ∀ k : Nat, ¬ Survives (13 + k * 16) := residueLift_dyadic_sound Survives 16 13 c13_32 c29_32
  have c14_16 : ∀ k : Nat, ¬ Survives (14 + k * 16) := residueLift_dyadic_sound Survives 16 14 c14_32 c30_32
  have c15_16 : ∀ k : Nat, ¬ Survives (15 + k * 16) := residueLift_dyadic_sound Survives 16 15 c15_32 c31_32
  have c0_8 : ∀ k : Nat, ¬ Survives (0 + k * 8) := residueLift_dyadic_sound Survives 8 0 c0_16 c8_16
  have c1_8 : ∀ k : Nat, ¬ Survives (1 + k * 8) := residueLift_dyadic_sound Survives 8 1 c1_16 c9_16
  have c2_8 : ∀ k : Nat, ¬ Survives (2 + k * 8) := residueLift_dyadic_sound Survives 8 2 c2_16 c10_16
  have c3_8 : ∀ k : Nat, ¬ Survives (3 + k * 8) := residueLift_dyadic_sound Survives 8 3 c3_16 c11_16
  have c4_8 : ∀ k : Nat, ¬ Survives (4 + k * 8) := residueLift_dyadic_sound Survives 8 4 c4_16 c12_16
  have c5_8 : ∀ k : Nat, ¬ Survives (5 + k * 8) := residueLift_dyadic_sound Survives 8 5 c5_16 c13_16
  have c6_8 : ∀ k : Nat, ¬ Survives (6 + k * 8) := residueLift_dyadic_sound Survives 8 6 c6_16 c14_16
  have c7_8 : ∀ k : Nat, ¬ Survives (7 + k * 8) := residueLift_dyadic_sound Survives 8 7 c7_16 c15_16
  have c0_4 : ∀ k : Nat, ¬ Survives (0 + k * 4) := residueLift_dyadic_sound Survives 4 0 c0_8 c4_8
  have c1_4 : ∀ k : Nat, ¬ Survives (1 + k * 4) := residueLift_dyadic_sound Survives 4 1 c1_8 c5_8
  have c2_4 : ∀ k : Nat, ¬ Survives (2 + k * 4) := residueLift_dyadic_sound Survives 4 2 c2_8 c6_8
  have c3_4 : ∀ k : Nat, ¬ Survives (3 + k * 4) := residueLift_dyadic_sound Survives 4 3 c3_8 c7_8
  have c0_2 : ∀ k : Nat, ¬ Survives (0 + k * 2) := residueLift_dyadic_sound Survives 2 0 c0_4 c2_4
  have c1_2 : ∀ k : Nat, ¬ Survives (1 + k * 2) := residueLift_dyadic_sound Survives 2 1 c1_4 c3_4
  have c0_1 : ∀ k : Nat, ¬ Survives (0 + k * 1) := residueLift_dyadic_sound Survives 1 0 c0_2 c1_2
  intro n
  have hEq : n = 0 + n * 1 := by omega
  rw [hEq]; exact c0_1 n


structure ValidStageState11 (u : Nat → Bool) (s : Nat) (st : StageState) : Prop where
  pair : ValidPeriodicPair u (10 + 2 * s) st.1
  hPrev : st.2 = u (5 + s)

def initD11Pair (b3 b4 b5 : Bool) : ColPairState :=
  stepPair 11 false (stepPair 10 b5 (stepPair 9 false (stepPair 8 b4 (initD7Pair b3))))

def initD11Full (b3 b4 b5 : Bool) : StageState :=
  (initD11Pair b3 b4 b5, b5)

theorem stepPair_preserves_valid' {u : Nat → Bool} {delta delta1 delta2 : Nat}
    {topBit : Bool} {s : ColPairState}
    (h1 : delta + 1 = delta1) (h2 : delta + 2 = delta2)
    (hTop : delta2 % 2 = 0 → topBit = u (delta2 / 2))
    (hValid : ValidPeriodicPair u delta s) :
    ValidPeriodicPair u delta1 (stepPair delta2 topBit s) := by
  subst h1; subst h2
  exact stepPair_preserves_valid u delta topBit s hTop hValid

theorem initD11Pair_valid (u : Nat → Bool) (hu1 : u 1 = true) (hu2 : u 2 = false)
    (b3 b4 b5 : Bool) (hb3 : b3 = u 3) (hb4 : b4 = u 4) (hb5 : b5 = u 5) :
    ValidPeriodicPair u 10 (initD11Pair b3 b4 b5) :=
  stepPair_preserves_valid' rfl rfl (fun h => absurd h (by decide))
    (stepPair_preserves_valid' rfl rfl (fun _ => hb5)
      (stepPair_preserves_valid' rfl rfl (fun h => absurd h (by decide))
        (stepPair_preserves_valid' rfl rfl (fun _ => hb4)
          (initD7Pair_valid u hu1 hu2 b3 hb3))))

theorem mk_validStageState11 (u : Nat → Bool) (pair : ColPairState) (b5 : Bool)
    (hPair : ValidPeriodicPair u 10 pair) (hb5 : b5 = u 5) :
    ValidStageState11 u 0 (pair, b5) :=
  ⟨hPair, hb5⟩

theorem initD11Full_valid {a : Nat → Bool} {n : Nat}
    (hSurv : Delta11CandidateSurvivesFor a n) :
    ValidStageState11 (relCarrier a n) 0 (initD11Full (relCarrier a n 3) (relCarrier a n 4) (relCarrier a n 5)) :=
  mk_validStageState11 (relCarrier a n) _ _
    (initD11Pair_valid (relCarrier a n) hSurv.relCarrier_one hSurv.relCarrier_two
      (relCarrier a n 3) (relCarrier a n 4) (relCarrier a n 5) rfl rfl rfl)
    rfl

def advanceStageStatePair11 (s M r : Nat) (st : StageState) : Option StageState :=
  let deltaEven := 12 + 2 * s
  let dBase := 2 * r + 11 + s
  let sEvenFalse := stepPair deltaEven false st.1
  if decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) then
    let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
    if !(st.2 && bNext) then
      let sEvenTrue := flipPairCol1 bNext sEvenFalse
      let sNext := stepPair (13 + 2 * s) false sEvenTrue
      some (sNext, bNext)
    else
      none
  else
    none

def checkTerminalStageStatePair11 (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  match reason with
  | .oddProbe =>
      let deltaOdd := 11 + 2 * s
      let dBase := 2 * r + 11 + s
      decide (deltaOdd ≤ dBase) && ((2 * M) % st.1.1 == 0) &&
      (evalPairCol1 deltaOdd st.1 dBase == false)
  | .gmCollision =>
      let deltaEven := 12 + 2 * s
      let dBase := 2 * r + 11 + s
      let sEvenFalse := stepPair deltaEven false st.1
      let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
      decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) &&
      st.2 && bNext

theorem sEvenFalse_valid11 (u : Nat → Bool) (s : Nat) (pair : ColPairState)
    (hPair : ValidPeriodicPair u (10 + 2 * s) pair) :
    ValidPeriodicPair (zeroTop u (6 + s)) (11 + 2 * s) (stepPair (12 + 2 * s) false pair) := by
  have hPair0 : ValidPeriodicPair (zeroTop u (6 + s)) (10 + 2 * s) pair := by
    apply hPair.congr_carrier
    intro k _hk1 hk2
    have hNe : k ≠ 6 + s := by omega
    simp [zeroTop, hNe]
  have hStep := stepPair_preserves_valid (zeroTop u (6 + s)) (10 + 2 * s) false pair
    (fun _ => by
      have hDiv : (10 + 2 * s + 2) / 2 = 6 + s := by omega
      rw [hDiv]
      simp [zeroTop])
    hPair0
  have hEq1 : 10 + 2 * s + 1 = 11 + 2 * s := by omega
  have hEq2 : 10 + 2 * s + 2 = 12 + 2 * s := by omega
  rw [hEq1, hEq2] at hStep
  exact hStep

theorem even_probe_forces_bNext11 {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M))
    (pair : ColPairState)
    (hPair : ValidPeriodicPair (relCarrier a (r + q * M)) (10 + 2 * s) pair)
    (hBase : 12 + 2 * s ≤ 2 * r + 11 + s)
    (hDiv : (2 * M) % (stepPair (12 + 2 * s) false pair).1 = 0) :
    (!evalPairCol1 (12 + 2 * s) (stepPair (12 + 2 * s) false pair) (2 * r + 11 + s)) =
      relCarrier a (r + q * M) (6 + s) := by
  have hFalsePair := sEvenFalse_valid11 (relCarrier a (r + q * M)) s pair hPair
  have hCol1 := hFalsePair.col1_eq (by omega : 11 + 2 * s + 1 = 12 + 2 * s)
  have hEval := hCol1.eval_at_progression11 s r M q hBase hDiv
  unfold evalPairCol1
  rw [← hEval]
  exact (hSurv.even_probe_forces_bit11 s).symm

theorem advanceStageStatePair11_sound {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M))
    (st st' : StageState)
    (hValid : ValidStageState11 (relCarrier a (r + q * M)) s st)
    (hAdv : advanceStageStatePair11 s M r st = some st') :
    ValidStageState11 (relCarrier a (r + q * M)) (s + 1) st' := by
  unfold advanceStageStatePair11 at hAdv
  dsimp only at hAdv
  split at hAdv
  · rename_i hCond1
    split at hAdv
    · injection hAdv with hSt'
      subst hSt'
      have hSplit1 := bool_and2_eq_true hCond1
      have hBase : 12 + 2 * s ≤ 2 * r + 11 + s := of_decide_eq_true hSplit1.1
      have hDiv : (2 * M) % (stepPair (12 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit1.2
      let bNext := !(evalPairCol1 (12 + 2 * s) (stepPair (12 + 2 * s) false st.1) (2 * r + 11 + s))
      have hbNext : bNext = relCarrier a (r + q * M) (6 + s) :=
        even_probe_forces_bNext11 hSurv st.1 hValid.pair hBase hDiv
      have hFalsePair := sEvenFalse_valid11 (relCarrier a (r + q * M)) s st.1 hValid.pair
      have hFlip : ValidPeriodicPair (relCarrier a (r + q * M)) (11 + 2 * s)
          (flipPairCol1 bNext (stepPair (12 + 2 * s) false st.1)) := by
        have hEqOdd : 2 * (6 + s) - 1 = 11 + 2 * s := by omega
        rw [← hEqOdd] at hFalsePair ⊢
        exact flipPairCol1_valid (relCarrier a (r + q * M)) (6 + s) (by omega) bNext hbNext
          (stepPair (12 + 2 * s) false st.1) hFalsePair
      have hNextPair := stepPair_preserves_valid (relCarrier a (r + q * M)) (11 + 2 * s) false
        (flipPairCol1 bNext (stepPair (12 + 2 * s) false st.1)) (by omega) hFlip
      have hEq1 : 11 + 2 * s + 1 = 10 + 2 * (s + 1) := by omega
      have hEq2 : 11 + 2 * s + 2 = 13 + 2 * s := by omega
      rw [hEq1, hEq2] at hNextPair
      refine ⟨hNextPair, ?_⟩
      dsimp only
      have hIdx : 5 + (s + 1) = 6 + s := by omega
      rw [hIdx]
      exact hbNext
    · contradiction
  · contradiction

theorem checkTerminalStageStatePair11_sound {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M))
    (reason : TerminalReason) (st : StageState)
    (hValid : ValidStageState11 (relCarrier a (r + q * M)) s st)
    (hTerm : checkTerminalStageStatePair11 s M r reason st = true) :
    False := by
  cases reason with
  | oddProbe =>
      unfold checkTerminalStageStatePair11 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and3_eq_true hTerm
      have hBase : 11 + 2 * s ≤ 2 * r + 11 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % st.1.1 = 0 := of_decide_eq_true hSplit.2.1
      have hEvalFalse : evalPairCol1 (11 + 2 * s) st.1 (2 * r + 11 + s) = false :=
        bool_eq_false_of_beq _ hSplit.2.2
      have hCol1 := hValid.pair.col1_eq (by omega : 10 + 2 * s + 1 = 11 + 2 * s)
      have hEval := hCol1.eval_at_progression11 s r M q hBase hDiv
      have hTrue := hSurv.rawWave_odd_probe11 s
      unfold evalPairCol1 at hEvalFalse
      rw [hEval, hEvalFalse] at hTrue
      contradiction
  | gmCollision =>
      unfold checkTerminalStageStatePair11 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and4_eq_true _ _ _ _ hTerm
      have hBase : 12 + 2 * s ≤ 2 * r + 11 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % (stepPair (12 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit.2.1
      have hbNext : (!evalPairCol1 (12 + 2 * s) (stepPair (12 + 2 * s) false st.1) (2 * r + 11 + s)) =
          relCarrier a (r + q * M) (6 + s) :=
        even_probe_forces_bNext11 hSurv st.1 hValid.pair hBase hDiv
      have hGM := hSurv.relCarrier_gm11 s
      rw [← hValid.hPrev, ← hbNext, hSplit.2.2.1, hSplit.2.2.2] at hGM
      contradiction

def runStagesToLeaf11 (M r : Nat) : Nat → Nat → StageState → Option StageState
  | 0, _, st => some st
  | rem + 1, k, st =>
      match advanceStageStatePair11 k M r st with
      | some st' => runStagesToLeaf11 M r rem (k + 1) st'
      | none => none

def checkLeafSemD11 (b3 b4 b5 : Bool) (s M r : Nat) (reason : TerminalReason) : Bool :=
  match runStagesToLeaf11 M r s 0 (initD11Full b3 b4 b5) with
  | some st => checkTerminalStageStatePair11 s M r reason st
  | none => false

theorem runStagesToLeaf11_sound {a : Nat → Bool} {M r q : Nat}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M)) :
    ∀ (rem k : Nat) (st stFinal : StageState),
      ValidStageState11 (relCarrier a (r + q * M)) k st →
      runStagesToLeaf11 M r rem k st = some stFinal →
      ValidStageState11 (relCarrier a (r + q * M)) (k + rem) stFinal
  | 0, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf11] at hRun
      injection hRun with hEq
      subst hEq
      have hAdd : k + 0 = k := by omega
      rw [hAdd]
      exact hValid
  | rem + 1, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf11] at hRun
      cases hAdv : advanceStageStatePair11 k M r st with
      | none =>
          rw [hAdv] at hRun
          contradiction
      | some st' =>
          rw [hAdv] at hRun
          have hValid' := advanceStageStatePair11_sound hSurv st st' hValid hAdv
          have ih := runStagesToLeaf11_sound hSurv rem (k + 1) st' stFinal hValid' hRun
          have hAdd : (k + 1) + rem = k + (rem + 1) := by omega
          rw [hAdd] at ih
          exact ih

theorem checkLeafSemD11_sound :
    ∀ (b3 b4 b5 : Bool) (s M r : Nat) (reason : TerminalReason),
      checkLeafSemD11 b3 b4 b5 s M r reason = true →
      ∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (r + q * M) := by
  intro b3 b4 b5 s M r reason hLeaf q ⟨a, hSurv, hb3, hb4, hb5⟩
  unfold checkLeafSemD11 at hLeaf
  cases hRun : runStagesToLeaf11 M r s 0 (initD11Full b3 b4 b5) with
  | none =>
      rw [hRun] at hLeaf
      contradiction
  | some stFinal =>
      rw [hRun] at hLeaf
      have hInit : ValidStageState11 (relCarrier a (r + q * M)) 0 (initD11Full b3 b4 b5) := by
        rw [← hb3, ← hb4, ← hb5]
        exact initD11Full_valid hSurv
      have hFinal0 := runStagesToLeaf11_sound hSurv s 0 (initD11Full b3 b4 b5) stFinal hInit hRun
      have hZeroAdd : 0 + s = s := by omega
      rw [hZeroAdd] at hFinal0
      exact checkTerminalStageStatePair11_sound hSurv reason stFinal hFinal0 hLeaf

def checkLeafSemD11Lift (b3 b4 b5 : Bool) (s M r : Nat) (reason : TerminalReason) : Bool :=
  checkLeafSemD11 b3 b4 b5 s M r reason ||
  (decide (r < 2) && checkLeafSemD11 b3 b4 b5 s M (r + M) reason)

theorem checkLeafSemD11Lift_sound :
    ∀ (b3 b4 b5 : Bool) (s M r : Nat) (reason : TerminalReason),
      checkLeafSemD11Lift b3 b4 b5 s M r reason = true →
      ∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (r + q * M) := by
  intro b3 b4 b5 s M r reason h q hSurv
  by_cases h1 : checkLeafSemD11 b3 b4 b5 s M r reason = true
  · exact checkLeafSemD11_sound b3 b4 b5 s M r reason h1 q hSurv
  · have hor : checkLeafSemD11 b3 b4 b5 s M r reason = true ∨
        (decide (r < 2) && checkLeafSemD11 b3 b4 b5 s M (r + M) reason) = true := by
      unfold checkLeafSemD11Lift at h
      cases hc : checkLeafSemD11 b3 b4 b5 s M r reason with
      | true => exact Or.inl rfl
      | false =>
          cases hd : (decide (r < 2) && checkLeafSemD11 b3 b4 b5 s M (r + M) reason) with
          | true => exact Or.inr rfl
          | false =>
              rw [hc, hd] at h
              simp at h
    have h2 : (decide (r < 2) && checkLeafSemD11 b3 b4 b5 s M (r + M) reason) = true := by
      cases hor with
      | inl hA => exact absurd hA h1
      | inr hB => exact hB
    have hAnd := bool_and2_eq_true h2
    have hr : r < 2 := of_decide_eq_true hAnd.1
    cases q with
    | zero =>
        obtain ⟨a, hCand, -, -, -⟩ := hSurv
        have h2le := hCand.hBranchA
        simp only [Nat.zero_mul, Nat.add_zero] at h2le
        omega
    | succ q' =>
        have hLift := checkLeafSemD11_sound b3 b4 b5 s M (r + M) reason hAnd.2 q'
        have hEq : r + (q' + 1) * M = (r + M) + q' * M := by
          rw [Nat.succ_mul]
          omega
        rw [hEq] at hSurv
        exact hLift hSurv

def effRes11 (M r : Nat) : Nat :=
  if decide (r < 2) then r + M else r

theorem effRes11_decomp {a : Nat → Bool} {M r q : Nat}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M)) :
    ∃ q' : Nat, r + q * M = effRes11 M r + q' * M := by
  unfold effRes11
  by_cases hr : r < 2
  · simp only [hr, decide_true, ↓reduceIte]
    have h2 : 2 ≤ r + q * M := hSurv.hBranchA
    cases q with
    | zero => simp at h2; omega
    | succ q' =>
        refine ⟨q', ?_⟩
        rw [Nat.add_comm q' 1, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
  · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨q, rfl⟩

def advanceStageStatePair11Lift (s M r : Nat) (st : StageState) : Option StageState :=
  advanceStageStatePair11 s M (effRes11 M r) st

def checkTerminalStageStatePair11Lift (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  checkTerminalStageStatePair11 s M (effRes11 M r) reason st

theorem advanceStageStatePair11Lift_sound {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M))
    (st st' : StageState)
    (hValid : ValidStageState11 (relCarrier a (r + q * M)) s st)
    (hAdv : advanceStageStatePair11Lift s M r st = some st') :
    ValidStageState11 (relCarrier a (r + q * M)) (s + 1) st' := by
  rcases effRes11_decomp hSurv with ⟨q', hEqN⟩
  rw [hEqN] at hSurv hValid ⊢
  exact advanceStageStatePair11_sound hSurv st st' hValid hAdv

theorem checkTerminalStageStatePair11Lift_sound {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M))
    (reason : TerminalReason) (st : StageState)
    (hValid : ValidStageState11 (relCarrier a (r + q * M)) s st)
    (hTerm : checkTerminalStageStatePair11Lift s M r reason st = true) :
    False := by
  rcases effRes11_decomp hSurv with ⟨q', hEqN⟩
  rw [hEqN] at hSurv hValid
  exact checkTerminalStageStatePair11_sound hSurv reason st hValid hTerm

def SurvivesAt11 (a : Nat → Bool) (s : Nat) (st : StageState) (n : Nat) : Prop :=
  Delta11CandidateSurvivesFor a n ∧ ValidStageState11 (relCarrier a n) s st

def checkCertTreeTopDown11 : CertTree → Nat → Nat → Nat → StageState → Bool
  | .leaf s M r reason, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      checkTerminalStageStatePair11Lift s M r reason st
  | .step1 s M r c, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      match advanceStageStatePair11Lift s M r st with
      | some st' => checkCertTreeTopDown11 c (s + 1) M r st'
      | none => false
  | .split2 s M r c0 c1, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      match advanceStageStatePair11Lift s M r st with
      | some st' =>
          checkCertTreeTopDown11 c0 (s + 1) (2 * M) r st' &&
          checkCertTreeTopDown11 c1 (s + 1) (2 * M) (r + M) st'
      | none => false
  | .split4 s M r c0 c1 c2 c3, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      match advanceStageStatePair11Lift s M r st with
      | some st' =>
          checkCertTreeTopDown11 c0 (s + 1) (4 * M) r st' &&
          checkCertTreeTopDown11 c1 (s + 1) (4 * M) (r + M) st' &&
          checkCertTreeTopDown11 c2 (s + 1) (4 * M) (r + 2 * M) st' &&
          checkCertTreeTopDown11 c3 (s + 1) (4 * M) (r + 3 * M) st'
      | none => false

theorem checkCertTreeTopDown11_sound (a : Nat → Bool) :
    ∀ (t : CertTree) (expS expM expR : Nat) (st : StageState),
      checkCertTreeTopDown11 t expS expM expR st = true →
      ∀ q : Nat, ¬ SurvivesAt11 a expS st (expR + q * expM)
  | .leaf s M r reason, expS, expM, expR, st, hOk => by
      unfold checkCertTreeTopDown11 at hOk
      have hSplit := bool_and4_eq_true _ _ _ _ hOk
      have hS : s = expS := of_decide_eq_true hSplit.1
      have hM : M = expM := of_decide_eq_true hSplit.2.1
      have hR : r = expR := of_decide_eq_true hSplit.2.2.1
      subst hS; subst hM; subst hR
      intro q ⟨hSurv, hValid⟩
      exact checkTerminalStageStatePair11Lift_sound hSurv reason st hValid hSplit.2.2.2
  | .step1 s M r c, expS, expM, expR, st, hOk => by
      unfold checkCertTreeTopDown11 at hOk
      have hSplit := bool_and4_eq_true _ _ _ _ hOk
      have hS : s = expS := of_decide_eq_true hSplit.1
      have hM : M = expM := of_decide_eq_true hSplit.2.1
      have hR : r = expR := of_decide_eq_true hSplit.2.2.1
      subst hS; subst hM; subst hR
      have hMatch := hSplit.2.2.2
      cases hAdv : advanceStageStatePair11Lift s M r st with
      | none => rw [hAdv] at hMatch; contradiction
      | some st' =>
          rw [hAdv] at hMatch
          have ih := checkCertTreeTopDown11_sound a c (s + 1) M r st' hMatch
          intro q ⟨hSurv, hValid⟩
          exact ih q ⟨hSurv, advanceStageStatePair11Lift_sound hSurv st st' hValid hAdv⟩
  | .split2 s M r c0 c1, expS, expM, expR, st, hOk => by
      unfold checkCertTreeTopDown11 at hOk
      have hSplit := bool_and4_eq_true _ _ _ _ hOk
      have hS : s = expS := of_decide_eq_true hSplit.1
      have hM : M = expM := of_decide_eq_true hSplit.2.1
      have hR : r = expR := of_decide_eq_true hSplit.2.2.1
      subst hS; subst hM; subst hR
      have hMatch := hSplit.2.2.2
      cases hAdv : advanceStageStatePair11Lift s M r st with
      | none => rw [hAdv] at hMatch; contradiction
      | some st' =>
          rw [hAdv] at hMatch
          have hCh := bool_and2_eq_true hMatch
          have ih0 := checkCertTreeTopDown11_sound a c0 (s + 1) (2 * M) r st' hCh.1
          have ih1 := checkCertTreeTopDown11_sound a c1 (s + 1) (2 * M) (r + M) st' hCh.2
          have hNext := residueLift_dyadic_sound (SurvivesAt11 a (s + 1) st') M r ih0 ih1
          intro q ⟨hSurv, hValid⟩
          exact hNext q ⟨hSurv, advanceStageStatePair11Lift_sound hSurv st st' hValid hAdv⟩
  | .split4 s M r c0 c1 c2 c3, expS, expM, expR, st, hOk => by
      unfold checkCertTreeTopDown11 at hOk
      have hSplit := bool_and4_eq_true _ _ _ _ hOk
      have hS : s = expS := of_decide_eq_true hSplit.1
      have hM : M = expM := of_decide_eq_true hSplit.2.1
      have hR : r = expR := of_decide_eq_true hSplit.2.2.1
      subst hS; subst hM; subst hR
      have hMatch := hSplit.2.2.2
      cases hAdv : advanceStageStatePair11Lift s M r st with
      | none => rw [hAdv] at hMatch; contradiction
      | some st' =>
          rw [hAdv] at hMatch
          have hCh := bool_and4_eq_true _ _ _ _ hMatch
          have ih0 := checkCertTreeTopDown11_sound a c0 (s + 1) (4 * M) r st' hCh.1
          have ih1 := checkCertTreeTopDown11_sound a c1 (s + 1) (4 * M) (r + M) st' hCh.2.1
          have ih2 := checkCertTreeTopDown11_sound a c2 (s + 1) (4 * M) (r + 2 * M) st' hCh.2.2.1
          have ih3 := checkCertTreeTopDown11_sound a c3 (s + 1) (4 * M) (r + 3 * M) st' hCh.2.2.2
          have hNext := residueLift_quad_sound (SurvivesAt11 a (s + 1) st') M r ih0 ih1 ih2 ih3
          intro q ⟨hSurv, hValid⟩
          exact hNext q ⟨hSurv, advanceStageStatePair11Lift_sound hSurv st st' hValid hAdv⟩

def withNat (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem withNat_eq (n : Nat) (k : Nat → α) : withNat n k = k n := by
  cases n <;> rfl

def withBool (b : Bool) (k : Bool → α) : α :=
  match b with
  | false => k false
  | true => k true

theorem withBool_eq (b : Bool) (k : Bool → α) : withBool b k = k b := by
  cases b <;> rfl

def withPTreeHead (t : PTree) (k : PTree → α) : α :=
  match t with
  | .leaf false => k (.leaf false)
  | .leaf true => k (.leaf true)
  | .node l r => k (.node l r)

theorem withPTreeHead_eq (t : PTree) (k : PTree → α) : withPTreeHead t k = k t := by
  cases t with
  | leaf b => cases b <;> rfl
  | node l r => rfl

def normList : List Bool → List Bool
  | [] => []
  | false :: bs =>
      match normList bs with
      | [] => [false]
      | b2 :: bs2 => false :: b2 :: bs2
  | true :: bs =>
      match normList bs with
      | [] => [true]
      | b2 :: bs2 => true :: b2 :: bs2

theorem normList_eq : ∀ l : List Bool, normList l = l
  | [] => rfl
  | false :: bs => by
      dsimp [normList]
      rw [normList_eq bs]
      cases bs <;> rfl
  | true :: bs => by
      dsimp [normList]
      rw [normList_eq bs]
      cases bs <;> rfl

def withList (l : List Bool) (k : List Bool → α) : α :=
  match normList l with
  | [] => k []
  | b :: bs => k (b :: bs)

theorem withList_eq (l : List Bool) (k : List Bool → α) : withList l k = k l := by
  unfold withList
  rw [normList_eq l]
  cases l <;> rfl

def negPTreeFast : PTree → PTree
  | .leaf true => .leaf false
  | .leaf false => .leaf true
  | .node l r =>
      withPTreeHead (negPTreeFast l) fun l' =>
        withPTreeHead (negPTreeFast r) fun r' =>
          .node l' r'

theorem negPTreeFast_eq : ∀ t : PTree, negPTreeFast t = negPTree t
  | .leaf true => rfl
  | .leaf false => rfl
  | .node l r => by
      dsimp [negPTreeFast, negPTree]
      rw [withPTreeHead_eq, withPTreeHead_eq, negPTreeFast_eq l, negPTreeFast_eq r]

def negListFast : List Bool → List Bool
  | [] => []
  | true :: bs => withList (negListFast bs) fun bs' => false :: bs'
  | false :: bs => withList (negListFast bs) fun bs' => true :: bs'

theorem negListFast_eq : ∀ l : List Bool, negListFast l = negList l
  | [] => rfl
  | true :: bs => by dsimp [negListFast, negList]; rw [withList_eq, negListFast_eq bs]
  | false :: bs => by dsimp [negListFast, negList]; rw [withList_eq, negListFast_eq bs]

def stepPeriodicColFast (delta2 p : Nat) (topBit : Bool)
    (trans0 : List Bool) (per0 : PTree) (trans1 : List Bool) (per1 : PTree) :
    (Nat × List Bool × PTree × List Bool × PTree) :=
  let c0 := decide (delta2 % 2 = 0)
  let c1 := if delta2 % 2 = 1 then true else !topBit
  withList (stepAlignedList c1 trans1.tail trans0) fun transMid =>
    withBool (lastBool c1 transMid) fun accStart =>
      withList (c0 :: c1 :: transMid) fun trans2 =>
        match stepPTree accStart per1 per0 with
        | (rawPer2, accEnd) =>
            if accEnd == accStart then
              withPTreeHead rawPer2 fun rawPer2' =>
                (p, trans1, per1, trans2, rawPer2')
            else
              withNat (2 * p) fun p2 =>
                withPTreeHead (negPTreeFast rawPer2) fun negRawPer2 =>
                  (p2, trans1, PTree.node per1 per1, trans2, PTree.node rawPer2 negRawPer2)

theorem stepPeriodicColFast_eq (delta2 p : Nat) (topBit : Bool)
    (trans0 : List Bool) (per0 : PTree) (trans1 : List Bool) (per1 : PTree) :
    stepPeriodicColFast delta2 p topBit trans0 per0 trans1 per1 =
    stepPeriodicCol delta2 p topBit trans0 per0 trans1 per1 := by
  unfold stepPeriodicColFast stepPeriodicCol
  simp only [withList_eq, withBool_eq, withNat_eq, withPTreeHead_eq, negPTreeFast_eq]

def flipColFrom1Fast (b : Bool) (trans : List Bool) (per : PTree) : (List Bool × PTree) :=
  match b with
  | false => (trans, per)
  | true =>
      withPTreeHead (negPTreeFast per) fun negPer =>
        match trans with
        | [] => ([], negPer)
        | c0 :: rest =>
            withList (c0 :: negListFast rest) fun t1 => (t1, negPer)

theorem flipColFrom1Fast_eq (b : Bool) (trans : List Bool) (per : PTree) :
    flipColFrom1Fast b trans per = flipColFrom1 b trans per := by
  cases b with
  | false => rfl
  | true =>
      unfold flipColFrom1Fast flipColFrom1
      rw [withPTreeHead_eq, negPTreeFast_eq]
      cases trans with
      | nil => rfl
      | cons c0 rest => simp only [withList_eq, negListFast_eq]

def stepPairFast (delta2 : Nat) (topBit : Bool) (s : ColPairState) : ColPairState :=
  match s with
  | (p, t0, p0, t1, p1) => stepPeriodicColFast delta2 p topBit t0 p0 t1 p1

theorem stepPairFast_eq (delta2 : Nat) (topBit : Bool) (s : ColPairState) :
    stepPairFast delta2 topBit s = stepPair delta2 topBit s := by
  rcases s with ⟨p, t0, p0, t1, p1⟩
  exact stepPeriodicColFast_eq delta2 p topBit t0 p0 t1 p1

def flipPairCol1Fast (b : Bool) (s : ColPairState) : ColPairState :=
  match s with
  | (p, t0, p0, t1, p1) =>
      match flipColFrom1Fast b t1 p1 with
      | (t1', p1') => (p, t0, p0, t1', p1')

theorem flipPairCol1Fast_eq (b : Bool) (s : ColPairState) :
    flipPairCol1Fast b s = flipPairCol1 b s := by
  rcases s with ⟨p, t0, p0, t1, p1⟩
  unfold flipPairCol1Fast flipPairCol1
  dsimp only
  rw [flipColFrom1Fast_eq]

def withPair (s : ColPairState) (k : ColPairState → α) : α :=
  match s with
  | (p, t0, p0, t1, p1) => k (p, t0, p0, t1, p1)

theorem withPair_eq (s : ColPairState) (k : ColPairState → α) :
    withPair s k = k s := by
  rcases s with ⟨p, t0, p0, t1, p1⟩
  rfl

def initD7PairFast (b3 : Bool) : ColPairState :=
  stepPairFast 7 false (stepPairFast 6 b3
    (stepPairFast 5 false (stepPairFast 4 false
      (stepPairFast 3 false initPeriodicCols12Fixed))))

theorem initD7PairFast_eq (b3 : Bool) : initD7PairFast b3 = initD7Pair b3 := by
  unfold initD7PairFast initD7Pair
  simp only [stepPairFast_eq]

def initD11PairFast (b3 b4 b5 : Bool) : ColPairState :=
  stepPairFast 11 false (stepPairFast 10 b5 (stepPairFast 9 false (stepPairFast 8 b4 (initD7PairFast b3))))

theorem initD11PairFast_eq (b3 b4 b5 : Bool) : initD11PairFast b3 b4 b5 = initD11Pair b3 b4 b5 := by
  unfold initD11PairFast initD11Pair
  simp only [stepPairFast_eq, initD7PairFast_eq]

def initD11FullFast (b3 b4 b5 : Bool) : StageState :=
  withPair (initD11PairFast b3 b4 b5) fun p => (p, b5)

theorem initD11FullFast_eq (b3 b4 b5 : Bool) : initD11FullFast b3 b4 b5 = initD11Full b3 b4 b5 := by
  unfold initD11FullFast initD11Full
  rw [withPair_eq, initD11PairFast_eq]

def advanceStageStatePair11Fast (s M r : Nat) (st : StageState) : Option StageState :=
  let deltaEven := 12 + 2 * s
  let dBase := 2 * r + 11 + s
  withPair (stepPairFast deltaEven false st.1) fun sEvenFalse =>
    if decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) then
      withBool (!(evalPairCol1 deltaEven sEvenFalse dBase)) fun bNext =>
        if !(st.2 && bNext) then
          withPair (stepPairFast (13 + 2 * s) false (flipPairCol1Fast bNext sEvenFalse)) fun sNext =>
            some (sNext, bNext)
        else
          none
    else
      none

theorem advanceStageStatePair11Fast_eq (s M r : Nat) (st : StageState) :
    advanceStageStatePair11Fast s M r st = advanceStageStatePair11 s M r st := by
  unfold advanceStageStatePair11Fast advanceStageStatePair11
  simp only [withPair_eq, withBool_eq, stepPairFast_eq, flipPairCol1Fast_eq]

def advanceStageStatePair11LiftFast (s M r : Nat) (st : StageState) : Option StageState :=
  withNat (effRes11 M r) fun rEff =>
    advanceStageStatePair11Fast s M rEff st

theorem advanceStageStatePair11LiftFast_eq (s M r : Nat) (st : StageState) :
    advanceStageStatePair11LiftFast s M r st = advanceStageStatePair11Lift s M r st := by
  unfold advanceStageStatePair11LiftFast advanceStageStatePair11Lift
  rw [withNat_eq, advanceStageStatePair11Fast_eq]

def checkTerminalStageStatePair11Fast (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  match reason with
  | .oddProbe =>
      let deltaOdd := 11 + 2 * s
      let dBase := 2 * r + 11 + s
      decide (deltaOdd ≤ dBase) && ((2 * M) % st.1.1 == 0) &&
      (evalPairCol1 deltaOdd st.1 dBase == false)
  | .gmCollision =>
      let deltaEven := 12 + 2 * s
      let dBase := 2 * r + 11 + s
      withPair (stepPairFast deltaEven false st.1) fun sEvenFalse =>
        withBool (!(evalPairCol1 deltaEven sEvenFalse dBase)) fun bNext =>
          decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) &&
          st.2 && bNext

theorem checkTerminalStageStatePair11Fast_eq (s M r : Nat) (reason : TerminalReason) (st : StageState) :
    checkTerminalStageStatePair11Fast s M r reason st = checkTerminalStageStatePair11 s M r reason st := by
  cases reason <;>
  simp only [checkTerminalStageStatePair11Fast, checkTerminalStageStatePair11,
             withPair_eq, withBool_eq, stepPairFast_eq]

def checkTerminalStageStatePair11LiftFast (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  withNat (effRes11 M r) fun rEff =>
    checkTerminalStageStatePair11Fast s M rEff reason st

theorem checkTerminalStageStatePair11LiftFast_eq (s M r : Nat) (reason : TerminalReason) (st : StageState) :
    checkTerminalStageStatePair11LiftFast s M r reason st = checkTerminalStageStatePair11Lift s M r reason st := by
  unfold checkTerminalStageStatePair11LiftFast checkTerminalStageStatePair11Lift
  rw [withNat_eq, checkTerminalStageStatePair11Fast_eq]

def checkCertTreeTopDown11Fast : CertTree → Nat → Nat → Nat → StageState → Bool
  | .leaf s M r reason, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      checkTerminalStageStatePair11LiftFast s M r reason st
  | .step1 s M r c, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      match advanceStageStatePair11LiftFast s M r st with
      | some st' => checkCertTreeTopDown11Fast c (s + 1) M r st'
      | none => false
  | .split2 s M r c0 c1, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      match advanceStageStatePair11LiftFast s M r st with
      | some st' =>
          withNat (2 * M) fun M2 =>
            withNat (r + M) fun r1 =>
              checkCertTreeTopDown11Fast c0 (s + 1) M2 r st' &&
              checkCertTreeTopDown11Fast c1 (s + 1) M2 r1 st'
      | none => false
  | .split4 s M r c0 c1 c2 c3, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      match advanceStageStatePair11LiftFast s M r st with
      | some st' =>
          withNat (4 * M) fun M4 =>
            checkCertTreeTopDown11Fast c0 (s + 1) M4 r st' &&
            checkCertTreeTopDown11Fast c1 (s + 1) M4 (r + M) st' &&
            checkCertTreeTopDown11Fast c2 (s + 1) M4 (r + 2 * M) st' &&
            checkCertTreeTopDown11Fast c3 (s + 1) M4 (r + 3 * M) st'
      | none => false

theorem checkCertTreeTopDown11Fast_eq :
    ∀ (t : CertTree) (expS expM expR : Nat) (st : StageState),
      checkCertTreeTopDown11Fast t expS expM expR st =
      checkCertTreeTopDown11 t expS expM expR st
  | .leaf s M r reason, expS, expM, expR, st => by
      dsimp only [checkCertTreeTopDown11Fast, checkCertTreeTopDown11]
      rw [checkTerminalStageStatePair11LiftFast_eq]
  | .step1 s M r c, expS, expM, expR, st => by
      dsimp only [checkCertTreeTopDown11Fast, checkCertTreeTopDown11]
      rw [advanceStageStatePair11LiftFast_eq]
      cases advanceStageStatePair11Lift s M r st with
      | none => rfl
      | some st' => simp only [checkCertTreeTopDown11Fast_eq c (s + 1) M r st']
  | .split2 s M r c0 c1, expS, expM, expR, st => by
      dsimp only [checkCertTreeTopDown11Fast, checkCertTreeTopDown11]
      rw [advanceStageStatePair11LiftFast_eq]
      cases advanceStageStatePair11Lift s M r st with
      | none => rfl
      | some st' =>
          simp only [withNat_eq,
            checkCertTreeTopDown11Fast_eq c0 (s + 1) (2 * M) r st',
            checkCertTreeTopDown11Fast_eq c1 (s + 1) (2 * M) (r + M) st']
  | .split4 s M r c0 c1 c2 c3, expS, expM, expR, st => by
      dsimp only [checkCertTreeTopDown11Fast, checkCertTreeTopDown11]
      rw [advanceStageStatePair11LiftFast_eq]
      cases advanceStageStatePair11Lift s M r st with
      | none => rfl
      | some st' =>
          simp only [withNat_eq,
            checkCertTreeTopDown11Fast_eq c0 (s + 1) (4 * M) r st',
            checkCertTreeTopDown11Fast_eq c1 (s + 1) (4 * M) (r + M) st',
            checkCertTreeTopDown11Fast_eq c2 (s + 1) (4 * M) (r + 2 * M) st',
            checkCertTreeTopDown11Fast_eq c3 (s + 1) (4 * M) (r + 3 * M) st']

theorem checkRootTreeTopDown11Fast_sound (b3 b4 b5 : Bool) (t : CertTree) (root : Nat)
    (hOk : checkCertTreeTopDown11Fast t 0 64 root (initD11FullFast b3 b4 b5) = true) :
    ∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (root + q * 64) := by
  intro q ⟨a, hSurv, hb3, hb4, hb5⟩
  rw [checkCertTreeTopDown11Fast_eq, initD11FullFast_eq] at hOk
  have hInit : ValidStageState11 (relCarrier a (root + q * 64)) 0 (initD11Full b3 b4 b5) := by
    rw [← hb3, ← hb4, ← hb5]
    exact initD11Full_valid hSurv
  exact checkCertTreeTopDown11_sound a t 0 64 root (initD11Full b3 b4 b5) hOk q ⟨hSurv, hInit⟩

def checkOctetTopDown11Fast (b3 b4 b5 : Bool) (base : Nat)
    (t0 t1 t2 t3 t4 t5 t6 t7 : CertTree) : Bool :=
  let st0 := initD11FullFast b3 b4 b5
  checkCertTreeTopDown11Fast t0 0 64 (base + 0) st0 &&
  checkCertTreeTopDown11Fast t1 0 64 (base + 1) st0 &&
  checkCertTreeTopDown11Fast t2 0 64 (base + 2) st0 &&
  checkCertTreeTopDown11Fast t3 0 64 (base + 3) st0 &&
  checkCertTreeTopDown11Fast t4 0 64 (base + 4) st0 &&
  checkCertTreeTopDown11Fast t5 0 64 (base + 5) st0 &&
  checkCertTreeTopDown11Fast t6 0 64 (base + 6) st0 &&
  checkCertTreeTopDown11Fast t7 0 64 (base + 7) st0

theorem checkOctetTopDown11Fast_sound (b3 b4 b5 : Bool) (base : Nat)
    (t0 t1 t2 t3 t4 t5 t6 t7 : CertTree)
    (hOct : checkOctetTopDown11Fast b3 b4 b5 base t0 t1 t2 t3 t4 t5 t6 t7 = true) :
    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 0) + q * 64)) ∧
    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 1) + q * 64)) ∧
    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 2) + q * 64)) ∧
    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 3) + q * 64)) ∧
    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 4) + q * 64)) ∧
    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 5) + q * 64)) ∧
    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 6) + q * 64)) ∧
    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 7) + q * 64)) := by
  unfold checkOctetTopDown11Fast at hOct
  have p7 := bool_and2_eq_true hOct
  have p6 := bool_and2_eq_true p7.1
  have p5 := bool_and2_eq_true p6.1
  have p4 := bool_and2_eq_true p5.1
  have p3 := bool_and2_eq_true p4.1
  have p2 := bool_and2_eq_true p3.1
  have p1 := bool_and2_eq_true p2.1
  exact ⟨checkRootTreeTopDown11Fast_sound b3 b4 b5 t0 (base + 0) p1.1,
         checkRootTreeTopDown11Fast_sound b3 b4 b5 t1 (base + 1) p1.2,
         checkRootTreeTopDown11Fast_sound b3 b4 b5 t2 (base + 2) p2.2,
         checkRootTreeTopDown11Fast_sound b3 b4 b5 t3 (base + 3) p3.2,
         checkRootTreeTopDown11Fast_sound b3 b4 b5 t4 (base + 4) p4.2,
         checkRootTreeTopDown11Fast_sound b3 b4 b5 t5 (base + 5) p5.2,
         checkRootTreeTopDown11Fast_sound b3 b4 b5 t6 (base + 6) p6.2,
         checkRootTreeTopDown11Fast_sound b3 b4 b5 t7 (base + 7) p7.2⟩

def checkMod64ForestTopDown11Fast (b3 b4 b5 : Bool)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50 t51 t52 t53 t54 t55 t56 t57 t58 t59 t60 t61 t62 t63 : CertTree) : Bool :=
  checkOctetTopDown11Fast b3 b4 b5 0 t0 t1 t2 t3 t4 t5 t6 t7 &&
  checkOctetTopDown11Fast b3 b4 b5 8 t8 t9 t10 t11 t12 t13 t14 t15 &&
  checkOctetTopDown11Fast b3 b4 b5 16 t16 t17 t18 t19 t20 t21 t22 t23 &&
  checkOctetTopDown11Fast b3 b4 b5 24 t24 t25 t26 t27 t28 t29 t30 t31 &&
  checkOctetTopDown11Fast b3 b4 b5 32 t32 t33 t34 t35 t36 t37 t38 t39 &&
  checkOctetTopDown11Fast b3 b4 b5 40 t40 t41 t42 t43 t44 t45 t46 t47 &&
  checkOctetTopDown11Fast b3 b4 b5 48 t48 t49 t50 t51 t52 t53 t54 t55 &&
  checkOctetTopDown11Fast b3 b4 b5 56 t56 t57 t58 t59 t60 t61 t62 t63

theorem reusable_slice_certificate_topdown11_sound_mod64 (b3 b4 b5 : Bool)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50 t51 t52 t53 t54 t55 t56 t57 t58 t59 t60 t61 t62 t63 : CertTree)
    (hForest : checkMod64ForestTopDown11Fast b3 b4 b5 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50 t51 t52 t53 t54 t55 t56 t57 t58 t59 t60 t61 t62 t63 = true) :
    ∀ n : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 n := by
  unfold checkMod64ForestTopDown11Fast at hForest
  have q7 := bool_and2_eq_true hForest
  have q6 := bool_and2_eq_true q7.1
  have q5 := bool_and2_eq_true q6.1
  have q4 := bool_and2_eq_true q5.1
  have q3 := bool_and2_eq_true q4.1
  have q2 := bool_and2_eq_true q3.1
  have q1 := bool_and2_eq_true q2.1
  obtain ⟨c0_64, c1_64, c2_64, c3_64, c4_64, c5_64, c6_64, c7_64⟩ := checkOctetTopDown11Fast_sound b3 b4 b5 0 t0 t1 t2 t3 t4 t5 t6 t7 q1.1
  obtain ⟨c8_64, c9_64, c10_64, c11_64, c12_64, c13_64, c14_64, c15_64⟩ := checkOctetTopDown11Fast_sound b3 b4 b5 8 t8 t9 t10 t11 t12 t13 t14 t15 q1.2
  obtain ⟨c16_64, c17_64, c18_64, c19_64, c20_64, c21_64, c22_64, c23_64⟩ := checkOctetTopDown11Fast_sound b3 b4 b5 16 t16 t17 t18 t19 t20 t21 t22 t23 q2.2
  obtain ⟨c24_64, c25_64, c26_64, c27_64, c28_64, c29_64, c30_64, c31_64⟩ := checkOctetTopDown11Fast_sound b3 b4 b5 24 t24 t25 t26 t27 t28 t29 t30 t31 q3.2
  obtain ⟨c32_64, c33_64, c34_64, c35_64, c36_64, c37_64, c38_64, c39_64⟩ := checkOctetTopDown11Fast_sound b3 b4 b5 32 t32 t33 t34 t35 t36 t37 t38 t39 q4.2
  obtain ⟨c40_64, c41_64, c42_64, c43_64, c44_64, c45_64, c46_64, c47_64⟩ := checkOctetTopDown11Fast_sound b3 b4 b5 40 t40 t41 t42 t43 t44 t45 t46 t47 q5.2
  obtain ⟨c48_64, c49_64, c50_64, c51_64, c52_64, c53_64, c54_64, c55_64⟩ := checkOctetTopDown11Fast_sound b3 b4 b5 48 t48 t49 t50 t51 t52 t53 t54 t55 q6.2
  obtain ⟨c56_64, c57_64, c58_64, c59_64, c60_64, c61_64, c62_64, c63_64⟩ := checkOctetTopDown11Fast_sound b3 b4 b5 56 t56 t57 t58 t59 t60 t61 t62 t63 q7.2
  have c0_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (0 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 0 c0_64 c32_64
  have c1_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (1 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 1 c1_64 c33_64
  have c2_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (2 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 2 c2_64 c34_64
  have c3_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (3 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 3 c3_64 c35_64
  have c4_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (4 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 4 c4_64 c36_64
  have c5_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (5 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 5 c5_64 c37_64
  have c6_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (6 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 6 c6_64 c38_64
  have c7_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (7 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 7 c7_64 c39_64
  have c8_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (8 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 8 c8_64 c40_64
  have c9_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (9 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 9 c9_64 c41_64
  have c10_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (10 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 10 c10_64 c42_64
  have c11_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (11 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 11 c11_64 c43_64
  have c12_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (12 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 12 c12_64 c44_64
  have c13_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (13 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 13 c13_64 c45_64
  have c14_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (14 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 14 c14_64 c46_64
  have c15_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (15 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 15 c15_64 c47_64
  have c16_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (16 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 16 c16_64 c48_64
  have c17_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (17 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 17 c17_64 c49_64
  have c18_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (18 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 18 c18_64 c50_64
  have c19_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (19 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 19 c19_64 c51_64
  have c20_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (20 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 20 c20_64 c52_64
  have c21_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (21 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 21 c21_64 c53_64
  have c22_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (22 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 22 c22_64 c54_64
  have c23_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (23 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 23 c23_64 c55_64
  have c24_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (24 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 24 c24_64 c56_64
  have c25_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (25 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 25 c25_64 c57_64
  have c26_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (26 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 26 c26_64 c58_64
  have c27_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (27 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 27 c27_64 c59_64
  have c28_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (28 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 28 c28_64 c60_64
  have c29_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (29 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 29 c29_64 c61_64
  have c30_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (30 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 30 c30_64 c62_64
  have c31_32 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (31 + k * 32) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 32 31 c31_64 c63_64
  have c0_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (0 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 0 c0_32 c16_32
  have c1_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (1 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 1 c1_32 c17_32
  have c2_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (2 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 2 c2_32 c18_32
  have c3_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (3 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 3 c3_32 c19_32
  have c4_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (4 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 4 c4_32 c20_32
  have c5_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (5 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 5 c5_32 c21_32
  have c6_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (6 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 6 c6_32 c22_32
  have c7_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (7 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 7 c7_32 c23_32
  have c8_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (8 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 8 c8_32 c24_32
  have c9_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (9 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 9 c9_32 c25_32
  have c10_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (10 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 10 c10_32 c26_32
  have c11_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (11 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 11 c11_32 c27_32
  have c12_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (12 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 12 c12_32 c28_32
  have c13_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (13 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 13 c13_32 c29_32
  have c14_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (14 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 14 c14_32 c30_32
  have c15_16 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (15 + k * 16) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 16 15 c15_32 c31_32
  have c0_8 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (0 + k * 8) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 8 0 c0_16 c8_16
  have c1_8 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (1 + k * 8) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 8 1 c1_16 c9_16
  have c2_8 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (2 + k * 8) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 8 2 c2_16 c10_16
  have c3_8 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (3 + k * 8) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 8 3 c3_16 c11_16
  have c4_8 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (4 + k * 8) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 8 4 c4_16 c12_16
  have c5_8 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (5 + k * 8) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 8 5 c5_16 c13_16
  have c6_8 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (6 + k * 8) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 8 6 c6_16 c14_16
  have c7_8 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (7 + k * 8) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 8 7 c7_16 c15_16
  have c0_4 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (0 + k * 4) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 4 0 c0_8 c4_8
  have c1_4 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (1 + k * 4) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 4 1 c1_8 c5_8
  have c2_4 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (2 + k * 4) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 4 2 c2_8 c6_8
  have c3_4 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (3 + k * 4) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 4 3 c3_8 c7_8
  have c0_2 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (0 + k * 2) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 2 0 c0_4 c2_4
  have c1_2 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (1 + k * 2) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 2 1 c1_4 c3_4
  have c0_1 : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (0 + k * 1) := residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) 1 0 c0_2 c1_2
  intro n
  have hEq : n = 0 + n * 1 := by omega
  rw [hEq]; exact c0_1 n


set_option maxRecDepth 200000
set_option maxHeartbeats 0

def delta11TreeFFF0 : CertTree :=
  .split2 0 64 0 (.leaf 1 128 0 .oddProbe) (.split2 1 128 64 (.split2 2 256 64 (.leaf 3 512 64 .oddProbe) (.leaf 3 512 320 .oddProbe)) (.leaf 2 256 192 .oddProbe))

def delta11TreeFFF1 : CertTree :=
  .split2 0 64 1 (.leaf 1 128 1 .oddProbe) (.split2 1 128 65 (.leaf 2 256 65 .oddProbe) (.leaf 2 256 193 .gmCollision))

def delta11TreeFFF2 : CertTree :=
  .split2 0 64 2 (.leaf 1 128 2 .oddProbe) (.split2 1 128 66 (.leaf 2 256 66 .oddProbe) (.split2 2 256 194 (.leaf 3 512 194 .oddProbe) (.leaf 3 512 450 .oddProbe)))

def delta11TreeFFF3 : CertTree :=
  .split2 0 64 3 (.leaf 1 128 3 .oddProbe) (.split2 1 128 67 (.split2 2 256 67 (.leaf 3 512 67 .oddProbe) (.leaf 3 512 323 .oddProbe)) (.leaf 2 256 195 .oddProbe))

def delta11TreeFFF4 : CertTree :=
  .leaf 0 64 4 .oddProbe

def delta11TreeFFF5 : CertTree :=
  .leaf 0 64 5 .oddProbe

def delta11TreeFFF6 : CertTree :=
  .leaf 0 64 6 .oddProbe

def delta11TreeFFF7 : CertTree :=
  .split2 0 64 7 (.leaf 1 128 7 .oddProbe) (.leaf 1 128 71 .gmCollision)

def delta11TreeFFF8 : CertTree :=
  .leaf 0 64 8 .oddProbe

def delta11TreeFFF9 : CertTree :=
  .leaf 0 64 9 .oddProbe

def delta11TreeFFF10 : CertTree :=
  .split2 0 64 10 (.leaf 1 128 10 .gmCollision) (.leaf 1 128 74 .oddProbe)

def delta11TreeFFF11 : CertTree :=
  .leaf 0 64 11 .oddProbe

def delta11TreeFFF12 : CertTree :=
  .split2 0 64 12 (.split2 1 128 12 (.step1 2 256 12 (.leaf 3 256 12 .oddProbe)) (.leaf 2 256 140 .oddProbe)) (.leaf 1 128 76 .oddProbe)

def delta11TreeFFF13 : CertTree :=
  .split2 0 64 13 (.split2 1 128 13 (.leaf 2 256 13 .oddProbe) (.split2 2 256 141 (.split2 3 512 141 (.split2 4 1024 141 (.split2 5 2048 141 (.split2 6 4096 141 (.leaf 7 8192 141 .oddProbe) (.split2 7 8192 4237 (.leaf 8 16384 4237 .oddProbe) (.leaf 8 16384 12429 .oddProbe))) (.leaf 6 4096 2189 .gmCollision)) (.leaf 5 2048 1165 .oddProbe)) (.leaf 4 1024 653 .oddProbe)) (.split2 3 512 397 (.leaf 4 1024 397 .gmCollision) (.leaf 4 1024 909 .oddProbe)))) (.leaf 1 128 77 .oddProbe)

def delta11TreeFFF14 : CertTree :=
  .leaf 0 64 14 .oddProbe

def delta11TreeFFF15 : CertTree :=
  .leaf 0 64 15 .oddProbe

def delta11TreeFFF16 : CertTree :=
  .split2 0 64 16 (.leaf 1 128 16 .oddProbe) (.split2 1 128 80 (.leaf 2 256 80 .oddProbe) (.split2 2 256 208 (.split2 3 512 208 (.split2 4 1024 208 (.split2 5 2048 208 (.split2 6 4096 208 (.split2 7 8192 208 (.leaf 8 16384 208 .oddProbe) (.leaf 8 16384 8400 .gmCollision)) (.split2 7 8192 4304 (.split2 8 16384 4304 (.leaf 9 32768 4304 .oddProbe) (.split2 9 32768 20688 (.split2 10 65536 20688 (.split2 11 131072 20688 (.leaf 12 262144 20688 .oddProbe) (.leaf 12 262144 151760 .gmCollision)) (.leaf 11 131072 86224 .oddProbe)) (.split2 10 65536 53456 (.split2 11 131072 53456 (.leaf 12 262144 53456 .oddProbe) (.step1 12 262144 184528 (.leaf 13 262144 184528 .oddProbe))) (.leaf 11 131072 118992 .oddProbe)))) (.leaf 8 16384 12496 .oddProbe))) (.split2 6 4096 2256 (.leaf 7 8192 2256 .gmCollision) (.split2 7 8192 6352 (.split2 8 16384 6352 (.leaf 9 32768 6352 .oddProbe) (.split2 9 32768 22736 (.leaf 10 65536 22736 .oddProbe) (.leaf 10 65536 55504 .oddProbe))) (.leaf 8 16384 14544 .oddProbe)))) (.leaf 5 2048 1232 .oddProbe)) (.leaf 4 1024 720 .oddProbe)) (.split2 3 512 464 (.split2 4 1024 464 (.split2 5 2048 464 (.split2 6 4096 464 (.leaf 7 8192 464 .oddProbe) (.leaf 7 8192 4560 .oddProbe)) (.split2 6 4096 2512 (.leaf 7 8192 2512 .oddProbe) (.leaf 7 8192 6608 .oddProbe))) (.leaf 5 2048 1488 .oddProbe)) (.leaf 4 1024 976 .oddProbe))))

def delta11TreeFFF17 : CertTree :=
  .split2 0 64 17 (.leaf 1 128 17 .oddProbe) (.split2 1 128 81 (.leaf 2 256 81 .oddProbe) (.split2 2 256 209 (.leaf 3 512 209 .oddProbe) (.leaf 3 512 465 .oddProbe)))

def delta11TreeFFF18 : CertTree :=
  .split2 0 64 18 (.leaf 1 128 18 .gmCollision) (.leaf 1 128 82 .oddProbe)

def delta11TreeFFF19 : CertTree :=
  .split2 0 64 19 (.split2 1 128 19 (.leaf 2 256 19 .oddProbe) (.step1 2 256 147 (.leaf 3 256 147 .gmCollision))) (.leaf 1 128 83 .oddProbe)

def delta11TreeFFF20 : CertTree :=
  .split2 0 64 20 (.leaf 1 128 20 .oddProbe) (.split2 1 128 84 (.split2 2 256 84 (.leaf 3 512 84 .oddProbe) (.leaf 3 512 340 .oddProbe)) (.leaf 2 256 212 .oddProbe))

def delta11TreeFFF21 : CertTree :=
  .split2 0 64 21 (.leaf 1 128 21 .oddProbe) (.split2 1 128 85 (.step1 2 256 85 (.leaf 3 256 85 .oddProbe)) (.leaf 2 256 213 .oddProbe))

def delta11TreeFFF22 : CertTree :=
  .split2 0 64 22 (.leaf 1 128 22 .gmCollision) (.leaf 1 128 86 .oddProbe)

def delta11TreeFFF23 : CertTree :=
  .leaf 0 64 23 .oddProbe

def delta11TreeFFF24 : CertTree :=
  .leaf 0 64 24 .oddProbe

def delta11TreeFFF25 : CertTree :=
  .leaf 0 64 25 .oddProbe

def delta11TreeFFF26 : CertTree :=
  .split2 0 64 26 (.leaf 1 128 26 .oddProbe) (.leaf 1 128 90 .gmCollision)

def delta11TreeFFF27 : CertTree :=
  .split2 0 64 27 (.leaf 1 128 27 .oddProbe) (.split2 1 128 91 (.leaf 2 256 91 .oddProbe) (.split2 2 256 219 (.split2 3 512 219 (.split2 4 1024 219 (.split2 5 2048 219 (.leaf 6 4096 219 .gmCollision) (.leaf 6 4096 2267 .oddProbe)) (.leaf 5 2048 1243 .oddProbe)) (.leaf 4 1024 731 .oddProbe)) (.leaf 3 512 475 .gmCollision)))

def delta11TreeFFF28 : CertTree :=
  .split2 0 64 28 (.leaf 1 128 28 .oddProbe) (.leaf 1 128 92 .gmCollision)

def delta11TreeFFF29 : CertTree :=
  .split2 0 64 29 (.leaf 1 128 29 .oddProbe) (.split2 1 128 93 (.split2 2 256 93 (.leaf 3 512 93 .oddProbe) (.leaf 3 512 349 .oddProbe)) (.leaf 2 256 221 .oddProbe))

def delta11TreeFFF30 : CertTree :=
  .split2 0 64 30 (.leaf 1 128 30 .oddProbe) (.leaf 1 128 94 .gmCollision)

def delta11TreeFFF31 : CertTree :=
  .split2 0 64 31 (.leaf 1 128 31 .oddProbe) (.split2 1 128 95 (.leaf 2 256 95 .oddProbe) (.split2 2 256 223 (.leaf 3 512 223 .oddProbe) (.leaf 3 512 479 .oddProbe)))

def delta11TreeFFF32 : CertTree :=
  .split2 0 64 32 (.leaf 1 128 32 .oddProbe) (.leaf 1 128 96 .gmCollision)

def delta11TreeFFF33 : CertTree :=
  .split2 0 64 33 (.leaf 1 128 33 .oddProbe) (.split2 1 128 97 (.split2 2 256 97 (.split2 3 512 97 (.leaf 4 1024 97 .oddProbe) (.step1 4 1024 609 (.leaf 5 1024 609 .oddProbe))) (.split2 3 512 353 (.leaf 4 1024 353 .oddProbe) (.step1 4 1024 865 (.leaf 5 1024 865 .oddProbe)))) (.leaf 2 256 225 .oddProbe))

def delta11TreeFFF34 : CertTree :=
  .split2 0 64 34 (.leaf 1 128 34 .oddProbe) (.leaf 1 128 98 .gmCollision)

def delta11TreeFFF35 : CertTree :=
  .split2 0 64 35 (.leaf 1 128 35 .oddProbe) (.split2 1 128 99 (.leaf 2 256 99 .oddProbe) (.split2 2 256 227 (.leaf 3 512 227 .gmCollision) (.split2 3 512 483 (.split2 4 1024 483 (.leaf 5 2048 483 .oddProbe) (.split2 5 2048 1507 (.step1 6 4096 1507 (.step1 7 4096 1507 (.leaf 8 4096 1507 .oddProbe))) (.step1 6 4096 3555 (.leaf 7 4096 3555 .oddProbe)))) (.leaf 4 1024 995 .oddProbe))))

def delta11TreeFFF36 : CertTree :=
  .leaf 0 64 36 .oddProbe

def delta11TreeFFF37 : CertTree :=
  .leaf 0 64 37 .oddProbe

def delta11TreeFFF38 : CertTree :=
  .leaf 0 64 38 .oddProbe

def delta11TreeFFF39 : CertTree :=
  .split2 0 64 39 (.split2 1 128 39 (.leaf 2 256 39 .oddProbe) (.split2 2 256 167 (.split2 3 512 167 (.split2 4 1024 167 (.leaf 5 2048 167 .gmCollision) (.leaf 5 2048 1191 .oddProbe)) (.leaf 4 1024 679 .oddProbe)) (.split2 3 512 423 (.split2 4 1024 423 (.leaf 5 2048 423 .oddProbe) (.split2 5 2048 1447 (.step1 6 4096 1447 (.leaf 7 4096 1447 .oddProbe)) (.leaf 6 4096 3495 .oddProbe))) (.leaf 4 1024 935 .oddProbe)))) (.leaf 1 128 103 .oddProbe)

def delta11TreeFFF40 : CertTree :=
  .leaf 0 64 40 .oddProbe

def delta11TreeFFF41 : CertTree :=
  .leaf 0 64 41 .oddProbe

def delta11TreeFFF42 : CertTree :=
  .split2 0 64 42 (.leaf 1 128 42 .oddProbe) (.split2 1 128 106 (.leaf 2 256 106 .oddProbe) (.split2 2 256 234 (.leaf 3 512 234 .oddProbe) (.leaf 3 512 490 .oddProbe)))

def delta11TreeFFF43 : CertTree :=
  .leaf 0 64 43 .oddProbe

def delta11TreeFFF44 : CertTree :=
  .split2 0 64 44 (.leaf 1 128 44 .gmCollision) (.leaf 1 128 108 .oddProbe)

def delta11TreeFFF45 : CertTree :=
  .split2 0 64 45 (.split2 1 128 45 (.split2 2 256 45 (.leaf 3 512 45 .oddProbe) (.leaf 3 512 301 .oddProbe)) (.leaf 2 256 173 .oddProbe)) (.leaf 1 128 109 .oddProbe)

def delta11TreeFFF46 : CertTree :=
  .leaf 0 64 46 .oddProbe

def delta11TreeFFF47 : CertTree :=
  .leaf 0 64 47 .oddProbe

def delta11TreeFFF48 : CertTree :=
  .split2 0 64 48 (.leaf 1 128 48 .oddProbe) (.split2 1 128 112 (.split2 2 256 112 (.leaf 3 512 112 .oddProbe) (.leaf 3 512 368 .oddProbe)) (.leaf 2 256 240 .oddProbe))

def delta11TreeFFF49 : CertTree :=
  .split2 0 64 49 (.leaf 1 128 49 .oddProbe) (.leaf 1 128 113 .gmCollision)

def delta11TreeFFF50 : CertTree :=
  .split2 0 64 50 (.leaf 1 128 50 .oddProbe) (.split2 1 128 114 (.leaf 2 256 114 .oddProbe) (.step1 2 256 242 (.leaf 3 256 242 .gmCollision)))

def delta11TreeFFF51 : CertTree :=
  .split2 0 64 51 (.leaf 1 128 51 .gmCollision) (.leaf 1 128 115 .oddProbe)

def delta11TreeFFF52 : CertTree :=
  .split2 0 64 52 (.split2 1 128 52 (.leaf 2 256 52 .oddProbe) (.leaf 2 256 180 .gmCollision)) (.leaf 1 128 116 .oddProbe)

def delta11TreeFFF53 : CertTree :=
  .split2 0 64 53 (.leaf 1 128 53 .oddProbe) (.leaf 1 128 117 .gmCollision)

def delta11TreeFFF54 : CertTree :=
  .split2 0 64 54 (.leaf 1 128 54 .oddProbe) (.split2 1 128 118 (.step1 2 256 118 (.split2 3 256 118 (.leaf 4 512 118 .oddProbe) (.split2 4 512 374 (.leaf 5 1024 374 .oddProbe) (.split2 5 1024 886 (.leaf 6 2048 886 .gmCollision) (.split2 6 2048 1910 (.step1 7 4096 1910 (.leaf 8 4096 1910 .oddProbe)) (.leaf 7 4096 3958 .oddProbe)))))) (.leaf 2 256 246 .oddProbe))

def delta11TreeFFF55 : CertTree :=
  .leaf 0 64 55 .oddProbe

def delta11TreeFFF56 : CertTree :=
  .leaf 0 64 56 .oddProbe

def delta11TreeFFF57 : CertTree :=
  .leaf 0 64 57 .oddProbe

def delta11TreeFFF58 : CertTree :=
  .split2 0 64 58 (.split2 1 128 58 (.leaf 2 256 58 .oddProbe) (.split2 2 256 186 (.leaf 3 512 186 .oddProbe) (.leaf 3 512 442 .oddProbe))) (.leaf 1 128 122 .oddProbe)

def delta11TreeFFF59 : CertTree :=
  .split2 0 64 59 (.split2 1 128 59 (.split2 2 256 59 (.leaf 3 512 59 .oddProbe) (.leaf 3 512 315 .oddProbe)) (.leaf 2 256 187 .oddProbe)) (.leaf 1 128 123 .oddProbe)

def delta11TreeFFF60 : CertTree :=
  .split2 0 64 60 (.split2 1 128 60 (.split2 2 256 60 (.split2 3 512 60 (.split2 4 1024 60 (.leaf 5 2048 60 .oddProbe) (.step1 5 2048 1084 (.leaf 6 2048 1084 .oddProbe))) (.leaf 4 1024 572 .oddProbe)) (.split2 3 512 316 (.leaf 4 1024 316 .gmCollision) (.leaf 4 1024 828 .oddProbe))) (.leaf 2 256 188 .oddProbe)) (.leaf 1 128 124 .oddProbe)

def delta11TreeFFF61 : CertTree :=
  .split2 0 64 61 (.split2 1 128 61 (.leaf 2 256 61 .oddProbe) (.leaf 2 256 189 .gmCollision)) (.leaf 1 128 125 .oddProbe)

def delta11TreeFFF62 : CertTree :=
  .split2 0 64 62 (.split2 1 128 62 (.leaf 2 256 62 .oddProbe) (.split2 2 256 190 (.split2 3 512 190 (.leaf 4 1024 190 .oddProbe) (.split2 4 1024 702 (.split2 5 2048 702 (.leaf 6 4096 702 .oddProbe) (.step1 6 4096 2750 (.leaf 7 4096 2750 .oddProbe))) (.leaf 5 2048 1726 .oddProbe))) (.split2 3 512 446 (.split2 4 1024 446 (.leaf 5 2048 446 .oddProbe) (.leaf 5 2048 1470 .gmCollision)) (.leaf 4 1024 958 .oddProbe)))) (.leaf 1 128 126 .oddProbe)

def delta11TreeFFF63 : CertTree :=
  .split2 0 64 63 (.split2 1 128 63 (.split2 2 256 63 (.split2 3 512 63 (.split2 4 1024 63 (.leaf 5 2048 63 .oddProbe) (.split2 5 2048 1087 (.leaf 6 4096 1087 .oddProbe) (.leaf 6 4096 3135 .oddProbe))) (.leaf 4 1024 575 .oddProbe)) (.split2 3 512 319 (.leaf 4 1024 319 .oddProbe) (.split2 4 1024 831 (.split2 5 2048 831 (.leaf 6 4096 831 .oddProbe) (.leaf 6 4096 2879 .oddProbe)) (.leaf 5 2048 1855 .oddProbe)))) (.leaf 2 256 191 .oddProbe)) (.leaf 1 128 127 .oddProbe)

theorem delta11_forestFFF_node_count_eq_379 :
    treeNodeCount delta11TreeFFF0 +
    treeNodeCount delta11TreeFFF1 +
    treeNodeCount delta11TreeFFF2 +
    treeNodeCount delta11TreeFFF3 +
    treeNodeCount delta11TreeFFF4 +
    treeNodeCount delta11TreeFFF5 +
    treeNodeCount delta11TreeFFF6 +
    treeNodeCount delta11TreeFFF7 +
    treeNodeCount delta11TreeFFF8 +
    treeNodeCount delta11TreeFFF9 +
    treeNodeCount delta11TreeFFF10 +
    treeNodeCount delta11TreeFFF11 +
    treeNodeCount delta11TreeFFF12 +
    treeNodeCount delta11TreeFFF13 +
    treeNodeCount delta11TreeFFF14 +
    treeNodeCount delta11TreeFFF15 +
    treeNodeCount delta11TreeFFF16 +
    treeNodeCount delta11TreeFFF17 +
    treeNodeCount delta11TreeFFF18 +
    treeNodeCount delta11TreeFFF19 +
    treeNodeCount delta11TreeFFF20 +
    treeNodeCount delta11TreeFFF21 +
    treeNodeCount delta11TreeFFF22 +
    treeNodeCount delta11TreeFFF23 +
    treeNodeCount delta11TreeFFF24 +
    treeNodeCount delta11TreeFFF25 +
    treeNodeCount delta11TreeFFF26 +
    treeNodeCount delta11TreeFFF27 +
    treeNodeCount delta11TreeFFF28 +
    treeNodeCount delta11TreeFFF29 +
    treeNodeCount delta11TreeFFF30 +
    treeNodeCount delta11TreeFFF31 +
    treeNodeCount delta11TreeFFF32 +
    treeNodeCount delta11TreeFFF33 +
    treeNodeCount delta11TreeFFF34 +
    treeNodeCount delta11TreeFFF35 +
    treeNodeCount delta11TreeFFF36 +
    treeNodeCount delta11TreeFFF37 +
    treeNodeCount delta11TreeFFF38 +
    treeNodeCount delta11TreeFFF39 +
    treeNodeCount delta11TreeFFF40 +
    treeNodeCount delta11TreeFFF41 +
    treeNodeCount delta11TreeFFF42 +
    treeNodeCount delta11TreeFFF43 +
    treeNodeCount delta11TreeFFF44 +
    treeNodeCount delta11TreeFFF45 +
    treeNodeCount delta11TreeFFF46 +
    treeNodeCount delta11TreeFFF47 +
    treeNodeCount delta11TreeFFF48 +
    treeNodeCount delta11TreeFFF49 +
    treeNodeCount delta11TreeFFF50 +
    treeNodeCount delta11TreeFFF51 +
    treeNodeCount delta11TreeFFF52 +
    treeNodeCount delta11TreeFFF53 +
    treeNodeCount delta11TreeFFF54 +
    treeNodeCount delta11TreeFFF55 +
    treeNodeCount delta11TreeFFF56 +
    treeNodeCount delta11TreeFFF57 +
    treeNodeCount delta11TreeFFF58 +
    treeNodeCount delta11TreeFFF59 +
    treeNodeCount delta11TreeFFF60 +
    treeNodeCount delta11TreeFFF61 +
    treeNodeCount delta11TreeFFF62 +
    treeNodeCount delta11TreeFFF63 = 379 := rfl

theorem delta11_forestFFF_oct0_sem_valid :
    checkOctetTopDown11Fast false false false 0
      delta11TreeFFF0 delta11TreeFFF1 delta11TreeFFF2 delta11TreeFFF3 delta11TreeFFF4 delta11TreeFFF5 delta11TreeFFF6 delta11TreeFFF7 = true := by
  decide

theorem delta11_forestFFF_oct1_sem_valid :
    checkOctetTopDown11Fast false false false 8
      delta11TreeFFF8 delta11TreeFFF9 delta11TreeFFF10 delta11TreeFFF11 delta11TreeFFF12 delta11TreeFFF13 delta11TreeFFF14 delta11TreeFFF15 = true := by
  decide

theorem delta11_forestFFF_oct2_sem_valid :
    checkOctetTopDown11Fast false false false 16
      delta11TreeFFF16 delta11TreeFFF17 delta11TreeFFF18 delta11TreeFFF19 delta11TreeFFF20 delta11TreeFFF21 delta11TreeFFF22 delta11TreeFFF23 = true := by
  decide

theorem delta11_forestFFF_oct3_sem_valid :
    checkOctetTopDown11Fast false false false 24
      delta11TreeFFF24 delta11TreeFFF25 delta11TreeFFF26 delta11TreeFFF27 delta11TreeFFF28 delta11TreeFFF29 delta11TreeFFF30 delta11TreeFFF31 = true := by
  decide

theorem delta11_forestFFF_oct4_sem_valid :
    checkOctetTopDown11Fast false false false 32
      delta11TreeFFF32 delta11TreeFFF33 delta11TreeFFF34 delta11TreeFFF35 delta11TreeFFF36 delta11TreeFFF37 delta11TreeFFF38 delta11TreeFFF39 = true := by
  decide

theorem delta11_forestFFF_oct5_sem_valid :
    checkOctetTopDown11Fast false false false 40
      delta11TreeFFF40 delta11TreeFFF41 delta11TreeFFF42 delta11TreeFFF43 delta11TreeFFF44 delta11TreeFFF45 delta11TreeFFF46 delta11TreeFFF47 = true := by
  decide

theorem delta11_forestFFF_oct6_sem_valid :
    checkOctetTopDown11Fast false false false 48
      delta11TreeFFF48 delta11TreeFFF49 delta11TreeFFF50 delta11TreeFFF51 delta11TreeFFF52 delta11TreeFFF53 delta11TreeFFF54 delta11TreeFFF55 = true := by
  decide

theorem delta11_forestFFF_oct7_sem_valid :
    checkOctetTopDown11Fast false false false 56
      delta11TreeFFF56 delta11TreeFFF57 delta11TreeFFF58 delta11TreeFFF59 delta11TreeFFF60 delta11TreeFFF61 delta11TreeFFF62 delta11TreeFFF63 = true := by
  decide

theorem delta11_forestFFF_sem_valid :
    checkMod64ForestTopDown11Fast false false false
      delta11TreeFFF0 delta11TreeFFF1 delta11TreeFFF2 delta11TreeFFF3
      delta11TreeFFF4 delta11TreeFFF5 delta11TreeFFF6 delta11TreeFFF7
      delta11TreeFFF8 delta11TreeFFF9 delta11TreeFFF10 delta11TreeFFF11
      delta11TreeFFF12 delta11TreeFFF13 delta11TreeFFF14 delta11TreeFFF15
      delta11TreeFFF16 delta11TreeFFF17 delta11TreeFFF18 delta11TreeFFF19
      delta11TreeFFF20 delta11TreeFFF21 delta11TreeFFF22 delta11TreeFFF23
      delta11TreeFFF24 delta11TreeFFF25 delta11TreeFFF26 delta11TreeFFF27
      delta11TreeFFF28 delta11TreeFFF29 delta11TreeFFF30 delta11TreeFFF31
      delta11TreeFFF32 delta11TreeFFF33 delta11TreeFFF34 delta11TreeFFF35
      delta11TreeFFF36 delta11TreeFFF37 delta11TreeFFF38 delta11TreeFFF39
      delta11TreeFFF40 delta11TreeFFF41 delta11TreeFFF42 delta11TreeFFF43
      delta11TreeFFF44 delta11TreeFFF45 delta11TreeFFF46 delta11TreeFFF47
      delta11TreeFFF48 delta11TreeFFF49 delta11TreeFFF50 delta11TreeFFF51
      delta11TreeFFF52 delta11TreeFFF53 delta11TreeFFF54 delta11TreeFFF55
      delta11TreeFFF56 delta11TreeFFF57 delta11TreeFFF58 delta11TreeFFF59
      delta11TreeFFF60 delta11TreeFFF61 delta11TreeFFF62 delta11TreeFFF63 = true := by
  unfold checkMod64ForestTopDown11Fast
  rw [delta11_forestFFF_oct0_sem_valid,
      delta11_forestFFF_oct1_sem_valid,
      delta11_forestFFF_oct2_sem_valid,
      delta11_forestFFF_oct3_sem_valid,
      delta11_forestFFF_oct4_sem_valid,
      delta11_forestFFF_oct5_sem_valid,
      delta11_forestFFF_oct6_sem_valid,
      delta11_forestFFF_oct7_sem_valid]
  rfl

theorem delta11_branch_FFF_complete_exclusion :
    ∀ n : Nat, ¬ Delta11SliceSurvivesBranch false false false n :=
  reusable_slice_certificate_topdown11_sound_mod64 false false false
      delta11TreeFFF0 delta11TreeFFF1 delta11TreeFFF2 delta11TreeFFF3
      delta11TreeFFF4 delta11TreeFFF5 delta11TreeFFF6 delta11TreeFFF7
      delta11TreeFFF8 delta11TreeFFF9 delta11TreeFFF10 delta11TreeFFF11
      delta11TreeFFF12 delta11TreeFFF13 delta11TreeFFF14 delta11TreeFFF15
      delta11TreeFFF16 delta11TreeFFF17 delta11TreeFFF18 delta11TreeFFF19
      delta11TreeFFF20 delta11TreeFFF21 delta11TreeFFF22 delta11TreeFFF23
      delta11TreeFFF24 delta11TreeFFF25 delta11TreeFFF26 delta11TreeFFF27
      delta11TreeFFF28 delta11TreeFFF29 delta11TreeFFF30 delta11TreeFFF31
      delta11TreeFFF32 delta11TreeFFF33 delta11TreeFFF34 delta11TreeFFF35
      delta11TreeFFF36 delta11TreeFFF37 delta11TreeFFF38 delta11TreeFFF39
      delta11TreeFFF40 delta11TreeFFF41 delta11TreeFFF42 delta11TreeFFF43
      delta11TreeFFF44 delta11TreeFFF45 delta11TreeFFF46 delta11TreeFFF47
      delta11TreeFFF48 delta11TreeFFF49 delta11TreeFFF50 delta11TreeFFF51
      delta11TreeFFF52 delta11TreeFFF53 delta11TreeFFF54 delta11TreeFFF55
      delta11TreeFFF56 delta11TreeFFF57 delta11TreeFFF58 delta11TreeFFF59
      delta11TreeFFF60 delta11TreeFFF61 delta11TreeFFF62 delta11TreeFFF63
    delta11_forestFFF_sem_valid

def delta11TreeFFT0 : CertTree :=
  .leaf 0 64 0 .oddProbe

def delta11TreeFFT1 : CertTree :=
  .leaf 0 64 1 .gmCollision

def delta11TreeFFT2 : CertTree :=
  .leaf 0 64 2 .gmCollision

def delta11TreeFFT3 : CertTree :=
  .leaf 0 64 3 .oddProbe

def delta11TreeFFT4 : CertTree :=
  .leaf 0 64 4 .oddProbe

def delta11TreeFFT5 : CertTree :=
  .leaf 0 64 5 .gmCollision

def delta11TreeFFT6 : CertTree :=
  .leaf 0 64 6 .gmCollision

def delta11TreeFFT7 : CertTree :=
  .split2 0 64 7 (.step1 1 128 7 (.leaf 2 128 7 .oddProbe)) (.leaf 1 128 71 .oddProbe)

def delta11TreeFFT8 : CertTree :=
  .leaf 0 64 8 .gmCollision

def delta11TreeFFT9 : CertTree :=
  .split2 0 64 9 (.leaf 1 128 9 .oddProbe) (.step1 1 128 73 (.split2 2 128 73 (.leaf 3 256 73 .gmCollision) (.leaf 3 256 201 .oddProbe)))

def delta11TreeFFT10 : CertTree :=
  .leaf 0 64 10 .gmCollision

def delta11TreeFFT11 : CertTree :=
  .split2 0 64 11 (.step1 1 128 11 (.leaf 2 128 11 .gmCollision)) (.leaf 1 128 75 .oddProbe)

def delta11TreeFFT12 : CertTree :=
  .leaf 0 64 12 .gmCollision

def delta11TreeFFT13 : CertTree :=
  .leaf 0 64 13 .oddProbe

def delta11TreeFFT14 : CertTree :=
  .leaf 0 64 14 .oddProbe

def delta11TreeFFT15 : CertTree :=
  .leaf 0 64 15 .gmCollision

def delta11TreeFFT16 : CertTree :=
  .leaf 0 64 16 .gmCollision

def delta11TreeFFT17 : CertTree :=
  .leaf 0 64 17 .oddProbe

def delta11TreeFFT18 : CertTree :=
  .leaf 0 64 18 .oddProbe

def delta11TreeFFT19 : CertTree :=
  .split2 0 64 19 (.leaf 1 128 19 .oddProbe) (.step1 1 128 83 (.leaf 2 128 83 .oddProbe))

def delta11TreeFFT20 : CertTree :=
  .leaf 0 64 20 .oddProbe

def delta11TreeFFT21 : CertTree :=
  .leaf 0 64 21 .gmCollision

def delta11TreeFFT22 : CertTree :=
  .leaf 0 64 22 .gmCollision

def delta11TreeFFT23 : CertTree :=
  .leaf 0 64 23 .gmCollision

def delta11TreeFFT24 : CertTree :=
  .leaf 0 64 24 .oddProbe

def delta11TreeFFT25 : CertTree :=
  .leaf 0 64 25 .oddProbe

def delta11TreeFFT26 : CertTree :=
  .leaf 0 64 26 .oddProbe

def delta11TreeFFT27 : CertTree :=
  .leaf 0 64 27 .gmCollision

def delta11TreeFFT28 : CertTree :=
  .leaf 0 64 28 .oddProbe

def delta11TreeFFT29 : CertTree :=
  .split2 0 64 29 (.leaf 1 128 29 .oddProbe) (.step1 1 128 93 (.leaf 2 128 93 .oddProbe))

def delta11TreeFFT30 : CertTree :=
  .leaf 0 64 30 .oddProbe

def delta11TreeFFT31 : CertTree :=
  .leaf 0 64 31 .gmCollision

def delta11TreeFFT32 : CertTree :=
  .leaf 0 64 32 .oddProbe

def delta11TreeFFT33 : CertTree :=
  .split2 0 64 33 (.leaf 1 128 33 .oddProbe) (.step1 1 128 97 (.split2 2 128 97 (.leaf 3 256 97 .oddProbe) (.split4 3 256 225 (.leaf 4 1024 225 .oddProbe) (.leaf 4 1024 481 .gmCollision) (.leaf 4 1024 737 .oddProbe) (.split2 4 1024 993 (.leaf 5 2048 993 .oddProbe) (.leaf 5 2048 2017 .oddProbe)))))

def delta11TreeFFT34 : CertTree :=
  .split2 0 64 34 (.leaf 1 128 34 .oddProbe) (.step1 1 128 98 (.step1 2 128 98 (.split2 3 128 98 (.split4 4 256 98 (.step1 5 1024 98 (.leaf 6 1024 98 .oddProbe)) (.leaf 5 1024 354 .oddProbe) (.step1 5 1024 610 (.leaf 6 1024 610 .oddProbe)) (.leaf 5 1024 866 .oddProbe)) (.leaf 4 256 226 .oddProbe))))

def delta11TreeFFT35 : CertTree :=
  .leaf 0 64 35 .oddProbe

def delta11TreeFFT36 : CertTree :=
  .leaf 0 64 36 .oddProbe

def delta11TreeFFT37 : CertTree :=
  .split2 0 64 37 (.step1 1 128 37 (.step1 2 128 37 (.leaf 3 128 37 .oddProbe))) (.leaf 1 128 101 .oddProbe)

def delta11TreeFFT38 : CertTree :=
  .split2 0 64 38 (.step1 1 128 38 (.split2 2 128 38 (.split4 3 256 38 (.leaf 4 1024 38 .gmCollision) (.leaf 4 1024 294 .oddProbe) (.split2 4 1024 550 (.leaf 5 2048 550 .oddProbe) (.leaf 5 2048 1574 .oddProbe)) (.leaf 4 1024 806 .oddProbe)) (.leaf 3 256 166 .oddProbe))) (.leaf 1 128 102 .oddProbe)

def delta11TreeFFT39 : CertTree :=
  .leaf 0 64 39 .gmCollision

def delta11TreeFFT40 : CertTree :=
  .split2 0 64 40 (.leaf 1 128 40 .oddProbe) (.step1 1 128 104 (.split2 2 128 104 (.leaf 3 256 104 .gmCollision) (.leaf 3 256 232 .oddProbe)))

def delta11TreeFFT41 : CertTree :=
  .leaf 0 64 41 .gmCollision

def delta11TreeFFT42 : CertTree :=
  .split2 0 64 42 (.step1 1 128 42 (.leaf 2 128 42 .oddProbe)) (.leaf 1 128 106 .oddProbe)

def delta11TreeFFT43 : CertTree :=
  .leaf 0 64 43 .gmCollision

def delta11TreeFFT44 : CertTree :=
  .split2 0 64 44 (.leaf 1 128 44 .oddProbe) (.step1 1 128 108 (.leaf 2 128 108 .oddProbe))

def delta11TreeFFT45 : CertTree :=
  .leaf 0 64 45 .oddProbe

def delta11TreeFFT46 : CertTree :=
  .leaf 0 64 46 .oddProbe

def delta11TreeFFT47 : CertTree :=
  .split2 0 64 47 (.step1 1 128 47 (.step1 2 128 47 (.leaf 3 128 47 .oddProbe))) (.leaf 1 128 111 .oddProbe)

def delta11TreeFFT48 : CertTree :=
  .split2 0 64 48 (.step1 1 128 48 (.split2 2 128 48 (.leaf 3 256 48 .oddProbe) (.leaf 3 256 176 .gmCollision))) (.leaf 1 128 112 .oddProbe)

def delta11TreeFFT49 : CertTree :=
  .leaf 0 64 49 .oddProbe

def delta11TreeFFT50 : CertTree :=
  .leaf 0 64 50 .oddProbe

def delta11TreeFFT51 : CertTree :=
  .leaf 0 64 51 .gmCollision

def delta11TreeFFT52 : CertTree :=
  .leaf 0 64 52 .oddProbe

def delta11TreeFFT53 : CertTree :=
  .split2 0 64 53 (.step1 1 128 53 (.leaf 2 128 53 .oddProbe)) (.leaf 1 128 117 .oddProbe)

def delta11TreeFFT54 : CertTree :=
  .split2 0 64 54 (.step1 1 128 54 (.leaf 2 128 54 .oddProbe)) (.leaf 1 128 118 .oddProbe)

def delta11TreeFFT55 : CertTree :=
  .split2 0 64 55 (.step1 1 128 55 (.step1 2 128 55 (.step1 3 128 55 (.split2 4 128 55 (.leaf 5 256 55 .oddProbe) (.leaf 5 256 183 .oddProbe))))) (.leaf 1 128 119 .oddProbe)

def delta11TreeFFT56 : CertTree :=
  .leaf 0 64 56 .oddProbe

def delta11TreeFFT57 : CertTree :=
  .leaf 0 64 57 .oddProbe

def delta11TreeFFT58 : CertTree :=
  .leaf 0 64 58 .oddProbe

def delta11TreeFFT59 : CertTree :=
  .split2 0 64 59 (.step1 1 128 59 (.leaf 2 128 59 .oddProbe)) (.leaf 1 128 123 .oddProbe)

def delta11TreeFFT60 : CertTree :=
  .leaf 0 64 60 .oddProbe

def delta11TreeFFT61 : CertTree :=
  .leaf 0 64 61 .gmCollision

def delta11TreeFFT62 : CertTree :=
  .leaf 0 64 62 .oddProbe

def delta11TreeFFT63 : CertTree :=
  .split2 0 64 63 (.step1 1 128 63 (.leaf 2 128 63 .oddProbe)) (.leaf 1 128 127 .oddProbe)

theorem delta11_forestFFT_node_count_eq_158 :
    treeNodeCount delta11TreeFFT0 +
    treeNodeCount delta11TreeFFT1 +
    treeNodeCount delta11TreeFFT2 +
    treeNodeCount delta11TreeFFT3 +
    treeNodeCount delta11TreeFFT4 +
    treeNodeCount delta11TreeFFT5 +
    treeNodeCount delta11TreeFFT6 +
    treeNodeCount delta11TreeFFT7 +
    treeNodeCount delta11TreeFFT8 +
    treeNodeCount delta11TreeFFT9 +
    treeNodeCount delta11TreeFFT10 +
    treeNodeCount delta11TreeFFT11 +
    treeNodeCount delta11TreeFFT12 +
    treeNodeCount delta11TreeFFT13 +
    treeNodeCount delta11TreeFFT14 +
    treeNodeCount delta11TreeFFT15 +
    treeNodeCount delta11TreeFFT16 +
    treeNodeCount delta11TreeFFT17 +
    treeNodeCount delta11TreeFFT18 +
    treeNodeCount delta11TreeFFT19 +
    treeNodeCount delta11TreeFFT20 +
    treeNodeCount delta11TreeFFT21 +
    treeNodeCount delta11TreeFFT22 +
    treeNodeCount delta11TreeFFT23 +
    treeNodeCount delta11TreeFFT24 +
    treeNodeCount delta11TreeFFT25 +
    treeNodeCount delta11TreeFFT26 +
    treeNodeCount delta11TreeFFT27 +
    treeNodeCount delta11TreeFFT28 +
    treeNodeCount delta11TreeFFT29 +
    treeNodeCount delta11TreeFFT30 +
    treeNodeCount delta11TreeFFT31 +
    treeNodeCount delta11TreeFFT32 +
    treeNodeCount delta11TreeFFT33 +
    treeNodeCount delta11TreeFFT34 +
    treeNodeCount delta11TreeFFT35 +
    treeNodeCount delta11TreeFFT36 +
    treeNodeCount delta11TreeFFT37 +
    treeNodeCount delta11TreeFFT38 +
    treeNodeCount delta11TreeFFT39 +
    treeNodeCount delta11TreeFFT40 +
    treeNodeCount delta11TreeFFT41 +
    treeNodeCount delta11TreeFFT42 +
    treeNodeCount delta11TreeFFT43 +
    treeNodeCount delta11TreeFFT44 +
    treeNodeCount delta11TreeFFT45 +
    treeNodeCount delta11TreeFFT46 +
    treeNodeCount delta11TreeFFT47 +
    treeNodeCount delta11TreeFFT48 +
    treeNodeCount delta11TreeFFT49 +
    treeNodeCount delta11TreeFFT50 +
    treeNodeCount delta11TreeFFT51 +
    treeNodeCount delta11TreeFFT52 +
    treeNodeCount delta11TreeFFT53 +
    treeNodeCount delta11TreeFFT54 +
    treeNodeCount delta11TreeFFT55 +
    treeNodeCount delta11TreeFFT56 +
    treeNodeCount delta11TreeFFT57 +
    treeNodeCount delta11TreeFFT58 +
    treeNodeCount delta11TreeFFT59 +
    treeNodeCount delta11TreeFFT60 +
    treeNodeCount delta11TreeFFT61 +
    treeNodeCount delta11TreeFFT62 +
    treeNodeCount delta11TreeFFT63 = 158 := rfl

theorem delta11_forestFFT_oct0_sem_valid :
    checkOctetTopDown11Fast false false true 0
      delta11TreeFFT0 delta11TreeFFT1 delta11TreeFFT2 delta11TreeFFT3 delta11TreeFFT4 delta11TreeFFT5 delta11TreeFFT6 delta11TreeFFT7 = true := by
  decide

theorem delta11_forestFFT_oct1_sem_valid :
    checkOctetTopDown11Fast false false true 8
      delta11TreeFFT8 delta11TreeFFT9 delta11TreeFFT10 delta11TreeFFT11 delta11TreeFFT12 delta11TreeFFT13 delta11TreeFFT14 delta11TreeFFT15 = true := by
  decide

theorem delta11_forestFFT_oct2_sem_valid :
    checkOctetTopDown11Fast false false true 16
      delta11TreeFFT16 delta11TreeFFT17 delta11TreeFFT18 delta11TreeFFT19 delta11TreeFFT20 delta11TreeFFT21 delta11TreeFFT22 delta11TreeFFT23 = true := by
  decide

theorem delta11_forestFFT_oct3_sem_valid :
    checkOctetTopDown11Fast false false true 24
      delta11TreeFFT24 delta11TreeFFT25 delta11TreeFFT26 delta11TreeFFT27 delta11TreeFFT28 delta11TreeFFT29 delta11TreeFFT30 delta11TreeFFT31 = true := by
  decide

theorem delta11_forestFFT_oct4_sem_valid :
    checkOctetTopDown11Fast false false true 32
      delta11TreeFFT32 delta11TreeFFT33 delta11TreeFFT34 delta11TreeFFT35 delta11TreeFFT36 delta11TreeFFT37 delta11TreeFFT38 delta11TreeFFT39 = true := by
  decide

theorem delta11_forestFFT_oct5_sem_valid :
    checkOctetTopDown11Fast false false true 40
      delta11TreeFFT40 delta11TreeFFT41 delta11TreeFFT42 delta11TreeFFT43 delta11TreeFFT44 delta11TreeFFT45 delta11TreeFFT46 delta11TreeFFT47 = true := by
  decide

theorem delta11_forestFFT_oct6_sem_valid :
    checkOctetTopDown11Fast false false true 48
      delta11TreeFFT48 delta11TreeFFT49 delta11TreeFFT50 delta11TreeFFT51 delta11TreeFFT52 delta11TreeFFT53 delta11TreeFFT54 delta11TreeFFT55 = true := by
  decide

theorem delta11_forestFFT_oct7_sem_valid :
    checkOctetTopDown11Fast false false true 56
      delta11TreeFFT56 delta11TreeFFT57 delta11TreeFFT58 delta11TreeFFT59 delta11TreeFFT60 delta11TreeFFT61 delta11TreeFFT62 delta11TreeFFT63 = true := by
  decide

theorem delta11_forestFFT_sem_valid :
    checkMod64ForestTopDown11Fast false false true
      delta11TreeFFT0 delta11TreeFFT1 delta11TreeFFT2 delta11TreeFFT3
      delta11TreeFFT4 delta11TreeFFT5 delta11TreeFFT6 delta11TreeFFT7
      delta11TreeFFT8 delta11TreeFFT9 delta11TreeFFT10 delta11TreeFFT11
      delta11TreeFFT12 delta11TreeFFT13 delta11TreeFFT14 delta11TreeFFT15
      delta11TreeFFT16 delta11TreeFFT17 delta11TreeFFT18 delta11TreeFFT19
      delta11TreeFFT20 delta11TreeFFT21 delta11TreeFFT22 delta11TreeFFT23
      delta11TreeFFT24 delta11TreeFFT25 delta11TreeFFT26 delta11TreeFFT27
      delta11TreeFFT28 delta11TreeFFT29 delta11TreeFFT30 delta11TreeFFT31
      delta11TreeFFT32 delta11TreeFFT33 delta11TreeFFT34 delta11TreeFFT35
      delta11TreeFFT36 delta11TreeFFT37 delta11TreeFFT38 delta11TreeFFT39
      delta11TreeFFT40 delta11TreeFFT41 delta11TreeFFT42 delta11TreeFFT43
      delta11TreeFFT44 delta11TreeFFT45 delta11TreeFFT46 delta11TreeFFT47
      delta11TreeFFT48 delta11TreeFFT49 delta11TreeFFT50 delta11TreeFFT51
      delta11TreeFFT52 delta11TreeFFT53 delta11TreeFFT54 delta11TreeFFT55
      delta11TreeFFT56 delta11TreeFFT57 delta11TreeFFT58 delta11TreeFFT59
      delta11TreeFFT60 delta11TreeFFT61 delta11TreeFFT62 delta11TreeFFT63 = true := by
  unfold checkMod64ForestTopDown11Fast
  rw [delta11_forestFFT_oct0_sem_valid,
      delta11_forestFFT_oct1_sem_valid,
      delta11_forestFFT_oct2_sem_valid,
      delta11_forestFFT_oct3_sem_valid,
      delta11_forestFFT_oct4_sem_valid,
      delta11_forestFFT_oct5_sem_valid,
      delta11_forestFFT_oct6_sem_valid,
      delta11_forestFFT_oct7_sem_valid]
  rfl

theorem delta11_branch_FFT_complete_exclusion :
    ∀ n : Nat, ¬ Delta11SliceSurvivesBranch false false true n :=
  reusable_slice_certificate_topdown11_sound_mod64 false false true
      delta11TreeFFT0 delta11TreeFFT1 delta11TreeFFT2 delta11TreeFFT3
      delta11TreeFFT4 delta11TreeFFT5 delta11TreeFFT6 delta11TreeFFT7
      delta11TreeFFT8 delta11TreeFFT9 delta11TreeFFT10 delta11TreeFFT11
      delta11TreeFFT12 delta11TreeFFT13 delta11TreeFFT14 delta11TreeFFT15
      delta11TreeFFT16 delta11TreeFFT17 delta11TreeFFT18 delta11TreeFFT19
      delta11TreeFFT20 delta11TreeFFT21 delta11TreeFFT22 delta11TreeFFT23
      delta11TreeFFT24 delta11TreeFFT25 delta11TreeFFT26 delta11TreeFFT27
      delta11TreeFFT28 delta11TreeFFT29 delta11TreeFFT30 delta11TreeFFT31
      delta11TreeFFT32 delta11TreeFFT33 delta11TreeFFT34 delta11TreeFFT35
      delta11TreeFFT36 delta11TreeFFT37 delta11TreeFFT38 delta11TreeFFT39
      delta11TreeFFT40 delta11TreeFFT41 delta11TreeFFT42 delta11TreeFFT43
      delta11TreeFFT44 delta11TreeFFT45 delta11TreeFFT46 delta11TreeFFT47
      delta11TreeFFT48 delta11TreeFFT49 delta11TreeFFT50 delta11TreeFFT51
      delta11TreeFFT52 delta11TreeFFT53 delta11TreeFFT54 delta11TreeFFT55
      delta11TreeFFT56 delta11TreeFFT57 delta11TreeFFT58 delta11TreeFFT59
      delta11TreeFFT60 delta11TreeFFT61 delta11TreeFFT62 delta11TreeFFT63
    delta11_forestFFT_sem_valid

def delta11TreeFTF0 : CertTree :=
  .split2 0 64 0 (.leaf 1 128 0 .gmCollision) (.leaf 1 128 64 .oddProbe)

def delta11TreeFTF1 : CertTree :=
  .leaf 0 64 1 .oddProbe

def delta11TreeFTF2 : CertTree :=
  .split2 0 64 2 (.leaf 1 128 2 .oddProbe) (.step1 1 128 66 (.split2 2 128 66 (.split2 3 256 66 (.split4 4 512 66 (.step1 5 2048 66 (.split2 6 2048 66 (.leaf 7 4096 66 .oddProbe) (.split2 7 4096 2114 (.leaf 8 8192 2114 .oddProbe) (.step1 8 8192 6210 (.split2 9 8192 6210 (.leaf 10 16384 6210 .gmCollision) (.leaf 10 16384 14402 .oddProbe)))))) (.leaf 5 2048 578 .oddProbe) (.step1 5 2048 1090 (.leaf 6 2048 1090 .oddProbe)) (.leaf 5 2048 1602 .oddProbe)) (.leaf 4 512 322 .oddProbe)) (.leaf 3 256 194 .oddProbe)))

def delta11TreeFTF3 : CertTree :=
  .split2 0 64 3 (.leaf 1 128 3 .oddProbe) (.step1 1 128 67 (.leaf 2 128 67 .oddProbe))

def delta11TreeFTF4 : CertTree :=
  .leaf 0 64 4 .oddProbe

def delta11TreeFTF5 : CertTree :=
  .leaf 0 64 5 .oddProbe

def delta11TreeFTF6 : CertTree :=
  .leaf 0 64 6 .oddProbe

def delta11TreeFTF7 : CertTree :=
  .leaf 0 64 7 .oddProbe

def delta11TreeFTF8 : CertTree :=
  .leaf 0 64 8 .oddProbe

def delta11TreeFTF9 : CertTree :=
  .leaf 0 64 9 .oddProbe

def delta11TreeFTF10 : CertTree :=
  .leaf 0 64 10 .oddProbe

def delta11TreeFTF11 : CertTree :=
  .leaf 0 64 11 .oddProbe

def delta11TreeFTF12 : CertTree :=
  .leaf 0 64 12 .oddProbe

def delta11TreeFTF13 : CertTree :=
  .leaf 0 64 13 .oddProbe

def delta11TreeFTF14 : CertTree :=
  .split2 0 64 14 (.step1 1 128 14 (.leaf 2 128 14 .oddProbe)) (.leaf 1 128 78 .oddProbe)

def delta11TreeFTF15 : CertTree :=
  .leaf 0 64 15 .oddProbe

def delta11TreeFTF16 : CertTree :=
  .leaf 0 64 16 .oddProbe

def delta11TreeFTF17 : CertTree :=
  .leaf 0 64 17 .oddProbe

def delta11TreeFTF18 : CertTree :=
  .split2 0 64 18 (.step1 1 128 18 (.split2 2 128 18 (.leaf 3 256 18 .oddProbe) (.split2 3 256 146 (.leaf 4 512 146 .oddProbe) (.split4 4 512 402 (.leaf 5 2048 402 .gmCollision) (.leaf 5 2048 914 .oddProbe) (.split2 5 2048 1426 (.step1 6 4096 1426 (.split4 7 4096 1426 (.leaf 8 16384 1426 .oddProbe) (.step1 8 16384 5522 (.leaf 9 16384 5522 .oddProbe)) (.leaf 8 16384 9618 .oddProbe) (.step1 8 16384 13714 (.leaf 9 16384 13714 .oddProbe)))) (.step1 6 4096 3474 (.split4 7 4096 3474 (.step1 8 16384 3474 (.split4 9 16384 3474 (.leaf 10 65536 3474 .oddProbe) (.leaf 10 65536 19858 .gmCollision) (.leaf 10 65536 36242 .oddProbe) (.split2 10 65536 52626 (.leaf 11 131072 52626 .oddProbe) (.leaf 11 131072 118162 .oddProbe)))) (.leaf 8 16384 7570 .oddProbe) (.step1 8 16384 11666 (.leaf 9 16384 11666 .oddProbe)) (.leaf 8 16384 15762 .oddProbe)))) (.leaf 5 2048 1938 .oddProbe))))) (.leaf 1 128 82 .oddProbe)

def delta11TreeFTF19 : CertTree :=
  .leaf 0 64 19 .oddProbe

def delta11TreeFTF20 : CertTree :=
  .split2 0 64 20 (.step1 1 128 20 (.leaf 2 128 20 .oddProbe)) (.leaf 1 128 84 .oddProbe)

def delta11TreeFTF21 : CertTree :=
  .split2 0 64 21 (.leaf 1 128 21 .gmCollision) (.leaf 1 128 85 .oddProbe)

def delta11TreeFTF22 : CertTree :=
  .leaf 0 64 22 .oddProbe

def delta11TreeFTF23 : CertTree :=
  .leaf 0 64 23 .oddProbe

def delta11TreeFTF24 : CertTree :=
  .leaf 0 64 24 .oddProbe

def delta11TreeFTF25 : CertTree :=
  .leaf 0 64 25 .oddProbe

def delta11TreeFTF26 : CertTree :=
  .split2 0 64 26 (.leaf 1 128 26 .oddProbe) (.leaf 1 128 90 .gmCollision)

def delta11TreeFTF27 : CertTree :=
  .split2 0 64 27 (.leaf 1 128 27 .oddProbe) (.step1 1 128 91 (.leaf 2 128 91 .oddProbe))

def delta11TreeFTF28 : CertTree :=
  .split2 0 64 28 (.leaf 1 128 28 .oddProbe) (.leaf 1 128 92 .gmCollision)

def delta11TreeFTF29 : CertTree :=
  .leaf 0 64 29 .oddProbe

def delta11TreeFTF30 : CertTree :=
  .split2 0 64 30 (.leaf 1 128 30 .oddProbe) (.step1 1 128 94 (.split2 2 128 94 (.leaf 3 256 94 .oddProbe) (.leaf 3 256 222 .gmCollision)))

def delta11TreeFTF31 : CertTree :=
  .split2 0 64 31 (.leaf 1 128 31 .oddProbe) (.step1 1 128 95 (.split2 2 128 95 (.leaf 3 256 95 .oddProbe) (.split2 3 256 223 (.split4 4 512 223 (.leaf 5 2048 223 .oddProbe) (.split2 5 2048 735 (.step1 6 4096 735 (.split4 7 4096 735 (.leaf 8 16384 735 .oddProbe) (.step1 8 16384 4831 (.leaf 9 16384 4831 .gmCollision)) (.leaf 8 16384 8927 .oddProbe) (.step1 8 16384 13023 (.leaf 9 16384 13023 .oddProbe)))) (.leaf 6 4096 2783 .gmCollision)) (.leaf 5 2048 1247 .oddProbe) (.split2 5 2048 1759 (.leaf 6 4096 1759 .oddProbe) (.leaf 6 4096 3807 .oddProbe))) (.leaf 4 512 479 .oddProbe))))

def delta11TreeFTF32 : CertTree :=
  .split2 0 64 32 (.leaf 1 128 32 .oddProbe) (.step1 1 128 96 (.split2 2 128 96 (.leaf 3 256 96 .oddProbe) (.leaf 3 256 224 .oddProbe)))

def delta11TreeFTF33 : CertTree :=
  .leaf 0 64 33 .oddProbe

def delta11TreeFTF34 : CertTree :=
  .split2 0 64 34 (.leaf 1 128 34 .oddProbe) (.step1 1 128 98 (.split2 2 128 98 (.split2 3 256 98 (.leaf 4 512 98 .oddProbe) (.split4 4 512 354 (.leaf 5 2048 354 .oddProbe) (.step1 5 2048 866 (.leaf 6 2048 866 .oddProbe)) (.leaf 5 2048 1378 .oddProbe) (.leaf 5 2048 1890 .gmCollision))) (.leaf 3 256 226 .oddProbe)))

def delta11TreeFTF35 : CertTree :=
  .split2 0 64 35 (.leaf 1 128 35 .oddProbe) (.leaf 1 128 99 .gmCollision)

def delta11TreeFTF36 : CertTree :=
  .leaf 0 64 36 .oddProbe

def delta11TreeFTF37 : CertTree :=
  .leaf 0 64 37 .oddProbe

def delta11TreeFTF38 : CertTree :=
  .leaf 0 64 38 .oddProbe

def delta11TreeFTF39 : CertTree :=
  .leaf 0 64 39 .oddProbe

def delta11TreeFTF40 : CertTree :=
  .leaf 0 64 40 .oddProbe

def delta11TreeFTF41 : CertTree :=
  .leaf 0 64 41 .oddProbe

def delta11TreeFTF42 : CertTree :=
  .leaf 0 64 42 .oddProbe

def delta11TreeFTF43 : CertTree :=
  .leaf 0 64 43 .oddProbe

def delta11TreeFTF44 : CertTree :=
  .leaf 0 64 44 .oddProbe

def delta11TreeFTF45 : CertTree :=
  .leaf 0 64 45 .oddProbe

def delta11TreeFTF46 : CertTree :=
  .split2 0 64 46 (.step1 1 128 46 (.leaf 2 128 46 .oddProbe)) (.leaf 1 128 110 .oddProbe)

def delta11TreeFTF47 : CertTree :=
  .leaf 0 64 47 .oddProbe

def delta11TreeFTF48 : CertTree :=
  .leaf 0 64 48 .oddProbe

def delta11TreeFTF49 : CertTree :=
  .leaf 0 64 49 .oddProbe

def delta11TreeFTF50 : CertTree :=
  .split2 0 64 50 (.step1 1 128 50 (.split2 2 128 50 (.leaf 3 256 50 .oddProbe) (.split2 3 256 178 (.split4 4 512 178 (.leaf 5 2048 178 .oddProbe) (.split2 5 2048 690 (.step1 6 4096 690 (.split4 7 4096 690 (.step1 8 16384 690 (.split4 9 16384 690 (.leaf 10 65536 690 .oddProbe) (.split2 10 65536 17074 (.leaf 11 131072 17074 .oddProbe) (.leaf 11 131072 82610 .oddProbe)) (.leaf 10 65536 33458 .oddProbe) (.leaf 10 65536 49842 .gmCollision))) (.leaf 8 16384 4786 .oddProbe) (.leaf 8 16384 8882 .gmCollision) (.leaf 8 16384 12978 .oddProbe))) (.step1 6 4096 2738 (.leaf 7 4096 2738 .oddProbe))) (.leaf 5 2048 1202 .oddProbe) (.split2 5 2048 1714 (.leaf 6 4096 1714 .oddProbe) (.leaf 6 4096 3762 .oddProbe))) (.leaf 4 512 434 .oddProbe)))) (.leaf 1 128 114 .oddProbe)

def delta11TreeFTF51 : CertTree :=
  .leaf 0 64 51 .oddProbe

def delta11TreeFTF52 : CertTree :=
  .split2 0 64 52 (.leaf 1 128 52 .oddProbe) (.step1 1 128 116 (.leaf 2 128 116 .oddProbe))

def delta11TreeFTF53 : CertTree :=
  .split2 0 64 53 (.leaf 1 128 53 .oddProbe) (.step1 1 128 117 (.leaf 2 128 117 .gmCollision))

def delta11TreeFTF54 : CertTree :=
  .leaf 0 64 54 .oddProbe

def delta11TreeFTF55 : CertTree :=
  .leaf 0 64 55 .oddProbe

def delta11TreeFTF56 : CertTree :=
  .leaf 0 64 56 .oddProbe

def delta11TreeFTF57 : CertTree :=
  .leaf 0 64 57 .oddProbe

def delta11TreeFTF58 : CertTree :=
  .split2 0 64 58 (.step1 1 128 58 (.leaf 2 128 58 .oddProbe)) (.leaf 1 128 122 .oddProbe)

def delta11TreeFTF59 : CertTree :=
  .split2 0 64 59 (.step1 1 128 59 (.leaf 2 128 59 .oddProbe)) (.leaf 1 128 123 .oddProbe)

def delta11TreeFTF60 : CertTree :=
  .split2 0 64 60 (.step1 1 128 60 (.split2 2 128 60 (.split2 3 256 60 (.leaf 4 512 60 .oddProbe) (.leaf 4 512 316 .gmCollision)) (.split2 3 256 188 (.leaf 4 512 188 .oddProbe) (.split2 4 512 444 (.split2 5 1024 444 (.leaf 6 2048 444 .oddProbe) (.leaf 6 2048 1468 .oddProbe)) (.leaf 5 1024 956 .oddProbe))))) (.leaf 1 128 124 .oddProbe)

def delta11TreeFTF61 : CertTree :=
  .leaf 0 64 61 .oddProbe

def delta11TreeFTF62 : CertTree :=
  .split2 0 64 62 (.step1 1 128 62 (.split2 2 128 62 (.leaf 3 256 62 .oddProbe) (.leaf 3 256 190 .gmCollision))) (.leaf 1 128 126 .oddProbe)

def delta11TreeFTF63 : CertTree :=
  .split2 0 64 63 (.leaf 1 128 63 .oddProbe) (.step1 1 128 127 (.split2 2 128 127 (.leaf 3 256 127 .oddProbe) (.split2 3 256 255 (.split4 4 512 255 (.split2 5 2048 255 (.leaf 6 4096 255 .oddProbe) (.leaf 6 4096 2303 .oddProbe)) (.leaf 5 2048 767 .oddProbe) (.split2 5 2048 1279 (.leaf 6 4096 1279 .oddProbe) (.leaf 6 4096 3327 .oddProbe)) (.leaf 5 2048 1791 .oddProbe)) (.leaf 4 512 511 .oddProbe))))

theorem delta11_forestFTF_node_count_eq_259 :
    treeNodeCount delta11TreeFTF0 +
    treeNodeCount delta11TreeFTF1 +
    treeNodeCount delta11TreeFTF2 +
    treeNodeCount delta11TreeFTF3 +
    treeNodeCount delta11TreeFTF4 +
    treeNodeCount delta11TreeFTF5 +
    treeNodeCount delta11TreeFTF6 +
    treeNodeCount delta11TreeFTF7 +
    treeNodeCount delta11TreeFTF8 +
    treeNodeCount delta11TreeFTF9 +
    treeNodeCount delta11TreeFTF10 +
    treeNodeCount delta11TreeFTF11 +
    treeNodeCount delta11TreeFTF12 +
    treeNodeCount delta11TreeFTF13 +
    treeNodeCount delta11TreeFTF14 +
    treeNodeCount delta11TreeFTF15 +
    treeNodeCount delta11TreeFTF16 +
    treeNodeCount delta11TreeFTF17 +
    treeNodeCount delta11TreeFTF18 +
    treeNodeCount delta11TreeFTF19 +
    treeNodeCount delta11TreeFTF20 +
    treeNodeCount delta11TreeFTF21 +
    treeNodeCount delta11TreeFTF22 +
    treeNodeCount delta11TreeFTF23 +
    treeNodeCount delta11TreeFTF24 +
    treeNodeCount delta11TreeFTF25 +
    treeNodeCount delta11TreeFTF26 +
    treeNodeCount delta11TreeFTF27 +
    treeNodeCount delta11TreeFTF28 +
    treeNodeCount delta11TreeFTF29 +
    treeNodeCount delta11TreeFTF30 +
    treeNodeCount delta11TreeFTF31 +
    treeNodeCount delta11TreeFTF32 +
    treeNodeCount delta11TreeFTF33 +
    treeNodeCount delta11TreeFTF34 +
    treeNodeCount delta11TreeFTF35 +
    treeNodeCount delta11TreeFTF36 +
    treeNodeCount delta11TreeFTF37 +
    treeNodeCount delta11TreeFTF38 +
    treeNodeCount delta11TreeFTF39 +
    treeNodeCount delta11TreeFTF40 +
    treeNodeCount delta11TreeFTF41 +
    treeNodeCount delta11TreeFTF42 +
    treeNodeCount delta11TreeFTF43 +
    treeNodeCount delta11TreeFTF44 +
    treeNodeCount delta11TreeFTF45 +
    treeNodeCount delta11TreeFTF46 +
    treeNodeCount delta11TreeFTF47 +
    treeNodeCount delta11TreeFTF48 +
    treeNodeCount delta11TreeFTF49 +
    treeNodeCount delta11TreeFTF50 +
    treeNodeCount delta11TreeFTF51 +
    treeNodeCount delta11TreeFTF52 +
    treeNodeCount delta11TreeFTF53 +
    treeNodeCount delta11TreeFTF54 +
    treeNodeCount delta11TreeFTF55 +
    treeNodeCount delta11TreeFTF56 +
    treeNodeCount delta11TreeFTF57 +
    treeNodeCount delta11TreeFTF58 +
    treeNodeCount delta11TreeFTF59 +
    treeNodeCount delta11TreeFTF60 +
    treeNodeCount delta11TreeFTF61 +
    treeNodeCount delta11TreeFTF62 +
    treeNodeCount delta11TreeFTF63 = 259 := rfl

theorem delta11_forestFTF_oct0_sem_valid :
    checkOctetTopDown11Fast false true false 0
      delta11TreeFTF0 delta11TreeFTF1 delta11TreeFTF2 delta11TreeFTF3 delta11TreeFTF4 delta11TreeFTF5 delta11TreeFTF6 delta11TreeFTF7 = true := by
  decide

theorem delta11_forestFTF_oct1_sem_valid :
    checkOctetTopDown11Fast false true false 8
      delta11TreeFTF8 delta11TreeFTF9 delta11TreeFTF10 delta11TreeFTF11 delta11TreeFTF12 delta11TreeFTF13 delta11TreeFTF14 delta11TreeFTF15 = true := by
  decide

theorem delta11_forestFTF_oct2_sem_valid :
    checkOctetTopDown11Fast false true false 16
      delta11TreeFTF16 delta11TreeFTF17 delta11TreeFTF18 delta11TreeFTF19 delta11TreeFTF20 delta11TreeFTF21 delta11TreeFTF22 delta11TreeFTF23 = true := by
  decide

theorem delta11_forestFTF_oct3_sem_valid :
    checkOctetTopDown11Fast false true false 24
      delta11TreeFTF24 delta11TreeFTF25 delta11TreeFTF26 delta11TreeFTF27 delta11TreeFTF28 delta11TreeFTF29 delta11TreeFTF30 delta11TreeFTF31 = true := by
  decide

theorem delta11_forestFTF_oct4_sem_valid :
    checkOctetTopDown11Fast false true false 32
      delta11TreeFTF32 delta11TreeFTF33 delta11TreeFTF34 delta11TreeFTF35 delta11TreeFTF36 delta11TreeFTF37 delta11TreeFTF38 delta11TreeFTF39 = true := by
  decide

theorem delta11_forestFTF_oct5_sem_valid :
    checkOctetTopDown11Fast false true false 40
      delta11TreeFTF40 delta11TreeFTF41 delta11TreeFTF42 delta11TreeFTF43 delta11TreeFTF44 delta11TreeFTF45 delta11TreeFTF46 delta11TreeFTF47 = true := by
  decide

theorem delta11_forestFTF_oct6_sem_valid :
    checkOctetTopDown11Fast false true false 48
      delta11TreeFTF48 delta11TreeFTF49 delta11TreeFTF50 delta11TreeFTF51 delta11TreeFTF52 delta11TreeFTF53 delta11TreeFTF54 delta11TreeFTF55 = true := by
  decide

theorem delta11_forestFTF_oct7_sem_valid :
    checkOctetTopDown11Fast false true false 56
      delta11TreeFTF56 delta11TreeFTF57 delta11TreeFTF58 delta11TreeFTF59 delta11TreeFTF60 delta11TreeFTF61 delta11TreeFTF62 delta11TreeFTF63 = true := by
  decide

theorem delta11_forestFTF_sem_valid :
    checkMod64ForestTopDown11Fast false true false
      delta11TreeFTF0 delta11TreeFTF1 delta11TreeFTF2 delta11TreeFTF3
      delta11TreeFTF4 delta11TreeFTF5 delta11TreeFTF6 delta11TreeFTF7
      delta11TreeFTF8 delta11TreeFTF9 delta11TreeFTF10 delta11TreeFTF11
      delta11TreeFTF12 delta11TreeFTF13 delta11TreeFTF14 delta11TreeFTF15
      delta11TreeFTF16 delta11TreeFTF17 delta11TreeFTF18 delta11TreeFTF19
      delta11TreeFTF20 delta11TreeFTF21 delta11TreeFTF22 delta11TreeFTF23
      delta11TreeFTF24 delta11TreeFTF25 delta11TreeFTF26 delta11TreeFTF27
      delta11TreeFTF28 delta11TreeFTF29 delta11TreeFTF30 delta11TreeFTF31
      delta11TreeFTF32 delta11TreeFTF33 delta11TreeFTF34 delta11TreeFTF35
      delta11TreeFTF36 delta11TreeFTF37 delta11TreeFTF38 delta11TreeFTF39
      delta11TreeFTF40 delta11TreeFTF41 delta11TreeFTF42 delta11TreeFTF43
      delta11TreeFTF44 delta11TreeFTF45 delta11TreeFTF46 delta11TreeFTF47
      delta11TreeFTF48 delta11TreeFTF49 delta11TreeFTF50 delta11TreeFTF51
      delta11TreeFTF52 delta11TreeFTF53 delta11TreeFTF54 delta11TreeFTF55
      delta11TreeFTF56 delta11TreeFTF57 delta11TreeFTF58 delta11TreeFTF59
      delta11TreeFTF60 delta11TreeFTF61 delta11TreeFTF62 delta11TreeFTF63 = true := by
  unfold checkMod64ForestTopDown11Fast
  rw [delta11_forestFTF_oct0_sem_valid,
      delta11_forestFTF_oct1_sem_valid,
      delta11_forestFTF_oct2_sem_valid,
      delta11_forestFTF_oct3_sem_valid,
      delta11_forestFTF_oct4_sem_valid,
      delta11_forestFTF_oct5_sem_valid,
      delta11_forestFTF_oct6_sem_valid,
      delta11_forestFTF_oct7_sem_valid]
  rfl

theorem delta11_branch_FTF_complete_exclusion :
    ∀ n : Nat, ¬ Delta11SliceSurvivesBranch false true false n :=
  reusable_slice_certificate_topdown11_sound_mod64 false true false
      delta11TreeFTF0 delta11TreeFTF1 delta11TreeFTF2 delta11TreeFTF3
      delta11TreeFTF4 delta11TreeFTF5 delta11TreeFTF6 delta11TreeFTF7
      delta11TreeFTF8 delta11TreeFTF9 delta11TreeFTF10 delta11TreeFTF11
      delta11TreeFTF12 delta11TreeFTF13 delta11TreeFTF14 delta11TreeFTF15
      delta11TreeFTF16 delta11TreeFTF17 delta11TreeFTF18 delta11TreeFTF19
      delta11TreeFTF20 delta11TreeFTF21 delta11TreeFTF22 delta11TreeFTF23
      delta11TreeFTF24 delta11TreeFTF25 delta11TreeFTF26 delta11TreeFTF27
      delta11TreeFTF28 delta11TreeFTF29 delta11TreeFTF30 delta11TreeFTF31
      delta11TreeFTF32 delta11TreeFTF33 delta11TreeFTF34 delta11TreeFTF35
      delta11TreeFTF36 delta11TreeFTF37 delta11TreeFTF38 delta11TreeFTF39
      delta11TreeFTF40 delta11TreeFTF41 delta11TreeFTF42 delta11TreeFTF43
      delta11TreeFTF44 delta11TreeFTF45 delta11TreeFTF46 delta11TreeFTF47
      delta11TreeFTF48 delta11TreeFTF49 delta11TreeFTF50 delta11TreeFTF51
      delta11TreeFTF52 delta11TreeFTF53 delta11TreeFTF54 delta11TreeFTF55
      delta11TreeFTF56 delta11TreeFTF57 delta11TreeFTF58 delta11TreeFTF59
      delta11TreeFTF60 delta11TreeFTF61 delta11TreeFTF62 delta11TreeFTF63
    delta11_forestFTF_sem_valid

def delta11TreeTFF0 : CertTree :=
  .leaf 0 64 0 .oddProbe

def delta11TreeTFF1 : CertTree :=
  .leaf 0 64 1 .oddProbe

def delta11TreeTFF2 : CertTree :=
  .leaf 0 64 2 .oddProbe

def delta11TreeTFF3 : CertTree :=
  .split2 0 64 3 (.leaf 1 128 3 .oddProbe) (.leaf 1 128 67 .gmCollision)

def delta11TreeTFF4 : CertTree :=
  .leaf 0 64 4 .oddProbe

def delta11TreeTFF5 : CertTree :=
  .leaf 0 64 5 .oddProbe

def delta11TreeTFF6 : CertTree :=
  .split2 0 64 6 (.leaf 1 128 6 .gmCollision) (.leaf 1 128 70 .oddProbe)

def delta11TreeTFF7 : CertTree :=
  .leaf 0 64 7 .oddProbe

def delta11TreeTFF8 : CertTree :=
  .split2 0 64 8 (.split2 1 128 8 (.step1 2 256 8 (.leaf 3 256 8 .oddProbe)) (.leaf 2 256 136 .oddProbe)) (.leaf 1 128 72 .oddProbe)

def delta11TreeTFF9 : CertTree :=
  .split2 0 64 9 (.split2 1 128 9 (.leaf 2 256 9 .oddProbe) (.split2 2 256 137 (.split2 3 512 137 (.split2 4 1024 137 (.split2 5 2048 137 (.split2 6 4096 137 (.leaf 7 8192 137 .oddProbe) (.split2 7 8192 4233 (.leaf 8 16384 4233 .oddProbe) (.leaf 8 16384 12425 .oddProbe))) (.leaf 6 4096 2185 .gmCollision)) (.leaf 5 2048 1161 .oddProbe)) (.leaf 4 1024 649 .oddProbe)) (.split2 3 512 393 (.leaf 4 1024 393 .oddProbe) (.split2 4 1024 905 (.leaf 5 2048 905 .oddProbe) (.split2 5 2048 1929 (.split2 6 4096 1929 (.leaf 7 8192 1929 .oddProbe) (.split2 7 8192 6025 (.step1 8 16384 6025 (.split2 9 16384 6025 (.leaf 10 32768 6025 .oddProbe) (.leaf 10 32768 22409 .oddProbe))) (.leaf 8 16384 14217 .gmCollision))) (.split2 6 4096 3977 (.leaf 7 8192 3977 .gmCollision) (.leaf 7 8192 8073 .oddProbe))))))) (.leaf 1 128 73 .oddProbe)

def delta11TreeTFF10 : CertTree :=
  .leaf 0 64 10 .oddProbe

def delta11TreeTFF11 : CertTree :=
  .leaf 0 64 11 .oddProbe

def delta11TreeTFF12 : CertTree :=
  .split2 0 64 12 (.leaf 1 128 12 .oddProbe) (.split2 1 128 76 (.leaf 2 256 76 .oddProbe) (.split2 2 256 204 (.split2 3 512 204 (.leaf 4 1024 204 .gmCollision) (.leaf 4 1024 716 .oddProbe)) (.split2 3 512 460 (.leaf 4 1024 460 .oddProbe) (.split2 4 1024 972 (.split2 5 2048 972 (.leaf 6 4096 972 .oddProbe) (.leaf 6 4096 3020 .oddProbe)) (.leaf 5 2048 1996 .oddProbe)))))

def delta11TreeTFF13 : CertTree :=
  .split2 0 64 13 (.leaf 1 128 13 .oddProbe) (.split2 1 128 77 (.leaf 2 256 77 .oddProbe) (.split2 2 256 205 (.leaf 3 512 205 .oddProbe) (.leaf 3 512 461 .oddProbe)))

def delta11TreeTFF14 : CertTree :=
  .split2 0 64 14 (.leaf 1 128 14 .gmCollision) (.leaf 1 128 78 .oddProbe)

def delta11TreeTFF15 : CertTree :=
  .split2 0 64 15 (.split2 1 128 15 (.leaf 2 256 15 .oddProbe) (.step1 2 256 143 (.leaf 3 256 143 .gmCollision))) (.leaf 1 128 79 .oddProbe)

def delta11TreeTFF16 : CertTree :=
  .split2 0 64 16 (.leaf 1 128 16 .oddProbe) (.split2 1 128 80 (.split2 2 256 80 (.leaf 3 512 80 .oddProbe) (.leaf 3 512 336 .oddProbe)) (.leaf 2 256 208 .oddProbe))

def delta11TreeTFF17 : CertTree :=
  .split2 0 64 17 (.leaf 1 128 17 .oddProbe) (.split2 1 128 81 (.step1 2 256 81 (.leaf 3 256 81 .oddProbe)) (.leaf 2 256 209 .oddProbe))

def delta11TreeTFF18 : CertTree :=
  .split2 0 64 18 (.leaf 1 128 18 .gmCollision) (.leaf 1 128 82 .oddProbe)

def delta11TreeTFF19 : CertTree :=
  .leaf 0 64 19 .oddProbe

def delta11TreeTFF20 : CertTree :=
  .leaf 0 64 20 .oddProbe

def delta11TreeTFF21 : CertTree :=
  .leaf 0 64 21 .oddProbe

def delta11TreeTFF22 : CertTree :=
  .split2 0 64 22 (.leaf 1 128 22 .oddProbe) (.leaf 1 128 86 .gmCollision)

def delta11TreeTFF23 : CertTree :=
  .split2 0 64 23 (.leaf 1 128 23 .oddProbe) (.split2 1 128 87 (.leaf 2 256 87 .oddProbe) (.split2 2 256 215 (.leaf 3 512 215 .oddProbe) (.leaf 3 512 471 .oddProbe)))

def delta11TreeTFF24 : CertTree :=
  .split2 0 64 24 (.leaf 1 128 24 .oddProbe) (.leaf 1 128 88 .gmCollision)

def delta11TreeTFF25 : CertTree :=
  .split2 0 64 25 (.leaf 1 128 25 .oddProbe) (.split2 1 128 89 (.split2 2 256 89 (.leaf 3 512 89 .oddProbe) (.leaf 3 512 345 .oddProbe)) (.leaf 2 256 217 .oddProbe))

def delta11TreeTFF26 : CertTree :=
  .split2 0 64 26 (.leaf 1 128 26 .oddProbe) (.leaf 1 128 90 .gmCollision)

def delta11TreeTFF27 : CertTree :=
  .split2 0 64 27 (.leaf 1 128 27 .oddProbe) (.split2 1 128 91 (.leaf 2 256 91 .oddProbe) (.split2 2 256 219 (.split2 3 512 219 (.split2 4 1024 219 (.split2 5 2048 219 (.leaf 6 4096 219 .oddProbe) (.leaf 6 4096 2267 .oddProbe)) (.leaf 5 2048 1243 .oddProbe)) (.leaf 4 1024 731 .oddProbe)) (.split2 3 512 475 (.leaf 4 1024 475 .gmCollision) (.leaf 4 1024 987 .oddProbe))))

def delta11TreeTFF28 : CertTree :=
  .split2 0 64 28 (.leaf 1 128 28 .oddProbe) (.leaf 1 128 92 .gmCollision)

def delta11TreeTFF29 : CertTree :=
  .split2 0 64 29 (.leaf 1 128 29 .oddProbe) (.split2 1 128 93 (.split2 2 256 93 (.split2 3 512 93 (.leaf 4 1024 93 .oddProbe) (.step1 4 1024 605 (.leaf 5 1024 605 .oddProbe))) (.leaf 3 512 349 .gmCollision)) (.leaf 2 256 221 .oddProbe))

def delta11TreeTFF30 : CertTree :=
  .split2 0 64 30 (.leaf 1 128 30 .oddProbe) (.leaf 1 128 94 .gmCollision)

def delta11TreeTFF31 : CertTree :=
  .split2 0 64 31 (.leaf 1 128 31 .oddProbe) (.split2 1 128 95 (.leaf 2 256 95 .oddProbe) (.split2 2 256 223 (.leaf 3 512 223 .oddProbe) (.leaf 3 512 479 .oddProbe)))

def delta11TreeTFF32 : CertTree :=
  .leaf 0 64 32 .oddProbe

def delta11TreeTFF33 : CertTree :=
  .leaf 0 64 33 .oddProbe

def delta11TreeTFF34 : CertTree :=
  .leaf 0 64 34 .oddProbe

def delta11TreeTFF35 : CertTree :=
  .split2 0 64 35 (.split2 1 128 35 (.leaf 2 256 35 .oddProbe) (.split2 2 256 163 (.split2 3 512 163 (.split2 4 1024 163 (.leaf 5 2048 163 .gmCollision) (.leaf 5 2048 1187 .oddProbe)) (.leaf 4 1024 675 .oddProbe)) (.split2 3 512 419 (.split2 4 1024 419 (.leaf 5 2048 419 .oddProbe) (.split2 5 2048 1443 (.leaf 6 4096 1443 .oddProbe) (.step1 6 4096 3491 (.split2 7 4096 3491 (.leaf 8 8192 3491 .gmCollision) (.leaf 8 8192 7587 .oddProbe))))) (.leaf 4 1024 931 .oddProbe)))) (.leaf 1 128 99 .oddProbe)

def delta11TreeTFF36 : CertTree :=
  .leaf 0 64 36 .oddProbe

def delta11TreeTFF37 : CertTree :=
  .leaf 0 64 37 .oddProbe

def delta11TreeTFF38 : CertTree :=
  .split2 0 64 38 (.leaf 1 128 38 .oddProbe) (.split2 1 128 102 (.leaf 2 256 102 .oddProbe) (.split2 2 256 230 (.leaf 3 512 230 .oddProbe) (.leaf 3 512 486 .oddProbe)))

def delta11TreeTFF39 : CertTree :=
  .leaf 0 64 39 .oddProbe

def delta11TreeTFF40 : CertTree :=
  .split2 0 64 40 (.leaf 1 128 40 .gmCollision) (.leaf 1 128 104 .oddProbe)

def delta11TreeTFF41 : CertTree :=
  .split2 0 64 41 (.split2 1 128 41 (.split2 2 256 41 (.split2 3 512 41 (.leaf 4 1024 41 .oddProbe) (.split2 4 1024 553 (.leaf 5 2048 553 .oddProbe) (.split2 5 2048 1577 (.split2 6 4096 1577 (.leaf 7 8192 1577 .oddProbe) (.split2 7 8192 5673 (.leaf 8 16384 5673 .gmCollision) (.step1 8 16384 13865 (.leaf 9 16384 13865 .oddProbe)))) (.split2 6 4096 3625 (.split2 7 8192 3625 (.step1 8 16384 3625 (.leaf 9 16384 3625 .oddProbe)) (.step1 8 16384 11817 (.leaf 9 16384 11817 .oddProbe))) (.leaf 7 8192 7721 .oddProbe))))) (.split2 3 512 297 (.leaf 4 1024 297 .oddProbe) (.split2 4 1024 809 (.split2 5 2048 809 (.leaf 6 4096 809 .oddProbe) (.leaf 6 4096 2857 .oddProbe)) (.leaf 5 2048 1833 .oddProbe)))) (.leaf 2 256 169 .oddProbe)) (.leaf 1 128 105 .oddProbe)

def delta11TreeTFF42 : CertTree :=
  .leaf 0 64 42 .oddProbe

def delta11TreeTFF43 : CertTree :=
  .leaf 0 64 43 .oddProbe

def delta11TreeTFF44 : CertTree :=
  .split2 0 64 44 (.leaf 1 128 44 .oddProbe) (.split2 1 128 108 (.split2 2 256 108 (.split2 3 512 108 (.leaf 4 1024 108 .oddProbe) (.split2 4 1024 620 (.leaf 5 2048 620 .oddProbe) (.split2 5 2048 1644 (.leaf 6 4096 1644 .gmCollision) (.split2 6 4096 3692 (.split2 7 8192 3692 (.leaf 8 16384 3692 .oddProbe) (.leaf 8 16384 11884 .gmCollision)) (.split2 7 8192 7788 (.split2 8 16384 7788 (.leaf 9 32768 7788 .gmCollision) (.leaf 9 32768 24172 .oddProbe)) (.leaf 8 16384 15980 .oddProbe)))))) (.split2 3 512 364 (.leaf 4 1024 364 .oddProbe) (.leaf 4 1024 876 .gmCollision))) (.leaf 2 256 236 .oddProbe))

def delta11TreeTFF45 : CertTree :=
  .split2 0 64 45 (.leaf 1 128 45 .oddProbe) (.leaf 1 128 109 .gmCollision)

def delta11TreeTFF46 : CertTree :=
  .split2 0 64 46 (.leaf 1 128 46 .oddProbe) (.split2 1 128 110 (.leaf 2 256 110 .oddProbe) (.step1 2 256 238 (.leaf 3 256 238 .gmCollision)))

def delta11TreeTFF47 : CertTree :=
  .split2 0 64 47 (.leaf 1 128 47 .gmCollision) (.leaf 1 128 111 .oddProbe)

def delta11TreeTFF48 : CertTree :=
  .split2 0 64 48 (.split2 1 128 48 (.leaf 2 256 48 .oddProbe) (.leaf 2 256 176 .gmCollision)) (.leaf 1 128 112 .oddProbe)

def delta11TreeTFF49 : CertTree :=
  .split2 0 64 49 (.leaf 1 128 49 .oddProbe) (.leaf 1 128 113 .gmCollision)

def delta11TreeTFF50 : CertTree :=
  .split2 0 64 50 (.leaf 1 128 50 .oddProbe) (.split2 1 128 114 (.step1 2 256 114 (.split2 3 256 114 (.leaf 4 512 114 .oddProbe) (.split2 4 512 370 (.leaf 5 1024 370 .oddProbe) (.leaf 5 1024 882 .gmCollision)))) (.leaf 2 256 242 .oddProbe))

def delta11TreeTFF51 : CertTree :=
  .leaf 0 64 51 .oddProbe

def delta11TreeTFF52 : CertTree :=
  .leaf 0 64 52 .oddProbe

def delta11TreeTFF53 : CertTree :=
  .leaf 0 64 53 .oddProbe

def delta11TreeTFF54 : CertTree :=
  .split2 0 64 54 (.split2 1 128 54 (.leaf 2 256 54 .oddProbe) (.split2 2 256 182 (.leaf 3 512 182 .oddProbe) (.leaf 3 512 438 .oddProbe))) (.leaf 1 128 118 .oddProbe)

def delta11TreeTFF55 : CertTree :=
  .split2 0 64 55 (.split2 1 128 55 (.split2 2 256 55 (.leaf 3 512 55 .oddProbe) (.leaf 3 512 311 .oddProbe)) (.leaf 2 256 183 .oddProbe)) (.leaf 1 128 119 .oddProbe)

def delta11TreeTFF56 : CertTree :=
  .split2 0 64 56 (.split2 1 128 56 (.split2 2 256 56 (.split2 3 512 56 (.split2 4 1024 56 (.leaf 5 2048 56 .oddProbe) (.step1 5 2048 1080 (.leaf 6 2048 1080 .oddProbe))) (.leaf 4 1024 568 .oddProbe)) (.split2 3 512 312 (.leaf 4 1024 312 .gmCollision) (.leaf 4 1024 824 .oddProbe))) (.leaf 2 256 184 .oddProbe)) (.leaf 1 128 120 .oddProbe)

def delta11TreeTFF57 : CertTree :=
  .split2 0 64 57 (.split2 1 128 57 (.leaf 2 256 57 .oddProbe) (.leaf 2 256 185 .gmCollision)) (.leaf 1 128 121 .oddProbe)

def delta11TreeTFF58 : CertTree :=
  .split2 0 64 58 (.split2 1 128 58 (.leaf 2 256 58 .oddProbe) (.split2 2 256 186 (.split2 3 512 186 (.leaf 4 1024 186 .oddProbe) (.split2 4 1024 698 (.split2 5 2048 698 (.step1 6 4096 698 (.split2 7 4096 698 (.split4 8 8192 698 (.leaf 9 32768 698 .oddProbe) (.step1 9 32768 8890 (.leaf 10 32768 8890 .gmCollision)) (.leaf 9 32768 17082 .oddProbe) (.step1 9 32768 25274 (.step1 10 32768 25274 (.step1 11 32768 25274 (.leaf 12 32768 25274 .oddProbe))))) (.leaf 8 8192 4794 .oddProbe))) (.leaf 6 4096 2746 .oddProbe)) (.leaf 5 2048 1722 .oddProbe))) (.split2 3 512 442 (.split2 4 1024 442 (.leaf 5 2048 442 .oddProbe) (.leaf 5 2048 1466 .gmCollision)) (.leaf 4 1024 954 .oddProbe)))) (.leaf 1 128 122 .oddProbe)

def delta11TreeTFF59 : CertTree :=
  .split2 0 64 59 (.split2 1 128 59 (.split2 2 256 59 (.split2 3 512 59 (.leaf 4 1024 59 .oddProbe) (.split2 4 1024 571 (.leaf 5 2048 571 .oddProbe) (.split2 5 2048 1595 (.step1 6 4096 1595 (.split2 7 4096 1595 (.split2 8 8192 1595 (.leaf 9 16384 1595 .oddProbe) (.leaf 9 16384 9787 .oddProbe)) (.split2 8 8192 5691 (.split2 9 16384 5691 (.split2 10 32768 5691 (.leaf 11 65536 5691 .oddProbe) (.leaf 11 65536 38459 .oddProbe)) (.split2 10 32768 22075 (.leaf 11 65536 22075 .oddProbe) (.leaf 11 65536 54843 .oddProbe))) (.leaf 9 16384 13883 .gmCollision)))) (.leaf 6 4096 3643 .gmCollision)))) (.split2 3 512 315 (.leaf 4 1024 315 .oddProbe) (.leaf 4 1024 827 .gmCollision))) (.leaf 2 256 187 .oddProbe)) (.leaf 1 128 123 .oddProbe)

def delta11TreeTFF60 : CertTree :=
  .split2 0 64 60 (.split2 1 128 60 (.split2 2 256 60 (.leaf 3 512 60 .oddProbe) (.leaf 3 512 316 .oddProbe)) (.leaf 2 256 188 .oddProbe)) (.leaf 1 128 124 .oddProbe)

def delta11TreeTFF61 : CertTree :=
  .split2 0 64 61 (.split2 1 128 61 (.leaf 2 256 61 .oddProbe) (.leaf 2 256 189 .gmCollision)) (.leaf 1 128 125 .oddProbe)

def delta11TreeTFF62 : CertTree :=
  .split2 0 64 62 (.split2 1 128 62 (.leaf 2 256 62 .oddProbe) (.split2 2 256 190 (.leaf 3 512 190 .oddProbe) (.leaf 3 512 446 .oddProbe))) (.leaf 1 128 126 .oddProbe)

def delta11TreeTFF63 : CertTree :=
  .split2 0 64 63 (.split2 1 128 63 (.split2 2 256 63 (.leaf 3 512 63 .oddProbe) (.leaf 3 512 319 .oddProbe)) (.leaf 2 256 191 .oddProbe)) (.leaf 1 128 127 .oddProbe)

theorem delta11_forestTFF_node_count_eq_402 :
    treeNodeCount delta11TreeTFF0 +
    treeNodeCount delta11TreeTFF1 +
    treeNodeCount delta11TreeTFF2 +
    treeNodeCount delta11TreeTFF3 +
    treeNodeCount delta11TreeTFF4 +
    treeNodeCount delta11TreeTFF5 +
    treeNodeCount delta11TreeTFF6 +
    treeNodeCount delta11TreeTFF7 +
    treeNodeCount delta11TreeTFF8 +
    treeNodeCount delta11TreeTFF9 +
    treeNodeCount delta11TreeTFF10 +
    treeNodeCount delta11TreeTFF11 +
    treeNodeCount delta11TreeTFF12 +
    treeNodeCount delta11TreeTFF13 +
    treeNodeCount delta11TreeTFF14 +
    treeNodeCount delta11TreeTFF15 +
    treeNodeCount delta11TreeTFF16 +
    treeNodeCount delta11TreeTFF17 +
    treeNodeCount delta11TreeTFF18 +
    treeNodeCount delta11TreeTFF19 +
    treeNodeCount delta11TreeTFF20 +
    treeNodeCount delta11TreeTFF21 +
    treeNodeCount delta11TreeTFF22 +
    treeNodeCount delta11TreeTFF23 +
    treeNodeCount delta11TreeTFF24 +
    treeNodeCount delta11TreeTFF25 +
    treeNodeCount delta11TreeTFF26 +
    treeNodeCount delta11TreeTFF27 +
    treeNodeCount delta11TreeTFF28 +
    treeNodeCount delta11TreeTFF29 +
    treeNodeCount delta11TreeTFF30 +
    treeNodeCount delta11TreeTFF31 +
    treeNodeCount delta11TreeTFF32 +
    treeNodeCount delta11TreeTFF33 +
    treeNodeCount delta11TreeTFF34 +
    treeNodeCount delta11TreeTFF35 +
    treeNodeCount delta11TreeTFF36 +
    treeNodeCount delta11TreeTFF37 +
    treeNodeCount delta11TreeTFF38 +
    treeNodeCount delta11TreeTFF39 +
    treeNodeCount delta11TreeTFF40 +
    treeNodeCount delta11TreeTFF41 +
    treeNodeCount delta11TreeTFF42 +
    treeNodeCount delta11TreeTFF43 +
    treeNodeCount delta11TreeTFF44 +
    treeNodeCount delta11TreeTFF45 +
    treeNodeCount delta11TreeTFF46 +
    treeNodeCount delta11TreeTFF47 +
    treeNodeCount delta11TreeTFF48 +
    treeNodeCount delta11TreeTFF49 +
    treeNodeCount delta11TreeTFF50 +
    treeNodeCount delta11TreeTFF51 +
    treeNodeCount delta11TreeTFF52 +
    treeNodeCount delta11TreeTFF53 +
    treeNodeCount delta11TreeTFF54 +
    treeNodeCount delta11TreeTFF55 +
    treeNodeCount delta11TreeTFF56 +
    treeNodeCount delta11TreeTFF57 +
    treeNodeCount delta11TreeTFF58 +
    treeNodeCount delta11TreeTFF59 +
    treeNodeCount delta11TreeTFF60 +
    treeNodeCount delta11TreeTFF61 +
    treeNodeCount delta11TreeTFF62 +
    treeNodeCount delta11TreeTFF63 = 402 := rfl

theorem delta11_forestTFF_oct0_sem_valid :
    checkOctetTopDown11Fast true false false 0
      delta11TreeTFF0 delta11TreeTFF1 delta11TreeTFF2 delta11TreeTFF3 delta11TreeTFF4 delta11TreeTFF5 delta11TreeTFF6 delta11TreeTFF7 = true := by
  decide

theorem delta11_forestTFF_oct1_sem_valid :
    checkOctetTopDown11Fast true false false 8
      delta11TreeTFF8 delta11TreeTFF9 delta11TreeTFF10 delta11TreeTFF11 delta11TreeTFF12 delta11TreeTFF13 delta11TreeTFF14 delta11TreeTFF15 = true := by
  decide

theorem delta11_forestTFF_oct2_sem_valid :
    checkOctetTopDown11Fast true false false 16
      delta11TreeTFF16 delta11TreeTFF17 delta11TreeTFF18 delta11TreeTFF19 delta11TreeTFF20 delta11TreeTFF21 delta11TreeTFF22 delta11TreeTFF23 = true := by
  decide

theorem delta11_forestTFF_oct3_sem_valid :
    checkOctetTopDown11Fast true false false 24
      delta11TreeTFF24 delta11TreeTFF25 delta11TreeTFF26 delta11TreeTFF27 delta11TreeTFF28 delta11TreeTFF29 delta11TreeTFF30 delta11TreeTFF31 = true := by
  decide

theorem delta11_forestTFF_oct4_sem_valid :
    checkOctetTopDown11Fast true false false 32
      delta11TreeTFF32 delta11TreeTFF33 delta11TreeTFF34 delta11TreeTFF35 delta11TreeTFF36 delta11TreeTFF37 delta11TreeTFF38 delta11TreeTFF39 = true := by
  decide

theorem delta11_forestTFF_oct5_sem_valid :
    checkOctetTopDown11Fast true false false 40
      delta11TreeTFF40 delta11TreeTFF41 delta11TreeTFF42 delta11TreeTFF43 delta11TreeTFF44 delta11TreeTFF45 delta11TreeTFF46 delta11TreeTFF47 = true := by
  decide

theorem delta11_forestTFF_oct6_sem_valid :
    checkOctetTopDown11Fast true false false 48
      delta11TreeTFF48 delta11TreeTFF49 delta11TreeTFF50 delta11TreeTFF51 delta11TreeTFF52 delta11TreeTFF53 delta11TreeTFF54 delta11TreeTFF55 = true := by
  decide

theorem delta11_forestTFF_oct7_sem_valid :
    checkOctetTopDown11Fast true false false 56
      delta11TreeTFF56 delta11TreeTFF57 delta11TreeTFF58 delta11TreeTFF59 delta11TreeTFF60 delta11TreeTFF61 delta11TreeTFF62 delta11TreeTFF63 = true := by
  decide

theorem delta11_forestTFF_sem_valid :
    checkMod64ForestTopDown11Fast true false false
      delta11TreeTFF0 delta11TreeTFF1 delta11TreeTFF2 delta11TreeTFF3
      delta11TreeTFF4 delta11TreeTFF5 delta11TreeTFF6 delta11TreeTFF7
      delta11TreeTFF8 delta11TreeTFF9 delta11TreeTFF10 delta11TreeTFF11
      delta11TreeTFF12 delta11TreeTFF13 delta11TreeTFF14 delta11TreeTFF15
      delta11TreeTFF16 delta11TreeTFF17 delta11TreeTFF18 delta11TreeTFF19
      delta11TreeTFF20 delta11TreeTFF21 delta11TreeTFF22 delta11TreeTFF23
      delta11TreeTFF24 delta11TreeTFF25 delta11TreeTFF26 delta11TreeTFF27
      delta11TreeTFF28 delta11TreeTFF29 delta11TreeTFF30 delta11TreeTFF31
      delta11TreeTFF32 delta11TreeTFF33 delta11TreeTFF34 delta11TreeTFF35
      delta11TreeTFF36 delta11TreeTFF37 delta11TreeTFF38 delta11TreeTFF39
      delta11TreeTFF40 delta11TreeTFF41 delta11TreeTFF42 delta11TreeTFF43
      delta11TreeTFF44 delta11TreeTFF45 delta11TreeTFF46 delta11TreeTFF47
      delta11TreeTFF48 delta11TreeTFF49 delta11TreeTFF50 delta11TreeTFF51
      delta11TreeTFF52 delta11TreeTFF53 delta11TreeTFF54 delta11TreeTFF55
      delta11TreeTFF56 delta11TreeTFF57 delta11TreeTFF58 delta11TreeTFF59
      delta11TreeTFF60 delta11TreeTFF61 delta11TreeTFF62 delta11TreeTFF63 = true := by
  unfold checkMod64ForestTopDown11Fast
  rw [delta11_forestTFF_oct0_sem_valid,
      delta11_forestTFF_oct1_sem_valid,
      delta11_forestTFF_oct2_sem_valid,
      delta11_forestTFF_oct3_sem_valid,
      delta11_forestTFF_oct4_sem_valid,
      delta11_forestTFF_oct5_sem_valid,
      delta11_forestTFF_oct6_sem_valid,
      delta11_forestTFF_oct7_sem_valid]
  rfl

theorem delta11_branch_TFF_complete_exclusion :
    ∀ n : Nat, ¬ Delta11SliceSurvivesBranch true false false n :=
  reusable_slice_certificate_topdown11_sound_mod64 true false false
      delta11TreeTFF0 delta11TreeTFF1 delta11TreeTFF2 delta11TreeTFF3
      delta11TreeTFF4 delta11TreeTFF5 delta11TreeTFF6 delta11TreeTFF7
      delta11TreeTFF8 delta11TreeTFF9 delta11TreeTFF10 delta11TreeTFF11
      delta11TreeTFF12 delta11TreeTFF13 delta11TreeTFF14 delta11TreeTFF15
      delta11TreeTFF16 delta11TreeTFF17 delta11TreeTFF18 delta11TreeTFF19
      delta11TreeTFF20 delta11TreeTFF21 delta11TreeTFF22 delta11TreeTFF23
      delta11TreeTFF24 delta11TreeTFF25 delta11TreeTFF26 delta11TreeTFF27
      delta11TreeTFF28 delta11TreeTFF29 delta11TreeTFF30 delta11TreeTFF31
      delta11TreeTFF32 delta11TreeTFF33 delta11TreeTFF34 delta11TreeTFF35
      delta11TreeTFF36 delta11TreeTFF37 delta11TreeTFF38 delta11TreeTFF39
      delta11TreeTFF40 delta11TreeTFF41 delta11TreeTFF42 delta11TreeTFF43
      delta11TreeTFF44 delta11TreeTFF45 delta11TreeTFF46 delta11TreeTFF47
      delta11TreeTFF48 delta11TreeTFF49 delta11TreeTFF50 delta11TreeTFF51
      delta11TreeTFF52 delta11TreeTFF53 delta11TreeTFF54 delta11TreeTFF55
      delta11TreeTFF56 delta11TreeTFF57 delta11TreeTFF58 delta11TreeTFF59
      delta11TreeTFF60 delta11TreeTFF61 delta11TreeTFF62 delta11TreeTFF63
    delta11_forestTFF_sem_valid

def delta11TreeTFT0 : CertTree :=
  .leaf 0 64 0 .oddProbe

def delta11TreeTFT1 : CertTree :=
  .leaf 0 64 1 .gmCollision

def delta11TreeTFT2 : CertTree :=
  .leaf 0 64 2 .gmCollision

def delta11TreeTFT3 : CertTree :=
  .split2 0 64 3 (.step1 1 128 3 (.split2 2 128 3 (.leaf 3 256 3 .gmCollision) (.leaf 3 256 131 .oddProbe))) (.leaf 1 128 67 .oddProbe)

def delta11TreeTFT4 : CertTree :=
  .leaf 0 64 4 .gmCollision

def delta11TreeTFT5 : CertTree :=
  .split2 0 64 5 (.leaf 1 128 5 .oddProbe) (.step1 1 128 69 (.leaf 2 128 69 .gmCollision))

def delta11TreeTFT6 : CertTree :=
  .leaf 0 64 6 .gmCollision

def delta11TreeTFT7 : CertTree :=
  .split2 0 64 7 (.step1 1 128 7 (.leaf 2 128 7 .oddProbe)) (.leaf 1 128 71 .oddProbe)

def delta11TreeTFT8 : CertTree :=
  .leaf 0 64 8 .gmCollision

def delta11TreeTFT9 : CertTree :=
  .leaf 0 64 9 .oddProbe

def delta11TreeTFT10 : CertTree :=
  .leaf 0 64 10 .oddProbe

def delta11TreeTFT11 : CertTree :=
  .leaf 0 64 11 .gmCollision

def delta11TreeTFT12 : CertTree :=
  .leaf 0 64 12 .gmCollision

def delta11TreeTFT13 : CertTree :=
  .leaf 0 64 13 .oddProbe

def delta11TreeTFT14 : CertTree :=
  .leaf 0 64 14 .oddProbe

def delta11TreeTFT15 : CertTree :=
  .split2 0 64 15 (.leaf 1 128 15 .oddProbe) (.step1 1 128 79 (.split2 2 128 79 (.leaf 3 256 79 .oddProbe) (.split4 3 256 207 (.leaf 4 1024 207 .oddProbe) (.step1 4 1024 463 (.split4 5 1024 463 (.split2 6 4096 463 (.leaf 7 8192 463 .oddProbe) (.leaf 7 8192 4559 .oddProbe)) (.leaf 6 4096 1487 .oddProbe) (.split2 6 4096 2511 (.leaf 7 8192 2511 .oddProbe) (.leaf 7 8192 6607 .oddProbe)) (.leaf 6 4096 3535 .oddProbe))) (.leaf 4 1024 719 .oddProbe) (.step1 4 1024 975 (.leaf 5 1024 975 .gmCollision)))))

def delta11TreeTFT16 : CertTree :=
  .leaf 0 64 16 .oddProbe

def delta11TreeTFT17 : CertTree :=
  .leaf 0 64 17 .gmCollision

def delta11TreeTFT18 : CertTree :=
  .leaf 0 64 18 .gmCollision

def delta11TreeTFT19 : CertTree :=
  .leaf 0 64 19 .gmCollision

def delta11TreeTFT20 : CertTree :=
  .leaf 0 64 20 .oddProbe

def delta11TreeTFT21 : CertTree :=
  .leaf 0 64 21 .oddProbe

def delta11TreeTFT22 : CertTree :=
  .leaf 0 64 22 .oddProbe

def delta11TreeTFT23 : CertTree :=
  .leaf 0 64 23 .gmCollision

def delta11TreeTFT24 : CertTree :=
  .leaf 0 64 24 .oddProbe

def delta11TreeTFT25 : CertTree :=
  .split2 0 64 25 (.leaf 1 128 25 .oddProbe) (.step1 1 128 89 (.split2 2 128 89 (.leaf 3 256 89 .gmCollision) (.leaf 3 256 217 .oddProbe)))

def delta11TreeTFT26 : CertTree :=
  .leaf 0 64 26 .oddProbe

def delta11TreeTFT27 : CertTree :=
  .leaf 0 64 27 .gmCollision

def delta11TreeTFT28 : CertTree :=
  .leaf 0 64 28 .oddProbe

def delta11TreeTFT29 : CertTree :=
  .split2 0 64 29 (.leaf 1 128 29 .oddProbe) (.step1 1 128 93 (.split2 2 128 93 (.leaf 3 256 93 .oddProbe) (.split4 3 256 221 (.leaf 4 1024 221 .oddProbe) (.leaf 4 1024 477 .gmCollision) (.leaf 4 1024 733 .oddProbe) (.split2 4 1024 989 (.leaf 5 2048 989 .oddProbe) (.leaf 5 2048 2013 .oddProbe)))))

def delta11TreeTFT30 : CertTree :=
  .split2 0 64 30 (.leaf 1 128 30 .oddProbe) (.step1 1 128 94 (.leaf 2 128 94 .oddProbe))

def delta11TreeTFT31 : CertTree :=
  .leaf 0 64 31 .oddProbe

def delta11TreeTFT32 : CertTree :=
  .leaf 0 64 32 .oddProbe

def delta11TreeTFT33 : CertTree :=
  .split2 0 64 33 (.step1 1 128 33 (.leaf 2 128 33 .oddProbe)) (.leaf 1 128 97 .oddProbe)

def delta11TreeTFT34 : CertTree :=
  .split2 0 64 34 (.step1 1 128 34 (.split2 2 128 34 (.split4 3 256 34 (.leaf 4 1024 34 .gmCollision) (.leaf 4 1024 290 .oddProbe) (.split2 4 1024 546 (.leaf 5 2048 546 .oddProbe) (.leaf 5 2048 1570 .oddProbe)) (.leaf 4 1024 802 .oddProbe)) (.leaf 3 256 162 .oddProbe))) (.leaf 1 128 98 .oddProbe)

def delta11TreeTFT35 : CertTree :=
  .leaf 0 64 35 .gmCollision

def delta11TreeTFT36 : CertTree :=
  .split2 0 64 36 (.leaf 1 128 36 .oddProbe) (.step1 1 128 100 (.leaf 2 128 100 .gmCollision))

def delta11TreeTFT37 : CertTree :=
  .leaf 0 64 37 .gmCollision

def delta11TreeTFT38 : CertTree :=
  .split2 0 64 38 (.step1 1 128 38 (.leaf 2 128 38 .oddProbe)) (.leaf 1 128 102 .oddProbe)

def delta11TreeTFT39 : CertTree :=
  .leaf 0 64 39 .gmCollision

def delta11TreeTFT40 : CertTree :=
  .split2 0 64 40 (.leaf 1 128 40 .oddProbe) (.step1 1 128 104 (.leaf 2 128 104 .oddProbe))

def delta11TreeTFT41 : CertTree :=
  .leaf 0 64 41 .oddProbe

def delta11TreeTFT42 : CertTree :=
  .leaf 0 64 42 .oddProbe

def delta11TreeTFT43 : CertTree :=
  .split2 0 64 43 (.step1 1 128 43 (.leaf 2 128 43 .oddProbe)) (.leaf 1 128 107 .oddProbe)

def delta11TreeTFT44 : CertTree :=
  .split2 0 64 44 (.step1 1 128 44 (.leaf 2 128 44 .gmCollision)) (.leaf 1 128 108 .oddProbe)

def delta11TreeTFT45 : CertTree :=
  .leaf 0 64 45 .oddProbe

def delta11TreeTFT46 : CertTree :=
  .leaf 0 64 46 .oddProbe

def delta11TreeTFT47 : CertTree :=
  .leaf 0 64 47 .gmCollision

def delta11TreeTFT48 : CertTree :=
  .leaf 0 64 48 .oddProbe

def delta11TreeTFT49 : CertTree :=
  .split2 0 64 49 (.step1 1 128 49 (.split2 2 128 49 (.leaf 3 256 49 .gmCollision) (.leaf 3 256 177 .oddProbe))) (.leaf 1 128 113 .oddProbe)

def delta11TreeTFT50 : CertTree :=
  .split2 0 64 50 (.step1 1 128 50 (.leaf 2 128 50 .oddProbe)) (.leaf 1 128 114 .oddProbe)

def delta11TreeTFT51 : CertTree :=
  .split2 0 64 51 (.step1 1 128 51 (.leaf 2 128 51 .oddProbe)) (.leaf 1 128 115 .oddProbe)

def delta11TreeTFT52 : CertTree :=
  .leaf 0 64 52 .oddProbe

def delta11TreeTFT53 : CertTree :=
  .leaf 0 64 53 .oddProbe

def delta11TreeTFT54 : CertTree :=
  .leaf 0 64 54 .oddProbe

def delta11TreeTFT55 : CertTree :=
  .split2 0 64 55 (.step1 1 128 55 (.split2 2 128 55 (.split4 3 256 55 (.step1 4 1024 55 (.split2 5 1024 55 (.leaf 6 2048 55 .gmCollision) (.leaf 6 2048 1079 .oddProbe))) (.leaf 4 1024 311 .oddProbe) (.step1 4 1024 567 (.leaf 5 1024 567 .gmCollision)) (.leaf 4 1024 823 .oddProbe)) (.leaf 3 256 183 .oddProbe))) (.leaf 1 128 119 .oddProbe)

def delta11TreeTFT56 : CertTree :=
  .leaf 0 64 56 .oddProbe

def delta11TreeTFT57 : CertTree :=
  .leaf 0 64 57 .gmCollision

def delta11TreeTFT58 : CertTree :=
  .leaf 0 64 58 .oddProbe

def delta11TreeTFT59 : CertTree :=
  .split2 0 64 59 (.step1 1 128 59 (.leaf 2 128 59 .oddProbe)) (.leaf 1 128 123 .oddProbe)

def delta11TreeTFT60 : CertTree :=
  .leaf 0 64 60 .oddProbe

def delta11TreeTFT61 : CertTree :=
  .leaf 0 64 61 .gmCollision

def delta11TreeTFT62 : CertTree :=
  .leaf 0 64 62 .gmCollision

def delta11TreeTFT63 : CertTree :=
  .leaf 0 64 63 .oddProbe

theorem delta11_forestTFT_node_count_eq_169 :
    treeNodeCount delta11TreeTFT0 +
    treeNodeCount delta11TreeTFT1 +
    treeNodeCount delta11TreeTFT2 +
    treeNodeCount delta11TreeTFT3 +
    treeNodeCount delta11TreeTFT4 +
    treeNodeCount delta11TreeTFT5 +
    treeNodeCount delta11TreeTFT6 +
    treeNodeCount delta11TreeTFT7 +
    treeNodeCount delta11TreeTFT8 +
    treeNodeCount delta11TreeTFT9 +
    treeNodeCount delta11TreeTFT10 +
    treeNodeCount delta11TreeTFT11 +
    treeNodeCount delta11TreeTFT12 +
    treeNodeCount delta11TreeTFT13 +
    treeNodeCount delta11TreeTFT14 +
    treeNodeCount delta11TreeTFT15 +
    treeNodeCount delta11TreeTFT16 +
    treeNodeCount delta11TreeTFT17 +
    treeNodeCount delta11TreeTFT18 +
    treeNodeCount delta11TreeTFT19 +
    treeNodeCount delta11TreeTFT20 +
    treeNodeCount delta11TreeTFT21 +
    treeNodeCount delta11TreeTFT22 +
    treeNodeCount delta11TreeTFT23 +
    treeNodeCount delta11TreeTFT24 +
    treeNodeCount delta11TreeTFT25 +
    treeNodeCount delta11TreeTFT26 +
    treeNodeCount delta11TreeTFT27 +
    treeNodeCount delta11TreeTFT28 +
    treeNodeCount delta11TreeTFT29 +
    treeNodeCount delta11TreeTFT30 +
    treeNodeCount delta11TreeTFT31 +
    treeNodeCount delta11TreeTFT32 +
    treeNodeCount delta11TreeTFT33 +
    treeNodeCount delta11TreeTFT34 +
    treeNodeCount delta11TreeTFT35 +
    treeNodeCount delta11TreeTFT36 +
    treeNodeCount delta11TreeTFT37 +
    treeNodeCount delta11TreeTFT38 +
    treeNodeCount delta11TreeTFT39 +
    treeNodeCount delta11TreeTFT40 +
    treeNodeCount delta11TreeTFT41 +
    treeNodeCount delta11TreeTFT42 +
    treeNodeCount delta11TreeTFT43 +
    treeNodeCount delta11TreeTFT44 +
    treeNodeCount delta11TreeTFT45 +
    treeNodeCount delta11TreeTFT46 +
    treeNodeCount delta11TreeTFT47 +
    treeNodeCount delta11TreeTFT48 +
    treeNodeCount delta11TreeTFT49 +
    treeNodeCount delta11TreeTFT50 +
    treeNodeCount delta11TreeTFT51 +
    treeNodeCount delta11TreeTFT52 +
    treeNodeCount delta11TreeTFT53 +
    treeNodeCount delta11TreeTFT54 +
    treeNodeCount delta11TreeTFT55 +
    treeNodeCount delta11TreeTFT56 +
    treeNodeCount delta11TreeTFT57 +
    treeNodeCount delta11TreeTFT58 +
    treeNodeCount delta11TreeTFT59 +
    treeNodeCount delta11TreeTFT60 +
    treeNodeCount delta11TreeTFT61 +
    treeNodeCount delta11TreeTFT62 +
    treeNodeCount delta11TreeTFT63 = 169 := rfl

theorem delta11_forestTFT_oct0_sem_valid :
    checkOctetTopDown11Fast true false true 0
      delta11TreeTFT0 delta11TreeTFT1 delta11TreeTFT2 delta11TreeTFT3 delta11TreeTFT4 delta11TreeTFT5 delta11TreeTFT6 delta11TreeTFT7 = true := by
  decide

theorem delta11_forestTFT_oct1_sem_valid :
    checkOctetTopDown11Fast true false true 8
      delta11TreeTFT8 delta11TreeTFT9 delta11TreeTFT10 delta11TreeTFT11 delta11TreeTFT12 delta11TreeTFT13 delta11TreeTFT14 delta11TreeTFT15 = true := by
  decide

theorem delta11_forestTFT_oct2_sem_valid :
    checkOctetTopDown11Fast true false true 16
      delta11TreeTFT16 delta11TreeTFT17 delta11TreeTFT18 delta11TreeTFT19 delta11TreeTFT20 delta11TreeTFT21 delta11TreeTFT22 delta11TreeTFT23 = true := by
  decide

theorem delta11_forestTFT_oct3_sem_valid :
    checkOctetTopDown11Fast true false true 24
      delta11TreeTFT24 delta11TreeTFT25 delta11TreeTFT26 delta11TreeTFT27 delta11TreeTFT28 delta11TreeTFT29 delta11TreeTFT30 delta11TreeTFT31 = true := by
  decide

theorem delta11_forestTFT_oct4_sem_valid :
    checkOctetTopDown11Fast true false true 32
      delta11TreeTFT32 delta11TreeTFT33 delta11TreeTFT34 delta11TreeTFT35 delta11TreeTFT36 delta11TreeTFT37 delta11TreeTFT38 delta11TreeTFT39 = true := by
  decide

theorem delta11_forestTFT_oct5_sem_valid :
    checkOctetTopDown11Fast true false true 40
      delta11TreeTFT40 delta11TreeTFT41 delta11TreeTFT42 delta11TreeTFT43 delta11TreeTFT44 delta11TreeTFT45 delta11TreeTFT46 delta11TreeTFT47 = true := by
  decide

theorem delta11_forestTFT_oct6_sem_valid :
    checkOctetTopDown11Fast true false true 48
      delta11TreeTFT48 delta11TreeTFT49 delta11TreeTFT50 delta11TreeTFT51 delta11TreeTFT52 delta11TreeTFT53 delta11TreeTFT54 delta11TreeTFT55 = true := by
  decide

theorem delta11_forestTFT_oct7_sem_valid :
    checkOctetTopDown11Fast true false true 56
      delta11TreeTFT56 delta11TreeTFT57 delta11TreeTFT58 delta11TreeTFT59 delta11TreeTFT60 delta11TreeTFT61 delta11TreeTFT62 delta11TreeTFT63 = true := by
  decide

theorem delta11_forestTFT_sem_valid :
    checkMod64ForestTopDown11Fast true false true
      delta11TreeTFT0 delta11TreeTFT1 delta11TreeTFT2 delta11TreeTFT3
      delta11TreeTFT4 delta11TreeTFT5 delta11TreeTFT6 delta11TreeTFT7
      delta11TreeTFT8 delta11TreeTFT9 delta11TreeTFT10 delta11TreeTFT11
      delta11TreeTFT12 delta11TreeTFT13 delta11TreeTFT14 delta11TreeTFT15
      delta11TreeTFT16 delta11TreeTFT17 delta11TreeTFT18 delta11TreeTFT19
      delta11TreeTFT20 delta11TreeTFT21 delta11TreeTFT22 delta11TreeTFT23
      delta11TreeTFT24 delta11TreeTFT25 delta11TreeTFT26 delta11TreeTFT27
      delta11TreeTFT28 delta11TreeTFT29 delta11TreeTFT30 delta11TreeTFT31
      delta11TreeTFT32 delta11TreeTFT33 delta11TreeTFT34 delta11TreeTFT35
      delta11TreeTFT36 delta11TreeTFT37 delta11TreeTFT38 delta11TreeTFT39
      delta11TreeTFT40 delta11TreeTFT41 delta11TreeTFT42 delta11TreeTFT43
      delta11TreeTFT44 delta11TreeTFT45 delta11TreeTFT46 delta11TreeTFT47
      delta11TreeTFT48 delta11TreeTFT49 delta11TreeTFT50 delta11TreeTFT51
      delta11TreeTFT52 delta11TreeTFT53 delta11TreeTFT54 delta11TreeTFT55
      delta11TreeTFT56 delta11TreeTFT57 delta11TreeTFT58 delta11TreeTFT59
      delta11TreeTFT60 delta11TreeTFT61 delta11TreeTFT62 delta11TreeTFT63 = true := by
  unfold checkMod64ForestTopDown11Fast
  rw [delta11_forestTFT_oct0_sem_valid,
      delta11_forestTFT_oct1_sem_valid,
      delta11_forestTFT_oct2_sem_valid,
      delta11_forestTFT_oct3_sem_valid,
      delta11_forestTFT_oct4_sem_valid,
      delta11_forestTFT_oct5_sem_valid,
      delta11_forestTFT_oct6_sem_valid,
      delta11_forestTFT_oct7_sem_valid]
  rfl

theorem delta11_branch_TFT_complete_exclusion :
    ∀ n : Nat, ¬ Delta11SliceSurvivesBranch true false true n :=
  reusable_slice_certificate_topdown11_sound_mod64 true false true
      delta11TreeTFT0 delta11TreeTFT1 delta11TreeTFT2 delta11TreeTFT3
      delta11TreeTFT4 delta11TreeTFT5 delta11TreeTFT6 delta11TreeTFT7
      delta11TreeTFT8 delta11TreeTFT9 delta11TreeTFT10 delta11TreeTFT11
      delta11TreeTFT12 delta11TreeTFT13 delta11TreeTFT14 delta11TreeTFT15
      delta11TreeTFT16 delta11TreeTFT17 delta11TreeTFT18 delta11TreeTFT19
      delta11TreeTFT20 delta11TreeTFT21 delta11TreeTFT22 delta11TreeTFT23
      delta11TreeTFT24 delta11TreeTFT25 delta11TreeTFT26 delta11TreeTFT27
      delta11TreeTFT28 delta11TreeTFT29 delta11TreeTFT30 delta11TreeTFT31
      delta11TreeTFT32 delta11TreeTFT33 delta11TreeTFT34 delta11TreeTFT35
      delta11TreeTFT36 delta11TreeTFT37 delta11TreeTFT38 delta11TreeTFT39
      delta11TreeTFT40 delta11TreeTFT41 delta11TreeTFT42 delta11TreeTFT43
      delta11TreeTFT44 delta11TreeTFT45 delta11TreeTFT46 delta11TreeTFT47
      delta11TreeTFT48 delta11TreeTFT49 delta11TreeTFT50 delta11TreeTFT51
      delta11TreeTFT52 delta11TreeTFT53 delta11TreeTFT54 delta11TreeTFT55
      delta11TreeTFT56 delta11TreeTFT57 delta11TreeTFT58 delta11TreeTFT59
      delta11TreeTFT60 delta11TreeTFT61 delta11TreeTFT62 delta11TreeTFT63
    delta11_forestTFT_sem_valid


theorem delta11_slice_complete_exclusion :
    ∀ n : Nat, ¬ Delta11SliceSurvives n := by
  intro n ⟨a, hSurv⟩
  cases hb3 : relCarrier a n 3 <;> cases hb4 : relCarrier a n 4 <;> cases hb5 : relCarrier a n 5
  · exact delta11_branch_FFF_complete_exclusion n ⟨a, hSurv, hb3, hb4, hb5⟩
  · exact delta11_branch_FFT_complete_exclusion n ⟨a, hSurv, hb3, hb4, hb5⟩
  · exact delta11_branch_FTF_complete_exclusion n ⟨a, hSurv, hb3, hb4, hb5⟩
  · have hGM := hSurv.relCarrier_gm45
    rw [hb4, hb5] at hGM
    contradiction
  · exact delta11_branch_TFF_complete_exclusion n ⟨a, hSurv, hb3, hb4, hb5⟩
  · exact delta11_branch_TFT_complete_exclusion n ⟨a, hSurv, hb3, hb4, hb5⟩
  · have hGM := hSurv.relCarrier_gm34
    rw [hb3, hb4] at hGM
    contradiction
  · have hGM := hSurv.relCarrier_gm34
    rw [hb3, hb4] at hGM
    contradiction

theorem delta11_branch_a_complete_exclusion (a : Nat → Bool) (n : Nat) :
    ¬ Delta11CandidateSurvivesFor a n :=
  fun hSurv => delta11_slice_complete_exclusion n ⟨a, hSurv⟩

#print axioms ValidPeriodicCol.eval_at_progression11
#print axioms reusable_slice_certificate_topdown11_sound_mod64
#print axioms initD11Full_valid
#print axioms checkCertTreeTopDown11_sound
#print axioms checkRootTreeTopDown11Fast_sound
#print axioms delta11_forestFFF_sem_valid
#print axioms delta11_forestFFT_sem_valid
#print axioms delta11_forestFTF_sem_valid
#print axioms delta11_forestTFF_sem_valid
#print axioms delta11_forestTFT_sem_valid
#print axioms delta11_slice_complete_exclusion
#print axioms delta11_branch_a_complete_exclusion

end WolframRule30CertificateSoundnessD11
