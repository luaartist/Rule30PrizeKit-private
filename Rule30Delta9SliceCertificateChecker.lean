/-!
# Rule 30 `Δ = 9` Slice Certificate Checker (`M = 2 * n + 9`, 485 Rows, 3 Golden-Mean Branches)
Pure Lean 4 Core Prelude (`leanprover/lean4:v4.35.0`, Zero External Dependencies, Zero Custom Axioms, Zero `sorry`, Zero `native_decide`).
-/

namespace WolframRule30CertificateSoundnessD9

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
-- §10. `Δ = 9` Port: Three-Branch Initialization (`1000`, `1001`, `1010`), Stage Machine, Mod-32 Forest
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

structure Delta9CandidateSurvivesFor (a : Nat → Bool) (n : Nat) : Prop where
  hBranchA : 2 ≤ n
  hLeadZero : ∀ i < n, a i = false
  hFirstOne : a n = true
  hSecondZero : a (n + 1) = false
  hGoldenMean : ∀ i : Nat, (a i && a (i + 1)) = false
  hBoundary : ∀ s : Nat,
    subDiag a (2 * n + 9) 0 s = true ∧
    subDiag a (2 * n + 9) 1 s = true

def Delta9SliceSurvives (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta9CandidateSurvivesFor a n

def Delta9SliceSurvivesBranch (b3 b4 : Bool) (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta9CandidateSurvivesFor a n ∧
    relCarrier a n 3 = b3 ∧ relCarrier a n 4 = b4

theorem Delta9CandidateSurvivesFor.relCarrier_one {a : Nat → Bool} {n : Nat}
    (hSurv : Delta9CandidateSurvivesFor a n) :
    relCarrier a n 1 = true :=
  hSurv.hFirstOne

theorem Delta9CandidateSurvivesFor.relCarrier_two {a : Nat → Bool} {n : Nat}
    (hSurv : Delta9CandidateSurvivesFor a n) :
    relCarrier a n 2 = false :=
  hSurv.hSecondZero

theorem Delta9CandidateSurvivesFor.relCarrier_gm34 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta9CandidateSurvivesFor a n) :
    (relCarrier a n 3 && relCarrier a n 4) = false := by
  dsimp [relCarrier]
  have hIdx : n + 3 = (n + 2) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + 2)

theorem Delta9CandidateSurvivesFor.relCarrier_gm9 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta9CandidateSurvivesFor a n) (s : Nat) :
    (relCarrier a n (4 + s) && relCarrier a n (5 + s)) = false := by
  have h1 : 4 + s = (s + 3) + 1 := by omega
  have h2 : 5 + s = (s + 4) + 1 := by omega
  rw [h1, h2]
  dsimp [relCarrier]
  have hIdx : n + (s + 4) = (n + (s + 3)) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + (s + 3))

theorem Delta9CandidateSurvivesFor.rawWave_odd_probe9 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta9CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (9 + 2 * s) (2 * n + 9 + s) = true := by
  have h1 := (hSurv.hBoundary s).1
  unfold subDiag at h1
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (9 + 2 * s) (2 * n + 9 + s) (s + 0) (by omega)] at h1
  exact h1

theorem Delta9CandidateSurvivesFor.rawWave_even_probe9 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta9CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (10 + 2 * s) (2 * n + 9 + s) = true := by
  have h2 := (hSurv.hBoundary s).2
  unfold subDiag at h2
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (10 + 2 * s) (2 * n + 9 + s) (s + 1) (by omega)] at h2
  exact h2

theorem Delta9CandidateSurvivesFor.even_probe_forces_bit9 {a : Nat → Bool} {n : Nat}
    (hSurv : Delta9CandidateSurvivesFor a n) (s : Nat) :
    relCarrier a n (5 + s) =
      !(rawWave (zeroTop (relCarrier a n) (5 + s)) (10 + 2 * s) (2 * n + 9 + s)) := by
  have hEven := hSurv.rawWave_even_probe9 s
  have hCol : 10 + 2 * s = 2 * (5 + s) := by omega
  rw [hCol] at hEven ⊢
  have hXor := rawWave_even_col_top_bit_xor (relCarrier a n) (5 + s) (by omega) (2 * n + 9 + s) (by omega)
  rw [hXor] at hEven
  revert hEven
  cases relCarrier a n (5 + s) <;>
  cases rawWave (zeroTop (relCarrier a n) (5 + s)) (2 * (5 + s)) (2 * n + 9 + s) <;>
  decide

theorem ValidPeriodicCol.eval_at_progression9 {v : Nat → Bool} {delta p : Nat}
    {trans : List Bool} {per : PTree}
    (hValid : ValidPeriodicCol v delta p trans per)
    (s r M q : Nat)
    (hBase : delta ≤ 2 * r + 9 + s)
    (hDiv : (2 * M) % p = 0) :
    rawWave v delta (2 * (r + q * M) + 9 + s) = evalPeriodicCol delta p trans per (2 * r + 9 + s) := by
  have hMul : 2 * (r + q * M) = 2 * r + q * (2 * M) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc]
  have hSplit : 2 * (r + q * M) + 9 + s = (2 * r + 9 + s) + (q * ((2 * M) / p)) * p := by
    have hExact : ((2 * M) / p) * p = 2 * M := mul_div_exact_of_mod_eq_zero hDiv
    calc
      2 * (r + q * M) + 9 + s = (2 * r + 9 + s) + q * (2 * M) := by omega
      _ = (2 * r + 9 + s) + q * (((2 * M) / p) * p) := by rw [hExact]
      _ = (2 * r + 9 + s) + (q * ((2 * M) / p)) * p := by rw [Nat.mul_assoc]
  rw [hSplit, hValid.periodic_mul (2 * r + 9 + s) hBase (q * ((2 * M) / p)),
      evalPeriodicCol_eq_rawWave hValid (2 * r + 9 + s)]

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
    Generalized to 32 roots (`0 .. 31 mod 32`). -/
theorem reusable_slice_certificate_sound_mod32 (Survives : Nat → Prop)
    (leafOk : Nat → Nat → Nat → TerminalReason → Bool)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 : CertTree)
    (hForest : checkMod32Forest leafOk t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 = true)
    (hLeafSound : ∀ s M r reason,
      leafOk s M r reason = true → ∀ q : Nat, ¬ Survives (r + q * M)) :
    ∀ n : Nat, ¬ Survives n := by
  unfold checkMod32Forest at hForest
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
  have c0_32 := checkCertTree_sound Survives leafOk hLeafSound t0 32 0 p1.1
  have c1_32 := checkCertTree_sound Survives leafOk hLeafSound t1 32 1 p1.2
  have c2_32 := checkCertTree_sound Survives leafOk hLeafSound t2 32 2 p2.2
  have c3_32 := checkCertTree_sound Survives leafOk hLeafSound t3 32 3 p3.2
  have c4_32 := checkCertTree_sound Survives leafOk hLeafSound t4 32 4 p4.2
  have c5_32 := checkCertTree_sound Survives leafOk hLeafSound t5 32 5 p5.2
  have c6_32 := checkCertTree_sound Survives leafOk hLeafSound t6 32 6 p6.2
  have c7_32 := checkCertTree_sound Survives leafOk hLeafSound t7 32 7 p7.2
  have c8_32 := checkCertTree_sound Survives leafOk hLeafSound t8 32 8 p8.2
  have c9_32 := checkCertTree_sound Survives leafOk hLeafSound t9 32 9 p9.2
  have c10_32 := checkCertTree_sound Survives leafOk hLeafSound t10 32 10 p10.2
  have c11_32 := checkCertTree_sound Survives leafOk hLeafSound t11 32 11 p11.2
  have c12_32 := checkCertTree_sound Survives leafOk hLeafSound t12 32 12 p12.2
  have c13_32 := checkCertTree_sound Survives leafOk hLeafSound t13 32 13 p13.2
  have c14_32 := checkCertTree_sound Survives leafOk hLeafSound t14 32 14 p14.2
  have c15_32 := checkCertTree_sound Survives leafOk hLeafSound t15 32 15 p15.2
  have c16_32 := checkCertTree_sound Survives leafOk hLeafSound t16 32 16 p16.2
  have c17_32 := checkCertTree_sound Survives leafOk hLeafSound t17 32 17 p17.2
  have c18_32 := checkCertTree_sound Survives leafOk hLeafSound t18 32 18 p18.2
  have c19_32 := checkCertTree_sound Survives leafOk hLeafSound t19 32 19 p19.2
  have c20_32 := checkCertTree_sound Survives leafOk hLeafSound t20 32 20 p20.2
  have c21_32 := checkCertTree_sound Survives leafOk hLeafSound t21 32 21 p21.2
  have c22_32 := checkCertTree_sound Survives leafOk hLeafSound t22 32 22 p22.2
  have c23_32 := checkCertTree_sound Survives leafOk hLeafSound t23 32 23 p23.2
  have c24_32 := checkCertTree_sound Survives leafOk hLeafSound t24 32 24 p24.2
  have c25_32 := checkCertTree_sound Survives leafOk hLeafSound t25 32 25 p25.2
  have c26_32 := checkCertTree_sound Survives leafOk hLeafSound t26 32 26 p26.2
  have c27_32 := checkCertTree_sound Survives leafOk hLeafSound t27 32 27 p27.2
  have c28_32 := checkCertTree_sound Survives leafOk hLeafSound t28 32 28 p28.2
  have c29_32 := checkCertTree_sound Survives leafOk hLeafSound t29 32 29 p29.2
  have c30_32 := checkCertTree_sound Survives leafOk hLeafSound t30 32 30 p30.2
  have c31_32 := checkCertTree_sound Survives leafOk hLeafSound t31 32 31 p31.2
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


structure ValidStageState9 (u : Nat → Bool) (s : Nat) (st : StageState) : Prop where
  pair : ValidPeriodicPair u (8 + 2 * s) st.1
  hPrev : st.2 = u (4 + s)

def initD9Pair (b3 b4 : Bool) : ColPairState :=
  stepPair 9 false (stepPair 8 b4 (initD7Pair b3))

def initD9Full (b3 b4 : Bool) : StageState :=
  (initD9Pair b3 b4, b4)

theorem initD9Pair_valid (u : Nat → Bool) (hu1 : u 1 = true) (hu2 : u 2 = false)
    (b3 b4 : Bool) (hb3 : b3 = u 3) (hb4 : b4 = u 4) :
    ValidPeriodicPair u 8 (initD9Pair b3 b4) := by
  unfold initD9Pair
  have h67 : ValidPeriodicPair u 6 (initD7Pair b3) :=
    initD7Pair_valid u hu1 hu2 b3 hb3
  have h78 : ValidPeriodicPair u 7 (stepPair 8 b4 (initD7Pair b3)) :=
    stepPair_preserves_valid u 6 b4 (initD7Pair b3) (fun _ => hb4) h67
  exact stepPair_preserves_valid u 7 false (stepPair 8 b4 (initD7Pair b3)) (by omega) h78

theorem initD9Full_valid {a : Nat → Bool} {n : Nat}
    (hSurv : Delta9CandidateSurvivesFor a n) :
    ValidStageState9 (relCarrier a n) 0 (initD9Full (relCarrier a n 3) (relCarrier a n 4)) :=
  ⟨initD9Pair_valid (relCarrier a n) hSurv.relCarrier_one hSurv.relCarrier_two
      (relCarrier a n 3) (relCarrier a n 4) rfl rfl,
   rfl⟩

def advanceStageStatePair9 (s M r : Nat) (st : StageState) : Option StageState :=
  let deltaEven := 10 + 2 * s
  let dBase := 2 * r + 9 + s
  let sEvenFalse := stepPair deltaEven false st.1
  if decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) then
    let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
    if !(st.2 && bNext) then
      let sEvenTrue := flipPairCol1 bNext sEvenFalse
      let sNext := stepPair (11 + 2 * s) false sEvenTrue
      some (sNext, bNext)
    else
      none
  else
    none

def checkTerminalStageStatePair9 (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  match reason with
  | .oddProbe =>
      let deltaOdd := 9 + 2 * s
      let dBase := 2 * r + 9 + s
      decide (deltaOdd ≤ dBase) && ((2 * M) % st.1.1 == 0) &&
      (evalPairCol1 deltaOdd st.1 dBase == false)
  | .gmCollision =>
      let deltaEven := 10 + 2 * s
      let dBase := 2 * r + 9 + s
      let sEvenFalse := stepPair deltaEven false st.1
      let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
      decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) &&
      st.2 && bNext

theorem sEvenFalse_valid9 (u : Nat → Bool) (s : Nat) (pair : ColPairState)
    (hPair : ValidPeriodicPair u (8 + 2 * s) pair) :
    ValidPeriodicPair (zeroTop u (5 + s)) (9 + 2 * s) (stepPair (10 + 2 * s) false pair) := by
  have hPair0 : ValidPeriodicPair (zeroTop u (5 + s)) (8 + 2 * s) pair := by
    apply hPair.congr_carrier
    intro k _hk1 hk2
    have hNe : k ≠ 5 + s := by omega
    simp [zeroTop, hNe]
  have hStep := stepPair_preserves_valid (zeroTop u (5 + s)) (8 + 2 * s) false pair
    (fun _ => by
      have hDiv : (8 + 2 * s + 2) / 2 = 5 + s := by omega
      rw [hDiv]
      simp [zeroTop])
    hPair0
  have hEq1 : 8 + 2 * s + 1 = 9 + 2 * s := by omega
  have hEq2 : 8 + 2 * s + 2 = 10 + 2 * s := by omega
  rw [hEq1, hEq2] at hStep
  exact hStep

theorem even_probe_forces_bNext9 {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta9CandidateSurvivesFor a (r + q * M))
    (pair : ColPairState)
    (hPair : ValidPeriodicPair (relCarrier a (r + q * M)) (8 + 2 * s) pair)
    (hBase : 10 + 2 * s ≤ 2 * r + 9 + s)
    (hDiv : (2 * M) % (stepPair (10 + 2 * s) false pair).1 = 0) :
    (!evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false pair) (2 * r + 9 + s)) =
      relCarrier a (r + q * M) (5 + s) := by
  have hFalsePair := sEvenFalse_valid9 (relCarrier a (r + q * M)) s pair hPair
  have hCol1 := hFalsePair.col1_eq (by omega : 9 + 2 * s + 1 = 10 + 2 * s)
  have hEval := hCol1.eval_at_progression9 s r M q hBase hDiv
  unfold evalPairCol1
  rw [← hEval]
  exact (hSurv.even_probe_forces_bit9 s).symm

theorem advanceStageStatePair9_sound {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta9CandidateSurvivesFor a (r + q * M))
    (st st' : StageState)
    (hValid : ValidStageState9 (relCarrier a (r + q * M)) s st)
    (hAdv : advanceStageStatePair9 s M r st = some st') :
    ValidStageState9 (relCarrier a (r + q * M)) (s + 1) st' := by
  unfold advanceStageStatePair9 at hAdv
  dsimp only at hAdv
  split at hAdv
  · rename_i hCond1
    split at hAdv
    · injection hAdv with hSt'
      subst hSt'
      have hSplit1 := bool_and2_eq_true hCond1
      have hBase : 10 + 2 * s ≤ 2 * r + 9 + s := of_decide_eq_true hSplit1.1
      have hDiv : (2 * M) % (stepPair (10 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit1.2
      let bNext := !(evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false st.1) (2 * r + 9 + s))
      have hbNext : bNext = relCarrier a (r + q * M) (5 + s) :=
        even_probe_forces_bNext9 hSurv st.1 hValid.pair hBase hDiv
      have hFalsePair := sEvenFalse_valid9 (relCarrier a (r + q * M)) s st.1 hValid.pair
      have hFlip : ValidPeriodicPair (relCarrier a (r + q * M)) (9 + 2 * s)
          (flipPairCol1 bNext (stepPair (10 + 2 * s) false st.1)) := by
        have hEqOdd : 2 * (5 + s) - 1 = 9 + 2 * s := by omega
        rw [← hEqOdd] at hFalsePair ⊢
        exact flipPairCol1_valid (relCarrier a (r + q * M)) (5 + s) (by omega) bNext hbNext
          (stepPair (10 + 2 * s) false st.1) hFalsePair
      have hNextPair := stepPair_preserves_valid (relCarrier a (r + q * M)) (9 + 2 * s) false
        (flipPairCol1 bNext (stepPair (10 + 2 * s) false st.1)) (by omega) hFlip
      have hEq1 : 9 + 2 * s + 1 = 8 + 2 * (s + 1) := by omega
      have hEq2 : 9 + 2 * s + 2 = 11 + 2 * s := by omega
      rw [hEq1, hEq2] at hNextPair
      refine ⟨hNextPair, ?_⟩
      dsimp only
      have hIdx : 4 + (s + 1) = 5 + s := by omega
      rw [hIdx]
      exact hbNext
    · contradiction
  · contradiction

theorem checkTerminalStageStatePair9_sound {a : Nat → Bool} {s M r q : Nat}
    (hSurv : Delta9CandidateSurvivesFor a (r + q * M))
    (reason : TerminalReason) (st : StageState)
    (hValid : ValidStageState9 (relCarrier a (r + q * M)) s st)
    (hTerm : checkTerminalStageStatePair9 s M r reason st = true) :
    False := by
  cases reason with
  | oddProbe =>
      unfold checkTerminalStageStatePair9 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and3_eq_true hTerm
      have hBase : 9 + 2 * s ≤ 2 * r + 9 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % st.1.1 = 0 := of_decide_eq_true hSplit.2.1
      have hEvalFalse : evalPairCol1 (9 + 2 * s) st.1 (2 * r + 9 + s) = false :=
        bool_eq_false_of_beq _ hSplit.2.2
      have hCol1 := hValid.pair.col1_eq (by omega : 8 + 2 * s + 1 = 9 + 2 * s)
      have hEval := hCol1.eval_at_progression9 s r M q hBase hDiv
      have hTrue := hSurv.rawWave_odd_probe9 s
      unfold evalPairCol1 at hEvalFalse
      rw [hEval, hEvalFalse] at hTrue
      contradiction
  | gmCollision =>
      unfold checkTerminalStageStatePair9 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and4_eq_true _ _ _ _ hTerm
      have hBase : 10 + 2 * s ≤ 2 * r + 9 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % (stepPair (10 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit.2.1
      have hbNext : (!evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false st.1) (2 * r + 9 + s)) =
          relCarrier a (r + q * M) (5 + s) :=
        even_probe_forces_bNext9 hSurv st.1 hValid.pair hBase hDiv
      have hGM := hSurv.relCarrier_gm9 s
      rw [← hValid.hPrev, ← hbNext, hSplit.2.2.1, hSplit.2.2.2] at hGM
      contradiction

def runStagesToLeaf9 (M r : Nat) : Nat → Nat → StageState → Option StageState
  | 0, _, st => some st
  | rem + 1, k, st =>
      match advanceStageStatePair9 k M r st with
      | some st' => runStagesToLeaf9 M r rem (k + 1) st'
      | none => none

def checkLeafSemD9 (b3 b4 : Bool) (s M r : Nat) (reason : TerminalReason) : Bool :=
  match runStagesToLeaf9 M r s 0 (initD9Full b3 b4) with
  | some st => checkTerminalStageStatePair9 s M r reason st
  | none => false

theorem runStagesToLeaf9_sound {a : Nat → Bool} {M r q : Nat}
    (hSurv : Delta9CandidateSurvivesFor a (r + q * M)) :
    ∀ (rem k : Nat) (st stFinal : StageState),
      ValidStageState9 (relCarrier a (r + q * M)) k st →
      runStagesToLeaf9 M r rem k st = some stFinal →
      ValidStageState9 (relCarrier a (r + q * M)) (k + rem) stFinal
  | 0, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf9] at hRun
      injection hRun with hEq
      subst hEq
      have hAdd : k + 0 = k := by omega
      rw [hAdd]
      exact hValid
  | rem + 1, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf9] at hRun
      cases hAdv : advanceStageStatePair9 k M r st with
      | none =>
          rw [hAdv] at hRun
          contradiction
      | some st' =>
          rw [hAdv] at hRun
          have hValid' := advanceStageStatePair9_sound hSurv st st' hValid hAdv
          have ih := runStagesToLeaf9_sound hSurv rem (k + 1) st' stFinal hValid' hRun
          have hAdd : (k + 1) + rem = k + (rem + 1) := by omega
          rw [hAdd] at ih
          exact ih

theorem checkLeafSemD9_sound :
    ∀ (b3 b4 : Bool) (s M r : Nat) (reason : TerminalReason),
      checkLeafSemD9 b3 b4 s M r reason = true →
      ∀ q : Nat, ¬ Delta9SliceSurvivesBranch b3 b4 (r + q * M) := by
  intro b3 b4 s M r reason hLeaf q ⟨a, hSurv, hb3, hb4⟩
  unfold checkLeafSemD9 at hLeaf
  cases hRun : runStagesToLeaf9 M r s 0 (initD9Full b3 b4) with
  | none =>
      rw [hRun] at hLeaf
      contradiction
  | some stFinal =>
      rw [hRun] at hLeaf
      have hInit : ValidStageState9 (relCarrier a (r + q * M)) 0 (initD9Full b3 b4) := by
        rw [← hb3, ← hb4]
        exact initD9Full_valid hSurv
      have hFinal0 := runStagesToLeaf9_sound hSurv s 0 (initD9Full b3 b4) stFinal hInit hRun
      have hZeroAdd : 0 + s = s := by omega
      rw [hZeroAdd] at hFinal0
      exact checkTerminalStageStatePair9_sound hSurv reason stFinal hFinal0 hLeaf

def checkLeafSemD9Lift (b3 b4 : Bool) (s M r : Nat) (reason : TerminalReason) : Bool :=
  checkLeafSemD9 b3 b4 s M r reason ||
  (decide (r < 2) && checkLeafSemD9 b3 b4 s M (r + M) reason)

theorem checkLeafSemD9Lift_sound :
    ∀ (b3 b4 : Bool) (s M r : Nat) (reason : TerminalReason),
      checkLeafSemD9Lift b3 b4 s M r reason = true →
      ∀ q : Nat, ¬ Delta9SliceSurvivesBranch b3 b4 (r + q * M) := by
  intro b3 b4 s M r reason h q hSurv
  by_cases h1 : checkLeafSemD9 b3 b4 s M r reason = true
  · exact checkLeafSemD9_sound b3 b4 s M r reason h1 q hSurv
  · have hor : checkLeafSemD9 b3 b4 s M r reason = true ∨
        (decide (r < 2) && checkLeafSemD9 b3 b4 s M (r + M) reason) = true := by
      unfold checkLeafSemD9Lift at h
      cases hc : checkLeafSemD9 b3 b4 s M r reason with
      | true => exact Or.inl rfl
      | false =>
          cases hd : (decide (r < 2) && checkLeafSemD9 b3 b4 s M (r + M) reason) with
          | true => exact Or.inr rfl
          | false =>
              rw [hc, hd] at h
              simp at h
    have h2 : (decide (r < 2) && checkLeafSemD9 b3 b4 s M (r + M) reason) = true := by
      cases hor with
      | inl hA => exact absurd hA h1
      | inr hB => exact hB
    have hAnd := bool_and2_eq_true h2
    have hr : r < 2 := of_decide_eq_true hAnd.1
    cases q with
    | zero =>
        obtain ⟨a, hCand, -, -⟩ := hSurv
        have h2le := hCand.hBranchA
        simp only [Nat.zero_mul, Nat.add_zero] at h2le
        omega
    | succ q' =>
        have hLift := checkLeafSemD9_sound b3 b4 s M (r + M) reason hAnd.2 q'
        have hEq : r + (q' + 1) * M = (r + M) + q' * M := by
          rw [Nat.succ_mul]
          omega
        rw [hEq] at hSurv
        exact hLift hSurv

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def delta9LeafOkFF (stage M r : Nat) (reason : TerminalReason) : Bool := 
  match stage, M, r, reason with
  | 0, 32, 2, .oddProbe => true
  | 0, 32, 6, .oddProbe => true
  | 0, 32, 7, .oddProbe => true
  | 0, 32, 8, .oddProbe => true
  | 0, 32, 10, .oddProbe => true
  | 0, 32, 11, .oddProbe => true
  | 0, 32, 12, .oddProbe => true
  | 0, 32, 13, .oddProbe => true
  | 0, 32, 14, .oddProbe => true
  | 0, 32, 15, .oddProbe => true
  | 0, 32, 16, .oddProbe => true
  | 0, 32, 17, .oddProbe => true
  | 0, 32, 19, .oddProbe => true
  | 0, 32, 20, .oddProbe => true
  | 0, 32, 21, .oddProbe => true
  | 0, 32, 25, .oddProbe => true
  | 1, 64, 0, .oddProbe => true
  | 1, 64, 1, .oddProbe => true
  | 1, 64, 3, .oddProbe => true
  | 1, 64, 22, .oddProbe => true
  | 1, 64, 23, .oddProbe => true
  | 1, 64, 27, .oddProbe => true
  | 1, 64, 28, .oddProbe => true
  | 1, 64, 29, .oddProbe => true
  | 1, 64, 30, .oddProbe => true
  | 1, 64, 31, .oddProbe => true
  | 1, 64, 32, .oddProbe => true
  | 1, 64, 33, .oddProbe => true
  | 1, 64, 35, .oddProbe => true
  | 1, 64, 36, .gmCollision => true
  | 1, 64, 50, .gmCollision => true
  | 1, 64, 54, .oddProbe => true
  | 1, 64, 55, .oddProbe => true
  | 1, 64, 58, .gmCollision => true
  | 1, 64, 59, .oddProbe => true
  | 1, 64, 60, .oddProbe => true
  | 1, 64, 61, .oddProbe => true
  | 1, 64, 62, .oddProbe => true
  | 1, 64, 63, .oddProbe => true
  | 2, 128, 5, .oddProbe => true
  | 2, 128, 18, .oddProbe => true
  | 2, 128, 24, .oddProbe => true
  | 2, 128, 41, .oddProbe => true
  | 2, 128, 56, .oddProbe => true
  | 2, 128, 68, .oddProbe => true
  | 2, 128, 73, .oddProbe => true
  | 2, 128, 90, .oddProbe => true
  | 2, 128, 101, .oddProbe => true
  | 2, 128, 120, .gmCollision => true
  | 3, 128, 4, .oddProbe => true
  | 3, 256, 9, .oddProbe => true
  | 3, 256, 37, .gmCollision => true
  | 3, 256, 69, .oddProbe => true
  | 3, 256, 88, .oddProbe => true
  | 3, 256, 105, .oddProbe => true
  | 3, 256, 165, .oddProbe => true
  | 4, 256, 154, .oddProbe => true
  | 4, 256, 210, .oddProbe => true
  | 4, 512, 137, .oddProbe => true
  | 4, 512, 216, .oddProbe => true
  | 4, 512, 393, .oddProbe => true
  | 4, 512, 472, .oddProbe => true
  | 5, 1024, 82, .gmCollision => true
  | 5, 1024, 233, .oddProbe => true
  | 5, 1024, 282, .oddProbe => true
  | 5, 1024, 338, .oddProbe => true
  | 5, 1024, 453, .oddProbe => true
  | 5, 1024, 709, .oddProbe => true
  | 5, 1024, 745, .gmCollision => true
  | 5, 1024, 794, .oddProbe => true
  | 5, 1024, 850, .oddProbe => true
  | 5, 1024, 1001, .oddProbe => true
  | 6, 1024, 26, .oddProbe => true
  | 6, 1024, 965, .gmCollision => true
  | 6, 2048, 489, .oddProbe => true
  | 7, 2048, 538, .gmCollision => true
  | 7, 4096, 197, .oddProbe => true
  | 7, 4096, 1618, .oddProbe => true
  | 7, 4096, 2245, .oddProbe => true
  | 7, 4096, 2642, .gmCollision => true
  | 7, 4096, 3269, .gmCollision => true
  | 7, 4096, 3666, .oddProbe => true
  | 8, 4096, 594, .oddProbe => true
  | 8, 4096, 1513, .oddProbe => true
  | 8, 4096, 1562, .oddProbe => true
  | 9, 8192, 1221, .oddProbe => true
  | 9, 8192, 3610, .oddProbe => true
  | 9, 16384, 7657, .oddProbe => true
  | 9, 16384, 15849, .oddProbe => true
  | 10, 8192, 5317, .oddProbe => true
  | 10, 16384, 7706, .oddProbe => true
  | 10, 16384, 15898, .oddProbe => true
  | 10, 32768, 3561, .oddProbe => true
  | 10, 32768, 11753, .oddProbe => true
  | 10, 32768, 19945, .oddProbe => true
  | 10, 32768, 28137, .oddProbe => true
  | _, _, _, _ => false

def delta9TreeFF0 : CertTree :=
  .split2 0 32 0 (.leaf 1 64 0 .oddProbe) (.leaf 1 64 32 .oddProbe)

def delta9TreeFF1 : CertTree :=
  .split2 0 32 1 (.leaf 1 64 1 .oddProbe) (.leaf 1 64 33 .oddProbe)

def delta9TreeFF2 : CertTree :=
  .leaf 0 32 2 .oddProbe

def delta9TreeFF3 : CertTree :=
  .split2 0 32 3 (.leaf 1 64 3 .oddProbe) (.leaf 1 64 35 .oddProbe)

def delta9TreeFF4 : CertTree :=
  .split2 0 32 4 (.split2 1 64 4 (.step1 2 128 4 (.leaf 3 128 4 .oddProbe)) (.leaf 2 128 68 .oddProbe)) (.leaf 1 64 36 .gmCollision)

def delta9TreeFF5 : CertTree :=
  .split2 0 32 5 (.split2 1 64 5 (.leaf 2 128 5 .oddProbe) (.split2 2 128 69 (.leaf 3 256 69 .oddProbe) (.split2 3 256 197 (.split2 4 512 197 (.step1 5 1024 197 (.split4 6 1024 197 (.leaf 7 4096 197 .oddProbe) (.split2 7 4096 1221 (.step1 8 8192 1221 (.leaf 9 8192 1221 .oddProbe)) (.step1 8 8192 5317 (.step1 9 8192 5317 (.leaf 10 8192 5317 .oddProbe)))) (.leaf 7 4096 2245 .oddProbe) (.leaf 7 4096 3269 .gmCollision))) (.leaf 5 1024 709 .oddProbe)) (.split2 4 512 453 (.leaf 5 1024 453 .oddProbe) (.step1 5 1024 965 (.leaf 6 1024 965 .gmCollision)))))) (.split2 1 64 37 (.split2 2 128 37 (.leaf 3 256 37 .gmCollision) (.leaf 3 256 165 .oddProbe)) (.leaf 2 128 101 .oddProbe))

def delta9TreeFF6 : CertTree :=
  .leaf 0 32 6 .oddProbe

def delta9TreeFF7 : CertTree :=
  .leaf 0 32 7 .oddProbe

def delta9TreeFF8 : CertTree :=
  .leaf 0 32 8 .oddProbe

def delta9TreeFF9 : CertTree :=
  .split2 0 32 9 (.split2 1 64 9 (.split2 2 128 9 (.leaf 3 256 9 .oddProbe) (.split2 3 256 137 (.leaf 4 512 137 .oddProbe) (.leaf 4 512 393 .oddProbe))) (.leaf 2 128 73 .oddProbe)) (.split2 1 64 41 (.leaf 2 128 41 .oddProbe) (.split2 2 128 105 (.leaf 3 256 105 .oddProbe) (.split2 3 256 233 (.split2 4 512 233 (.leaf 5 1024 233 .oddProbe) (.leaf 5 1024 745 .gmCollision)) (.split2 4 512 489 (.split2 5 1024 489 (.leaf 6 2048 489 .oddProbe) (.step1 6 2048 1513 (.split2 7 2048 1513 (.leaf 8 4096 1513 .oddProbe) (.split4 8 4096 3561 (.split2 9 16384 3561 (.leaf 10 32768 3561 .oddProbe) (.leaf 10 32768 19945 .oddProbe)) (.leaf 9 16384 7657 .oddProbe) (.split2 9 16384 11753 (.leaf 10 32768 11753 .oddProbe) (.leaf 10 32768 28137 .oddProbe)) (.leaf 9 16384 15849 .oddProbe))))) (.leaf 5 1024 1001 .oddProbe)))))

def delta9TreeFF10 : CertTree :=
  .leaf 0 32 10 .oddProbe

def delta9TreeFF11 : CertTree :=
  .leaf 0 32 11 .oddProbe

def delta9TreeFF12 : CertTree :=
  .leaf 0 32 12 .oddProbe

def delta9TreeFF13 : CertTree :=
  .leaf 0 32 13 .oddProbe

def delta9TreeFF14 : CertTree :=
  .leaf 0 32 14 .oddProbe

def delta9TreeFF15 : CertTree :=
  .leaf 0 32 15 .oddProbe

def delta9TreeFF16 : CertTree :=
  .leaf 0 32 16 .oddProbe

def delta9TreeFF17 : CertTree :=
  .leaf 0 32 17 .oddProbe

def delta9TreeFF18 : CertTree :=
  .split2 0 32 18 (.split2 1 64 18 (.leaf 2 128 18 .oddProbe) (.step1 2 128 82 (.split2 3 128 82 (.split4 4 256 82 (.leaf 5 1024 82 .gmCollision) (.leaf 5 1024 338 .oddProbe) (.split2 5 1024 594 (.split2 6 2048 594 (.step1 7 4096 594 (.leaf 8 4096 594 .oddProbe)) (.leaf 7 4096 2642 .gmCollision)) (.split2 6 2048 1618 (.leaf 7 4096 1618 .oddProbe) (.leaf 7 4096 3666 .oddProbe))) (.leaf 5 1024 850 .oddProbe)) (.leaf 4 256 210 .oddProbe)))) (.leaf 1 64 50 .gmCollision)

def delta9TreeFF19 : CertTree :=
  .leaf 0 32 19 .oddProbe

def delta9TreeFF20 : CertTree :=
  .leaf 0 32 20 .oddProbe

def delta9TreeFF21 : CertTree :=
  .leaf 0 32 21 .oddProbe

def delta9TreeFF22 : CertTree :=
  .split2 0 32 22 (.leaf 1 64 22 .oddProbe) (.leaf 1 64 54 .oddProbe)

def delta9TreeFF23 : CertTree :=
  .split2 0 32 23 (.leaf 1 64 23 .oddProbe) (.leaf 1 64 55 .oddProbe)

def delta9TreeFF24 : CertTree :=
  .split2 0 32 24 (.split2 1 64 24 (.leaf 2 128 24 .oddProbe) (.split2 2 128 88 (.leaf 3 256 88 .oddProbe) (.split2 3 256 216 (.leaf 4 512 216 .oddProbe) (.leaf 4 512 472 .oddProbe)))) (.split2 1 64 56 (.leaf 2 128 56 .oddProbe) (.leaf 2 128 120 .gmCollision))

def delta9TreeFF25 : CertTree :=
  .leaf 0 32 25 .oddProbe

def delta9TreeFF26 : CertTree :=
  .split2 0 32 26 (.split2 1 64 26 (.step1 2 128 26 (.split2 3 128 26 (.split4 4 256 26 (.step1 5 1024 26 (.leaf 6 1024 26 .oddProbe)) (.leaf 5 1024 282 .oddProbe) (.step1 5 1024 538 (.split2 6 1024 538 (.leaf 7 2048 538 .gmCollision) (.split2 7 2048 1562 (.leaf 8 4096 1562 .oddProbe) (.split2 8 4096 3610 (.leaf 9 8192 3610 .oddProbe) (.split2 9 8192 7706 (.leaf 10 16384 7706 .oddProbe) (.leaf 10 16384 15898 .oddProbe)))))) (.leaf 5 1024 794 .oddProbe)) (.leaf 4 256 154 .oddProbe))) (.leaf 2 128 90 .oddProbe)) (.leaf 1 64 58 .gmCollision)

def delta9TreeFF27 : CertTree :=
  .split2 0 32 27 (.leaf 1 64 27 .oddProbe) (.leaf 1 64 59 .oddProbe)

def delta9TreeFF28 : CertTree :=
  .split2 0 32 28 (.leaf 1 64 28 .oddProbe) (.leaf 1 64 60 .oddProbe)

def delta9TreeFF29 : CertTree :=
  .split2 0 32 29 (.leaf 1 64 29 .oddProbe) (.leaf 1 64 61 .oddProbe)

def delta9TreeFF30 : CertTree :=
  .split2 0 32 30 (.leaf 1 64 30 .oddProbe) (.leaf 1 64 62 .oddProbe)

def delta9TreeFF31 : CertTree :=
  .split2 0 32 31 (.leaf 1 64 31 .oddProbe) (.leaf 1 64 63 .oddProbe)

theorem delta9_forestFF_node_count_eq_164 :
    treeNodeCount delta9TreeFF0 +
    treeNodeCount delta9TreeFF1 +
    treeNodeCount delta9TreeFF2 +
    treeNodeCount delta9TreeFF3 +
    treeNodeCount delta9TreeFF4 +
    treeNodeCount delta9TreeFF5 +
    treeNodeCount delta9TreeFF6 +
    treeNodeCount delta9TreeFF7 +
    treeNodeCount delta9TreeFF8 +
    treeNodeCount delta9TreeFF9 +
    treeNodeCount delta9TreeFF10 +
    treeNodeCount delta9TreeFF11 +
    treeNodeCount delta9TreeFF12 +
    treeNodeCount delta9TreeFF13 +
    treeNodeCount delta9TreeFF14 +
    treeNodeCount delta9TreeFF15 +
    treeNodeCount delta9TreeFF16 +
    treeNodeCount delta9TreeFF17 +
    treeNodeCount delta9TreeFF18 +
    treeNodeCount delta9TreeFF19 +
    treeNodeCount delta9TreeFF20 +
    treeNodeCount delta9TreeFF21 +
    treeNodeCount delta9TreeFF22 +
    treeNodeCount delta9TreeFF23 +
    treeNodeCount delta9TreeFF24 +
    treeNodeCount delta9TreeFF25 +
    treeNodeCount delta9TreeFF26 +
    treeNodeCount delta9TreeFF27 +
    treeNodeCount delta9TreeFF28 +
    treeNodeCount delta9TreeFF29 +
    treeNodeCount delta9TreeFF30 +
    treeNodeCount delta9TreeFF31 = 164 := rfl

theorem delta9_forestFF_valid :
    checkMod32Forest delta9LeafOkFF
      delta9TreeFF0 delta9TreeFF1 delta9TreeFF2 delta9TreeFF3
      delta9TreeFF4 delta9TreeFF5 delta9TreeFF6 delta9TreeFF7
      delta9TreeFF8 delta9TreeFF9 delta9TreeFF10 delta9TreeFF11
      delta9TreeFF12 delta9TreeFF13 delta9TreeFF14 delta9TreeFF15
      delta9TreeFF16 delta9TreeFF17 delta9TreeFF18 delta9TreeFF19
      delta9TreeFF20 delta9TreeFF21 delta9TreeFF22 delta9TreeFF23
      delta9TreeFF24 delta9TreeFF25 delta9TreeFF26 delta9TreeFF27
      delta9TreeFF28 delta9TreeFF29 delta9TreeFF30 delta9TreeFF31 = true := by
  decide

theorem delta9_forestFF_sem_valid :
    checkMod32Forest (checkLeafSemD9Lift false false)
      delta9TreeFF0 delta9TreeFF1 delta9TreeFF2 delta9TreeFF3
      delta9TreeFF4 delta9TreeFF5 delta9TreeFF6 delta9TreeFF7
      delta9TreeFF8 delta9TreeFF9 delta9TreeFF10 delta9TreeFF11
      delta9TreeFF12 delta9TreeFF13 delta9TreeFF14 delta9TreeFF15
      delta9TreeFF16 delta9TreeFF17 delta9TreeFF18 delta9TreeFF19
      delta9TreeFF20 delta9TreeFF21 delta9TreeFF22 delta9TreeFF23
      delta9TreeFF24 delta9TreeFF25 delta9TreeFF26 delta9TreeFF27
      delta9TreeFF28 delta9TreeFF29 delta9TreeFF30 delta9TreeFF31 = true := by
  decide

theorem delta9_branch_FF_complete_exclusion :
    ∀ n : Nat, ¬ Delta9SliceSurvivesBranch false false n :=
  reusable_slice_certificate_sound_mod32 (Delta9SliceSurvivesBranch false false) (checkLeafSemD9Lift false false)
      delta9TreeFF0 delta9TreeFF1 delta9TreeFF2 delta9TreeFF3
      delta9TreeFF4 delta9TreeFF5 delta9TreeFF6 delta9TreeFF7
      delta9TreeFF8 delta9TreeFF9 delta9TreeFF10 delta9TreeFF11
      delta9TreeFF12 delta9TreeFF13 delta9TreeFF14 delta9TreeFF15
      delta9TreeFF16 delta9TreeFF17 delta9TreeFF18 delta9TreeFF19
      delta9TreeFF20 delta9TreeFF21 delta9TreeFF22 delta9TreeFF23
      delta9TreeFF24 delta9TreeFF25 delta9TreeFF26 delta9TreeFF27
      delta9TreeFF28 delta9TreeFF29 delta9TreeFF30 delta9TreeFF31
    delta9_forestFF_sem_valid (checkLeafSemD9Lift_sound false false)

def delta9LeafOkFT (stage M r : Nat) (reason : TerminalReason) : Bool := 
  match stage, M, r, reason with
  | 0, 32, 1, .oddProbe => true
  | 0, 32, 2, .oddProbe => true
  | 0, 32, 3, .oddProbe => true
  | 0, 32, 4, .oddProbe => true
  | 0, 32, 7, .oddProbe => true
  | 0, 32, 11, .oddProbe => true
  | 0, 32, 12, .oddProbe => true
  | 0, 32, 14, .oddProbe => true
  | 0, 32, 15, .gmCollision => true
  | 0, 32, 16, .oddProbe => true
  | 0, 32, 18, .gmCollision => true
  | 0, 32, 19, .gmCollision => true
  | 0, 32, 20, .gmCollision => true
  | 0, 32, 21, .oddProbe => true
  | 0, 32, 22, .oddProbe => true
  | 0, 32, 24, .oddProbe => true
  | 0, 32, 25, .oddProbe => true
  | 0, 32, 26, .oddProbe => true
  | 0, 32, 29, .oddProbe => true
  | 0, 32, 30, .gmCollision => true
  | 0, 32, 31, .oddProbe => true
  | 1, 64, 0, .oddProbe => true
  | 1, 64, 27, .oddProbe => true
  | 1, 64, 28, .oddProbe => true
  | 1, 64, 32, .oddProbe => true
  | 1, 64, 59, .oddProbe => true
  | 1, 64, 60, .oddProbe => true
  | 2, 128, 8, .oddProbe => true
  | 2, 128, 9, .oddProbe => true
  | 2, 128, 17, .oddProbe => true
  | 2, 128, 23, .oddProbe => true
  | 2, 128, 37, .oddProbe => true
  | 2, 128, 38, .gmCollision => true
  | 2, 128, 41, .oddProbe => true
  | 2, 128, 42, .oddProbe => true
  | 2, 128, 45, .gmCollision => true
  | 2, 128, 69, .oddProbe => true
  | 2, 128, 70, .oddProbe => true
  | 2, 128, 72, .gmCollision => true
  | 2, 128, 74, .oddProbe => true
  | 2, 128, 77, .oddProbe => true
  | 2, 128, 81, .gmCollision => true
  | 2, 128, 87, .gmCollision => true
  | 2, 128, 102, .oddProbe => true
  | 2, 128, 104, .oddProbe => true
  | 2, 128, 105, .gmCollision => true
  | 2, 128, 109, .oddProbe => true
  | 2, 128, 113, .oddProbe => true
  | 2, 128, 119, .oddProbe => true
  | 3, 128, 13, .gmCollision => true
  | 3, 128, 49, .oddProbe => true
  | 3, 128, 55, .gmCollision => true
  | 3, 128, 73, .gmCollision => true
  | 4, 256, 10, .oddProbe => true
  | 4, 256, 101, .oddProbe => true
  | 4, 256, 106, .gmCollision => true
  | 4, 256, 133, .oddProbe => true
  | 4, 256, 138, .gmCollision => true
  | 4, 256, 234, .oddProbe => true
  | 5, 512, 134, .oddProbe => true
  | 5, 512, 168, .oddProbe => true
  | 5, 512, 229, .oddProbe => true
  | 5, 512, 261, .oddProbe => true
  | 5, 512, 262, .oddProbe => true
  | 5, 512, 296, .oddProbe => true
  | 5, 512, 390, .gmCollision => true
  | 5, 512, 424, .gmCollision => true
  | 6, 512, 5, .oddProbe => true
  | 6, 1024, 40, .oddProbe => true
  | 6, 1024, 518, .oddProbe => true
  | 6, 1024, 997, .gmCollision => true
  | 7, 2048, 6, .gmCollision => true
  | 7, 2048, 485, .oddProbe => true
  | 7, 2048, 552, .oddProbe => true
  | 7, 2048, 1576, .oddProbe => true
  | 8, 2048, 1509, .gmCollision => true
  | 9, 4096, 3078, .gmCollision => true
  | 10, 8192, 5126, .oddProbe => true
  | 11, 16384, 1030, .oddProbe => true
  | 11, 16384, 9222, .oddProbe => true
  | _, _, _, _ => false

def delta9TreeFT0 : CertTree :=
  .split2 0 32 0 (.leaf 1 64 0 .oddProbe) (.leaf 1 64 32 .oddProbe)

def delta9TreeFT1 : CertTree :=
  .leaf 0 32 1 .oddProbe

def delta9TreeFT2 : CertTree :=
  .leaf 0 32 2 .oddProbe

def delta9TreeFT3 : CertTree :=
  .leaf 0 32 3 .oddProbe

def delta9TreeFT4 : CertTree :=
  .leaf 0 32 4 .oddProbe

def delta9TreeFT5 : CertTree :=
  .split2 0 32 5 (.split2 1 64 5 (.step1 2 128 5 (.split2 3 128 5 (.split2 4 256 5 (.step1 5 512 5 (.leaf 6 512 5 .oddProbe)) (.leaf 5 512 261 .oddProbe)) (.leaf 4 256 133 .oddProbe))) (.leaf 2 128 69 .oddProbe)) (.split2 1 64 37 (.leaf 2 128 37 .oddProbe) (.step1 2 128 101 (.split2 3 128 101 (.leaf 4 256 101 .oddProbe) (.split2 4 256 229 (.leaf 5 512 229 .oddProbe) (.split2 5 512 485 (.split2 6 1024 485 (.leaf 7 2048 485 .oddProbe) (.step1 7 2048 1509 (.leaf 8 2048 1509 .gmCollision))) (.leaf 6 1024 997 .gmCollision))))))

def delta9TreeFT6 : CertTree :=
  .split2 0 32 6 (.split2 1 64 6 (.step1 2 128 6 (.split2 3 128 6 (.split2 4 256 6 (.split2 5 512 6 (.split2 6 1024 6 (.leaf 7 2048 6 .gmCollision) (.step1 7 2048 1030 (.split2 8 2048 1030 (.split2 9 4096 1030 (.split2 10 8192 1030 (.leaf 11 16384 1030 .oddProbe) (.leaf 11 16384 9222 .oddProbe)) (.leaf 10 8192 5126 .oddProbe)) (.leaf 9 4096 3078 .gmCollision)))) (.leaf 6 1024 518 .oddProbe)) (.leaf 5 512 262 .oddProbe)) (.split2 4 256 134 (.leaf 5 512 134 .oddProbe) (.leaf 5 512 390 .gmCollision)))) (.leaf 2 128 70 .oddProbe)) (.split2 1 64 38 (.leaf 2 128 38 .gmCollision) (.leaf 2 128 102 .oddProbe))

def delta9TreeFT7 : CertTree :=
  .leaf 0 32 7 .oddProbe

def delta9TreeFT8 : CertTree :=
  .split2 0 32 8 (.split2 1 64 8 (.leaf 2 128 8 .oddProbe) (.leaf 2 128 72 .gmCollision)) (.split2 1 64 40 (.step1 2 128 40 (.split2 3 128 40 (.split2 4 256 40 (.split2 5 512 40 (.leaf 6 1024 40 .oddProbe) (.split2 6 1024 552 (.leaf 7 2048 552 .oddProbe) (.leaf 7 2048 1576 .oddProbe))) (.leaf 5 512 296 .oddProbe)) (.split2 4 256 168 (.leaf 5 512 168 .oddProbe) (.leaf 5 512 424 .gmCollision)))) (.leaf 2 128 104 .oddProbe))

def delta9TreeFT9 : CertTree :=
  .split2 0 32 9 (.split2 1 64 9 (.leaf 2 128 9 .oddProbe) (.step1 2 128 73 (.leaf 3 128 73 .gmCollision))) (.split2 1 64 41 (.leaf 2 128 41 .oddProbe) (.leaf 2 128 105 .gmCollision))

def delta9TreeFT10 : CertTree :=
  .split2 0 32 10 (.split2 1 64 10 (.step1 2 128 10 (.split2 3 128 10 (.leaf 4 256 10 .oddProbe) (.leaf 4 256 138 .gmCollision))) (.leaf 2 128 74 .oddProbe)) (.split2 1 64 42 (.leaf 2 128 42 .oddProbe) (.step1 2 128 106 (.split2 3 128 106 (.leaf 4 256 106 .gmCollision) (.leaf 4 256 234 .oddProbe))))

def delta9TreeFT11 : CertTree :=
  .leaf 0 32 11 .oddProbe

def delta9TreeFT12 : CertTree :=
  .leaf 0 32 12 .oddProbe

def delta9TreeFT13 : CertTree :=
  .split2 0 32 13 (.split2 1 64 13 (.step1 2 128 13 (.leaf 3 128 13 .gmCollision)) (.leaf 2 128 77 .oddProbe)) (.split2 1 64 45 (.leaf 2 128 45 .gmCollision) (.leaf 2 128 109 .oddProbe))

def delta9TreeFT14 : CertTree :=
  .leaf 0 32 14 .oddProbe

def delta9TreeFT15 : CertTree :=
  .leaf 0 32 15 .gmCollision

def delta9TreeFT16 : CertTree :=
  .leaf 0 32 16 .oddProbe

def delta9TreeFT17 : CertTree :=
  .split2 0 32 17 (.split2 1 64 17 (.leaf 2 128 17 .oddProbe) (.leaf 2 128 81 .gmCollision)) (.split2 1 64 49 (.step1 2 128 49 (.leaf 3 128 49 .oddProbe)) (.leaf 2 128 113 .oddProbe))

def delta9TreeFT18 : CertTree :=
  .leaf 0 32 18 .gmCollision

def delta9TreeFT19 : CertTree :=
  .leaf 0 32 19 .gmCollision

def delta9TreeFT20 : CertTree :=
  .leaf 0 32 20 .gmCollision

def delta9TreeFT21 : CertTree :=
  .leaf 0 32 21 .oddProbe

def delta9TreeFT22 : CertTree :=
  .leaf 0 32 22 .oddProbe

def delta9TreeFT23 : CertTree :=
  .split2 0 32 23 (.split2 1 64 23 (.leaf 2 128 23 .oddProbe) (.leaf 2 128 87 .gmCollision)) (.split2 1 64 55 (.step1 2 128 55 (.leaf 3 128 55 .gmCollision)) (.leaf 2 128 119 .oddProbe))

def delta9TreeFT24 : CertTree :=
  .leaf 0 32 24 .oddProbe

def delta9TreeFT25 : CertTree :=
  .leaf 0 32 25 .oddProbe

def delta9TreeFT26 : CertTree :=
  .leaf 0 32 26 .oddProbe

def delta9TreeFT27 : CertTree :=
  .split2 0 32 27 (.leaf 1 64 27 .oddProbe) (.leaf 1 64 59 .oddProbe)

def delta9TreeFT28 : CertTree :=
  .split2 0 32 28 (.leaf 1 64 28 .oddProbe) (.leaf 1 64 60 .oddProbe)

def delta9TreeFT29 : CertTree :=
  .leaf 0 32 29 .oddProbe

def delta9TreeFT30 : CertTree :=
  .leaf 0 32 30 .gmCollision

def delta9TreeFT31 : CertTree :=
  .leaf 0 32 31 .oddProbe

theorem delta9_forestFT_node_count_eq_141 :
    treeNodeCount delta9TreeFT0 +
    treeNodeCount delta9TreeFT1 +
    treeNodeCount delta9TreeFT2 +
    treeNodeCount delta9TreeFT3 +
    treeNodeCount delta9TreeFT4 +
    treeNodeCount delta9TreeFT5 +
    treeNodeCount delta9TreeFT6 +
    treeNodeCount delta9TreeFT7 +
    treeNodeCount delta9TreeFT8 +
    treeNodeCount delta9TreeFT9 +
    treeNodeCount delta9TreeFT10 +
    treeNodeCount delta9TreeFT11 +
    treeNodeCount delta9TreeFT12 +
    treeNodeCount delta9TreeFT13 +
    treeNodeCount delta9TreeFT14 +
    treeNodeCount delta9TreeFT15 +
    treeNodeCount delta9TreeFT16 +
    treeNodeCount delta9TreeFT17 +
    treeNodeCount delta9TreeFT18 +
    treeNodeCount delta9TreeFT19 +
    treeNodeCount delta9TreeFT20 +
    treeNodeCount delta9TreeFT21 +
    treeNodeCount delta9TreeFT22 +
    treeNodeCount delta9TreeFT23 +
    treeNodeCount delta9TreeFT24 +
    treeNodeCount delta9TreeFT25 +
    treeNodeCount delta9TreeFT26 +
    treeNodeCount delta9TreeFT27 +
    treeNodeCount delta9TreeFT28 +
    treeNodeCount delta9TreeFT29 +
    treeNodeCount delta9TreeFT30 +
    treeNodeCount delta9TreeFT31 = 141 := rfl

theorem delta9_forestFT_valid :
    checkMod32Forest delta9LeafOkFT
      delta9TreeFT0 delta9TreeFT1 delta9TreeFT2 delta9TreeFT3
      delta9TreeFT4 delta9TreeFT5 delta9TreeFT6 delta9TreeFT7
      delta9TreeFT8 delta9TreeFT9 delta9TreeFT10 delta9TreeFT11
      delta9TreeFT12 delta9TreeFT13 delta9TreeFT14 delta9TreeFT15
      delta9TreeFT16 delta9TreeFT17 delta9TreeFT18 delta9TreeFT19
      delta9TreeFT20 delta9TreeFT21 delta9TreeFT22 delta9TreeFT23
      delta9TreeFT24 delta9TreeFT25 delta9TreeFT26 delta9TreeFT27
      delta9TreeFT28 delta9TreeFT29 delta9TreeFT30 delta9TreeFT31 = true := by
  decide

theorem delta9_forestFT_sem_valid :
    checkMod32Forest (checkLeafSemD9Lift false true)
      delta9TreeFT0 delta9TreeFT1 delta9TreeFT2 delta9TreeFT3
      delta9TreeFT4 delta9TreeFT5 delta9TreeFT6 delta9TreeFT7
      delta9TreeFT8 delta9TreeFT9 delta9TreeFT10 delta9TreeFT11
      delta9TreeFT12 delta9TreeFT13 delta9TreeFT14 delta9TreeFT15
      delta9TreeFT16 delta9TreeFT17 delta9TreeFT18 delta9TreeFT19
      delta9TreeFT20 delta9TreeFT21 delta9TreeFT22 delta9TreeFT23
      delta9TreeFT24 delta9TreeFT25 delta9TreeFT26 delta9TreeFT27
      delta9TreeFT28 delta9TreeFT29 delta9TreeFT30 delta9TreeFT31 = true := by
  decide

theorem delta9_branch_FT_complete_exclusion :
    ∀ n : Nat, ¬ Delta9SliceSurvivesBranch false true n :=
  reusable_slice_certificate_sound_mod32 (Delta9SliceSurvivesBranch false true) (checkLeafSemD9Lift false true)
      delta9TreeFT0 delta9TreeFT1 delta9TreeFT2 delta9TreeFT3
      delta9TreeFT4 delta9TreeFT5 delta9TreeFT6 delta9TreeFT7
      delta9TreeFT8 delta9TreeFT9 delta9TreeFT10 delta9TreeFT11
      delta9TreeFT12 delta9TreeFT13 delta9TreeFT14 delta9TreeFT15
      delta9TreeFT16 delta9TreeFT17 delta9TreeFT18 delta9TreeFT19
      delta9TreeFT20 delta9TreeFT21 delta9TreeFT22 delta9TreeFT23
      delta9TreeFT24 delta9TreeFT25 delta9TreeFT26 delta9TreeFT27
      delta9TreeFT28 delta9TreeFT29 delta9TreeFT30 delta9TreeFT31
    delta9_forestFT_sem_valid (checkLeafSemD9Lift_sound false true)

def delta9LeafOkTF (stage M r : Nat) (reason : TerminalReason) : Bool := 
  match stage, M, r, reason with
  | 0, 32, 2, .oddProbe => true
  | 0, 32, 3, .oddProbe => true
  | 0, 32, 4, .oddProbe => true
  | 0, 32, 6, .oddProbe => true
  | 0, 32, 7, .oddProbe => true
  | 0, 32, 8, .oddProbe => true
  | 0, 32, 9, .oddProbe => true
  | 0, 32, 10, .oddProbe => true
  | 0, 32, 11, .oddProbe => true
  | 0, 32, 12, .oddProbe => true
  | 0, 32, 13, .oddProbe => true
  | 0, 32, 15, .oddProbe => true
  | 0, 32, 16, .oddProbe => true
  | 0, 32, 17, .oddProbe => true
  | 0, 32, 21, .oddProbe => true
  | 0, 32, 30, .oddProbe => true
  | 1, 64, 18, .oddProbe => true
  | 1, 64, 19, .oddProbe => true
  | 1, 64, 23, .oddProbe => true
  | 1, 64, 24, .oddProbe => true
  | 1, 64, 25, .oddProbe => true
  | 1, 64, 26, .oddProbe => true
  | 1, 64, 27, .oddProbe => true
  | 1, 64, 28, .oddProbe => true
  | 1, 64, 29, .oddProbe => true
  | 1, 64, 31, .oddProbe => true
  | 1, 64, 32, .gmCollision => true
  | 1, 64, 46, .gmCollision => true
  | 1, 64, 50, .oddProbe => true
  | 1, 64, 51, .oddProbe => true
  | 1, 64, 54, .gmCollision => true
  | 1, 64, 55, .oddProbe => true
  | 1, 64, 56, .oddProbe => true
  | 1, 64, 57, .oddProbe => true
  | 1, 64, 58, .oddProbe => true
  | 1, 64, 59, .oddProbe => true
  | 1, 64, 60, .oddProbe => true
  | 1, 64, 61, .oddProbe => true
  | 1, 64, 63, .oddProbe => true
  | 2, 128, 1, .oddProbe => true
  | 2, 128, 14, .oddProbe => true
  | 2, 128, 20, .oddProbe => true
  | 2, 128, 37, .oddProbe => true
  | 2, 128, 52, .oddProbe => true
  | 2, 128, 64, .oddProbe => true
  | 2, 128, 69, .oddProbe => true
  | 2, 128, 86, .oddProbe => true
  | 2, 128, 97, .oddProbe => true
  | 2, 128, 116, .gmCollision => true
  | 3, 256, 5, .oddProbe => true
  | 3, 256, 33, .gmCollision => true
  | 3, 256, 65, .oddProbe => true
  | 3, 256, 84, .oddProbe => true
  | 3, 256, 101, .oddProbe => true
  | 3, 256, 161, .oddProbe => true
  | 4, 256, 0, .oddProbe => true
  | 4, 256, 150, .oddProbe => true
  | 4, 256, 206, .oddProbe => true
  | 4, 512, 193, .gmCollision => true
  | 4, 512, 212, .oddProbe => true
  | 4, 512, 468, .oddProbe => true
  | 5, 1024, 78, .gmCollision => true
  | 5, 1024, 278, .oddProbe => true
  | 5, 1024, 334, .oddProbe => true
  | 5, 1024, 384, .oddProbe => true
  | 5, 1024, 389, .oddProbe => true
  | 5, 1024, 449, .oddProbe => true
  | 5, 1024, 645, .oddProbe => true
  | 5, 1024, 741, .oddProbe => true
  | 5, 1024, 790, .oddProbe => true
  | 5, 1024, 846, .oddProbe => true
  | 5, 1024, 896, .oddProbe => true
  | 5, 1024, 997, .oddProbe => true
  | 6, 1024, 22, .oddProbe => true
  | 6, 1024, 128, .gmCollision => true
  | 6, 1024, 961, .gmCollision => true
  | 6, 2048, 229, .oddProbe => true
  | 6, 2048, 485, .oddProbe => true
  | 6, 2048, 901, .gmCollision => true
  | 6, 2048, 1157, .oddProbe => true
  | 6, 2048, 1253, .gmCollision => true
  | 6, 2048, 1925, .oddProbe => true
  | 7, 2048, 534, .gmCollision => true
  | 7, 4096, 590, .oddProbe => true
  | 7, 4096, 640, .oddProbe => true
  | 7, 4096, 1614, .oddProbe => true
  | 7, 4096, 2638, .oddProbe => true
  | 7, 4096, 2688, .oddProbe => true
  | 7, 4096, 3662, .oddProbe => true
  | 8, 4096, 133, .gmCollision => true
  | 8, 4096, 1509, .oddProbe => true
  | 8, 4096, 1558, .oddProbe => true
  | 8, 4096, 2181, .oddProbe => true
  | 8, 8192, 1664, .oddProbe => true
  | 8, 8192, 3712, .oddProbe => true
  | 8, 8192, 5760, .oddProbe => true
  | 8, 8192, 7808, .oddProbe => true
  | 9, 8192, 3606, .oddProbe => true
  | 9, 8192, 7702, .gmCollision => true
  | 9, 16384, 7653, .oddProbe => true
  | 9, 16384, 15845, .oddProbe => true
  | 10, 32768, 11749, .oddProbe => true
  | 10, 32768, 28133, .oddProbe => true
  | 11, 32768, 3557, .oddProbe => true
  | 11, 32768, 19941, .oddProbe => true
  | _, _, _, _ => false

def delta9TreeTF0 : CertTree :=
  .split2 0 32 0 (.split2 1 64 0 (.step1 2 128 0 (.split2 3 128 0 (.leaf 4 256 0 .oddProbe) (.split4 4 256 128 (.step1 5 1024 128 (.leaf 6 1024 128 .gmCollision)) (.leaf 5 1024 384 .oddProbe) (.step1 5 1024 640 (.split4 6 1024 640 (.leaf 7 4096 640 .oddProbe) (.split2 7 4096 1664 (.leaf 8 8192 1664 .oddProbe) (.leaf 8 8192 5760 .oddProbe)) (.leaf 7 4096 2688 .oddProbe) (.split2 7 4096 3712 (.leaf 8 8192 3712 .oddProbe) (.leaf 8 8192 7808 .oddProbe)))) (.leaf 5 1024 896 .oddProbe)))) (.leaf 2 128 64 .oddProbe)) (.leaf 1 64 32 .gmCollision)

def delta9TreeTF1 : CertTree :=
  .split2 0 32 1 (.split2 1 64 1 (.leaf 2 128 1 .oddProbe) (.split2 2 128 65 (.leaf 3 256 65 .oddProbe) (.split2 3 256 193 (.leaf 4 512 193 .gmCollision) (.split2 4 512 449 (.leaf 5 1024 449 .oddProbe) (.step1 5 1024 961 (.leaf 6 1024 961 .gmCollision)))))) (.split2 1 64 33 (.split2 2 128 33 (.leaf 3 256 33 .gmCollision) (.leaf 3 256 161 .oddProbe)) (.leaf 2 128 97 .oddProbe))

def delta9TreeTF2 : CertTree :=
  .leaf 0 32 2 .oddProbe

def delta9TreeTF3 : CertTree :=
  .leaf 0 32 3 .oddProbe

def delta9TreeTF4 : CertTree :=
  .leaf 0 32 4 .oddProbe

def delta9TreeTF5 : CertTree :=
  .split2 0 32 5 (.split2 1 64 5 (.split2 2 128 5 (.leaf 3 256 5 .oddProbe) (.split2 3 256 133 (.split2 4 512 133 (.split2 5 1024 133 (.step1 6 2048 133 (.split2 7 2048 133 (.leaf 8 4096 133 .gmCollision) (.leaf 8 4096 2181 .oddProbe))) (.leaf 6 2048 1157 .oddProbe)) (.leaf 5 1024 645 .oddProbe)) (.split2 4 512 389 (.leaf 5 1024 389 .oddProbe) (.split2 5 1024 901 (.leaf 6 2048 901 .gmCollision) (.leaf 6 2048 1925 .oddProbe))))) (.leaf 2 128 69 .oddProbe)) (.split2 1 64 37 (.leaf 2 128 37 .oddProbe) (.split2 2 128 101 (.leaf 3 256 101 .oddProbe) (.split2 3 256 229 (.split2 4 512 229 (.split2 5 1024 229 (.leaf 6 2048 229 .oddProbe) (.leaf 6 2048 1253 .gmCollision)) (.leaf 5 1024 741 .oddProbe)) (.split2 4 512 485 (.split2 5 1024 485 (.leaf 6 2048 485 .oddProbe) (.step1 6 2048 1509 (.split2 7 2048 1509 (.leaf 8 4096 1509 .oddProbe) (.split4 8 4096 3557 (.split2 9 16384 3557 (.step1 10 32768 3557 (.leaf 11 32768 3557 .oddProbe)) (.step1 10 32768 19941 (.leaf 11 32768 19941 .oddProbe))) (.leaf 9 16384 7653 .oddProbe) (.split2 9 16384 11749 (.leaf 10 32768 11749 .oddProbe) (.leaf 10 32768 28133 .oddProbe)) (.leaf 9 16384 15845 .oddProbe))))) (.leaf 5 1024 997 .oddProbe)))))

def delta9TreeTF6 : CertTree :=
  .leaf 0 32 6 .oddProbe

def delta9TreeTF7 : CertTree :=
  .leaf 0 32 7 .oddProbe

def delta9TreeTF8 : CertTree :=
  .leaf 0 32 8 .oddProbe

def delta9TreeTF9 : CertTree :=
  .leaf 0 32 9 .oddProbe

def delta9TreeTF10 : CertTree :=
  .leaf 0 32 10 .oddProbe

def delta9TreeTF11 : CertTree :=
  .leaf 0 32 11 .oddProbe

def delta9TreeTF12 : CertTree :=
  .leaf 0 32 12 .oddProbe

def delta9TreeTF13 : CertTree :=
  .leaf 0 32 13 .oddProbe

def delta9TreeTF14 : CertTree :=
  .split2 0 32 14 (.split2 1 64 14 (.leaf 2 128 14 .oddProbe) (.step1 2 128 78 (.split2 3 128 78 (.split4 4 256 78 (.leaf 5 1024 78 .gmCollision) (.leaf 5 1024 334 .oddProbe) (.split2 5 1024 590 (.split2 6 2048 590 (.leaf 7 4096 590 .oddProbe) (.leaf 7 4096 2638 .oddProbe)) (.split2 6 2048 1614 (.leaf 7 4096 1614 .oddProbe) (.leaf 7 4096 3662 .oddProbe))) (.leaf 5 1024 846 .oddProbe)) (.leaf 4 256 206 .oddProbe)))) (.leaf 1 64 46 .gmCollision)

def delta9TreeTF15 : CertTree :=
  .leaf 0 32 15 .oddProbe

def delta9TreeTF16 : CertTree :=
  .leaf 0 32 16 .oddProbe

def delta9TreeTF17 : CertTree :=
  .leaf 0 32 17 .oddProbe

def delta9TreeTF18 : CertTree :=
  .split2 0 32 18 (.leaf 1 64 18 .oddProbe) (.leaf 1 64 50 .oddProbe)

def delta9TreeTF19 : CertTree :=
  .split2 0 32 19 (.leaf 1 64 19 .oddProbe) (.leaf 1 64 51 .oddProbe)

def delta9TreeTF20 : CertTree :=
  .split2 0 32 20 (.split2 1 64 20 (.leaf 2 128 20 .oddProbe) (.split2 2 128 84 (.leaf 3 256 84 .oddProbe) (.split2 3 256 212 (.leaf 4 512 212 .oddProbe) (.leaf 4 512 468 .oddProbe)))) (.split2 1 64 52 (.leaf 2 128 52 .oddProbe) (.leaf 2 128 116 .gmCollision))

def delta9TreeTF21 : CertTree :=
  .leaf 0 32 21 .oddProbe

def delta9TreeTF22 : CertTree :=
  .split2 0 32 22 (.split2 1 64 22 (.step1 2 128 22 (.split2 3 128 22 (.split4 4 256 22 (.step1 5 1024 22 (.leaf 6 1024 22 .oddProbe)) (.leaf 5 1024 278 .oddProbe) (.step1 5 1024 534 (.split2 6 1024 534 (.leaf 7 2048 534 .gmCollision) (.split2 7 2048 1558 (.leaf 8 4096 1558 .oddProbe) (.split2 8 4096 3606 (.leaf 9 8192 3606 .oddProbe) (.leaf 9 8192 7702 .gmCollision))))) (.leaf 5 1024 790 .oddProbe)) (.leaf 4 256 150 .oddProbe))) (.leaf 2 128 86 .oddProbe)) (.leaf 1 64 54 .gmCollision)

def delta9TreeTF23 : CertTree :=
  .split2 0 32 23 (.leaf 1 64 23 .oddProbe) (.leaf 1 64 55 .oddProbe)

def delta9TreeTF24 : CertTree :=
  .split2 0 32 24 (.leaf 1 64 24 .oddProbe) (.leaf 1 64 56 .oddProbe)

def delta9TreeTF25 : CertTree :=
  .split2 0 32 25 (.leaf 1 64 25 .oddProbe) (.leaf 1 64 57 .oddProbe)

def delta9TreeTF26 : CertTree :=
  .split2 0 32 26 (.leaf 1 64 26 .oddProbe) (.leaf 1 64 58 .oddProbe)

def delta9TreeTF27 : CertTree :=
  .split2 0 32 27 (.leaf 1 64 27 .oddProbe) (.leaf 1 64 59 .oddProbe)

def delta9TreeTF28 : CertTree :=
  .split2 0 32 28 (.leaf 1 64 28 .oddProbe) (.leaf 1 64 60 .oddProbe)

def delta9TreeTF29 : CertTree :=
  .split2 0 32 29 (.leaf 1 64 29 .oddProbe) (.leaf 1 64 61 .oddProbe)

def delta9TreeTF30 : CertTree :=
  .leaf 0 32 30 .oddProbe

def delta9TreeTF31 : CertTree :=
  .split2 0 32 31 (.leaf 1 64 31 .oddProbe) (.leaf 1 64 63 .oddProbe)

theorem delta9_forestTF_node_count_eq_180 :
    treeNodeCount delta9TreeTF0 +
    treeNodeCount delta9TreeTF1 +
    treeNodeCount delta9TreeTF2 +
    treeNodeCount delta9TreeTF3 +
    treeNodeCount delta9TreeTF4 +
    treeNodeCount delta9TreeTF5 +
    treeNodeCount delta9TreeTF6 +
    treeNodeCount delta9TreeTF7 +
    treeNodeCount delta9TreeTF8 +
    treeNodeCount delta9TreeTF9 +
    treeNodeCount delta9TreeTF10 +
    treeNodeCount delta9TreeTF11 +
    treeNodeCount delta9TreeTF12 +
    treeNodeCount delta9TreeTF13 +
    treeNodeCount delta9TreeTF14 +
    treeNodeCount delta9TreeTF15 +
    treeNodeCount delta9TreeTF16 +
    treeNodeCount delta9TreeTF17 +
    treeNodeCount delta9TreeTF18 +
    treeNodeCount delta9TreeTF19 +
    treeNodeCount delta9TreeTF20 +
    treeNodeCount delta9TreeTF21 +
    treeNodeCount delta9TreeTF22 +
    treeNodeCount delta9TreeTF23 +
    treeNodeCount delta9TreeTF24 +
    treeNodeCount delta9TreeTF25 +
    treeNodeCount delta9TreeTF26 +
    treeNodeCount delta9TreeTF27 +
    treeNodeCount delta9TreeTF28 +
    treeNodeCount delta9TreeTF29 +
    treeNodeCount delta9TreeTF30 +
    treeNodeCount delta9TreeTF31 = 180 := rfl

theorem delta9_forestTF_valid :
    checkMod32Forest delta9LeafOkTF
      delta9TreeTF0 delta9TreeTF1 delta9TreeTF2 delta9TreeTF3
      delta9TreeTF4 delta9TreeTF5 delta9TreeTF6 delta9TreeTF7
      delta9TreeTF8 delta9TreeTF9 delta9TreeTF10 delta9TreeTF11
      delta9TreeTF12 delta9TreeTF13 delta9TreeTF14 delta9TreeTF15
      delta9TreeTF16 delta9TreeTF17 delta9TreeTF18 delta9TreeTF19
      delta9TreeTF20 delta9TreeTF21 delta9TreeTF22 delta9TreeTF23
      delta9TreeTF24 delta9TreeTF25 delta9TreeTF26 delta9TreeTF27
      delta9TreeTF28 delta9TreeTF29 delta9TreeTF30 delta9TreeTF31 = true := by
  decide

theorem delta9_forestTF_sem_valid :
    checkMod32Forest (checkLeafSemD9Lift true false)
      delta9TreeTF0 delta9TreeTF1 delta9TreeTF2 delta9TreeTF3
      delta9TreeTF4 delta9TreeTF5 delta9TreeTF6 delta9TreeTF7
      delta9TreeTF8 delta9TreeTF9 delta9TreeTF10 delta9TreeTF11
      delta9TreeTF12 delta9TreeTF13 delta9TreeTF14 delta9TreeTF15
      delta9TreeTF16 delta9TreeTF17 delta9TreeTF18 delta9TreeTF19
      delta9TreeTF20 delta9TreeTF21 delta9TreeTF22 delta9TreeTF23
      delta9TreeTF24 delta9TreeTF25 delta9TreeTF26 delta9TreeTF27
      delta9TreeTF28 delta9TreeTF29 delta9TreeTF30 delta9TreeTF31 = true := by
  decide

theorem delta9_branch_TF_complete_exclusion :
    ∀ n : Nat, ¬ Delta9SliceSurvivesBranch true false n :=
  reusable_slice_certificate_sound_mod32 (Delta9SliceSurvivesBranch true false) (checkLeafSemD9Lift true false)
      delta9TreeTF0 delta9TreeTF1 delta9TreeTF2 delta9TreeTF3
      delta9TreeTF4 delta9TreeTF5 delta9TreeTF6 delta9TreeTF7
      delta9TreeTF8 delta9TreeTF9 delta9TreeTF10 delta9TreeTF11
      delta9TreeTF12 delta9TreeTF13 delta9TreeTF14 delta9TreeTF15
      delta9TreeTF16 delta9TreeTF17 delta9TreeTF18 delta9TreeTF19
      delta9TreeTF20 delta9TreeTF21 delta9TreeTF22 delta9TreeTF23
      delta9TreeTF24 delta9TreeTF25 delta9TreeTF26 delta9TreeTF27
      delta9TreeTF28 delta9TreeTF29 delta9TreeTF30 delta9TreeTF31
    delta9_forestTF_sem_valid (checkLeafSemD9Lift_sound true false)


theorem delta9_slice_complete_exclusion :
    ∀ n : Nat, ¬ Delta9SliceSurvives n := by
  intro n ⟨a, hSurv⟩
  cases hb3 : relCarrier a n 3 <;> cases hb4 : relCarrier a n 4
  · exact delta9_branch_FF_complete_exclusion n ⟨a, hSurv, hb3, hb4⟩
  · exact delta9_branch_FT_complete_exclusion n ⟨a, hSurv, hb3, hb4⟩
  · exact delta9_branch_TF_complete_exclusion n ⟨a, hSurv, hb3, hb4⟩
  · have hGM := hSurv.relCarrier_gm34
    rw [hb3, hb4] at hGM
    contradiction

theorem delta9_branch_a_complete_exclusion (a : Nat → Bool) (n : Nat) :
    ¬ Delta9CandidateSurvivesFor a n :=
  fun hSurv => delta9_slice_complete_exclusion n ⟨a, hSurv⟩

#print axioms ValidPeriodicCol.eval_at_progression9
#print axioms reusable_slice_certificate_sound_mod32
#print axioms initD9Full_valid
#print axioms checkLeafSemD9_sound
#print axioms checkLeafSemD9Lift_sound
#print axioms delta9_forestFF_sem_valid
#print axioms delta9_forestFT_sem_valid
#print axioms delta9_forestTF_sem_valid
#print axioms delta9_slice_complete_exclusion
#print axioms delta9_branch_a_complete_exclusion

end WolframRule30CertificateSoundnessD9
