import Rule30GeneralPeriodBridge
import Rule30PredictiveWindow
import Rule30FiniteBand
import Ruliology.CellularAutomata.Rule30PeriodTwo

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

/-- Canonical Rule 30 local update function `p ⊕ (q ∨ r)` matching `Rule30Jen.rule`. -/
def r30 (p q r : Bool) : Bool :=
  xor p (q || r)

theorem r30_eq_rule (p q r : Bool) : r30 p q r = rule p q r := rfl

def recoverLeftBit (q r next_q : Bool) : Bool :=
  xor next_q (q || r)

def reconLeft (a : Nat → Bool) : Nat → Nat → Bool
  | 0, r => decide (r % 2 = 0)
  | d + 1, r =>
      let q := reconLeft a d r
      let next_q := reconLeft a d (r + 1)
      let right :=
        match d with
        | 0 => if r % 2 = 0 then false else a (r / 2)
        | d' + 1 => reconLeft a d' r
      recoverLeftBit q right next_q

/-- Proved Light-Cone Locality for `reconLeft`:
    Reconstructing column `-d` at row `r` only reads carrier indices `i` with `2 * i + 2 ≤ d + r`. -/
theorem reconLeft_cone_locality (a b : Nat → Bool) :
    ∀ (d r : Nat),
      (∀ i : Nat, 2 * i + 2 ≤ d + r → a i = b i) →
      reconLeft a d r = reconLeft b d r
  | 0, _r, _hEq => rfl
  | 1, r, hEq => by
      dsimp [reconLeft]
      by_cases hEven : r % 2 = 0
      · simp [hEven]
      · simp [hEven]
        have hBound : 2 * (r / 2) + 2 ≤ 1 + r := by omega
        rw [hEq (r / 2) hBound]
  | d + 2, r, hEq => by
      dsimp [reconLeft]
      have ih1 := reconLeft_cone_locality a b (d + 1) r (fun i hi => hEq i (by omega))
      have ih2 := reconLeft_cone_locality a b (d + 1) (r + 1) (fun i hi => hEq i (by omega))
      have ih3 := reconLeft_cone_locality a b d r (fun i hi => hEq i (by omega))
      rw [ih1, ih2, ih3]

def subDiag (a : Nat → Bool) (M j s : Nat) : Bool :=
  reconLeft a (M + s) (s + j)

theorem subDiag_cone_locality (a b : Nat → Bool) (M j s : Nat)
    (hEq : ∀ i : Nat, 2 * i + 2 ≤ M + 2 * s + j → a i = b i) :
    subDiag a M j s = subDiag b M j s := by
  unfold subDiag
  exact reconLeft_cone_locality a b (M + s) (s + j) (fun i hi => hEq i (by omega))

def zeroPrefixCarrier (_i : Nat) : Bool := false

def zeroConeValue (d r : Nat) : Bool :=
  reconLeft zeroPrefixCarrier d r

theorem reconLeft_succ_succ (a : Nat → Bool) (d r : Nat) :
    reconLeft a (d + 2) r =
      recoverLeftBit (reconLeft a (d + 1) r) (reconLeft a d r) (reconLeft a (d + 1) (r + 1)) := rfl

theorem zeroCone_one (r : Nat) :
    reconLeft zeroPrefixCarrier 1 r = true := by
  dsimp [reconLeft, recoverLeftBit, zeroPrefixCarrier]
  by_cases h : r % 2 = 0
  · have h1 : (r + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h0 : r % 2 = 1 := by omega
    have h1 : (r + 1) % 2 = 0 := by omega
    simp [h0, h1]

theorem zeroCone_two (r : Nat) :
    reconLeft zeroPrefixCarrier 2 r = false := by
  dsimp [reconLeft, recoverLeftBit, zeroPrefixCarrier]
  by_cases h : r % 2 = 0
  · have h1 : (r + 1) % 2 = 1 := by omega
    have h2 : (r + 2) % 2 = 0 := by omega
    simp [h, h1, h2]
  · have h0 : r % 2 = 1 := by omega
    have h1 : (r + 1) % 2 = 0 := by omega
    have h2 : (r + 2) % 2 = 1 := by omega
    simp [h0, h1, h2]

theorem zeroCone_step (d : Nat)
    (hPrev0 : ∀ r : Nat, reconLeft zeroPrefixCarrier d r = false)
    (hPrev1 : ∀ r : Nat, reconLeft zeroPrefixCarrier (d + 1) r = true) :
    (∀ r : Nat, reconLeft zeroPrefixCarrier (d + 2) r = false) ∧
    (∀ r : Nat, reconLeft zeroPrefixCarrier (d + 3) r = true) := by
  have h2 : ∀ r : Nat, reconLeft zeroPrefixCarrier (d + 2) r = false := by
    intro r
    rw [reconLeft_succ_succ]
    dsimp [recoverLeftBit]
    rw [hPrev1 r, hPrev0 r, hPrev1 (r + 1)]
    rfl
  have h3 : ∀ r : Nat, reconLeft zeroPrefixCarrier (d + 3) r = true := by
    intro r
    have hD3 : d + 3 = (d + 1) + 2 := by omega
    rw [hD3, reconLeft_succ_succ]
    dsimp [recoverLeftBit]
    rw [h2 r, hPrev1 r, h2 (r + 1)]
    rfl
  exact ⟨h2, h3⟩

theorem zeroCone_three (r : Nat) :
    reconLeft zeroPrefixCarrier 3 r = true := by
  have h3 : 3 = 1 + 2 := rfl
  rw [h3, reconLeft_succ_succ]
  dsimp [recoverLeftBit]
  rw [zeroCone_two r, zeroCone_one r, zeroCone_two (r + 1)]
  rfl

theorem zeroCone_parity (k : Nat) :
    (∀ r : Nat, reconLeft zeroPrefixCarrier (2 * k + 2) r = false) ∧
    (∀ r : Nat, reconLeft zeroPrefixCarrier (2 * k + 3) r = true) := by
  induction k with
  | zero =>
      have h2 : 2 * 0 + 2 = 2 := by omega
      have h3 : 2 * 0 + 3 = 3 := by omega
      rw [h2, h3]
      exact ⟨zeroCone_two, zeroCone_three⟩
  | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hEq2 : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
      have hEq3 : 2 * (k + 1) + 3 = (2 * k + 2) + 3 := by omega
      have hStep := zeroCone_step (2 * k + 2) ih0 ih1
      rw [hEq2, hEq3]
      exact hStep

theorem zeroCone_closed_form (d r : Nat) (hd : 1 ≤ d) :
    reconLeft zeroPrefixCarrier d r = decide (d % 2 = 1) := by
  by_cases hEven : d % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, d = 2 * k := Nat.dvd_of_mod_eq_zero hEven
    have hkPos : 1 ≤ k := by omega
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hdEq : d = 2 * k' + 2 := by omega
    rw [hdEq, (zeroCone_parity k').1 r]
    have hMod : (2 * k' + 2) % 2 = 0 := by omega
    simp [hMod]
  · have hOdd : d % 2 = 1 := by omega
    by_cases h1 : d = 1
    · subst h1
      rw [zeroCone_one r]
      rfl
    · have hGe3 : 3 ≤ d := by omega
      obtain ⟨k, hk⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hdEq : d = 2 * k' + 3 := by omega
      rw [hdEq, (zeroCone_parity k').2 r]
      have hMod : (2 * k' + 3) % 2 = 1 := by omega
      simp [hMod]

def zeroFirst (k : Nat) (a : Nat → Bool) (i : Nat) : Bool :=
  if i < k then false else a i

def GoldenMean (a : Nat → Bool) : Prop :=
  ∀ i : Nat, (a i && a (i + 1)) = false

def SubDiagSurvives (a : Nat → Bool) (M : Nat) : Prop :=
  ∀ s : Nat, subDiag a M 0 s = true ∧ subDiag a M 1 s = true

def BranchACandidateSurvives (b : Nat → Bool) (n Delta : Nat) : Prop :=
  2 ≤ n ∧
  (∀ i : Nat, i < n → b i = false) ∧
  b n = true ∧
  b (n + 1) = false ∧
  GoldenMean b ∧
  SubDiagSurvives b (2 * n + Delta)

def BranchBCandidateSurvives (b : Nat → Bool) (M : Nat) : Prop :=
  8 ≤ M ∧
  b 0 = false ∧
  b 1 = true ∧
  b 2 = false ∧
  b 3 = false ∧
  GoldenMean b ∧
  SubDiagSurvives b M

def BranchCSurvives (b : Nat → Bool) (M k0 : Nat) : Prop :=
  4 ≤ k0 ∧
  k0 % 2 = 0 ∧
  2 * k0 < M ∧
  (∀ i : Nat, i < k0 → b i = decide (i % 2 = 1)) ∧
  b k0 = false ∧
  b (k0 + 1) = false ∧
  b (k0 + 2) = true ∧
  GoldenMean b ∧
  SubDiagSurvives b M

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
