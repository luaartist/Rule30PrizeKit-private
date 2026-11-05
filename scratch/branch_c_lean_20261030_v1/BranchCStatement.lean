/-!
# Branch C statement + finite witnesses (SCRATCH, not promoted, not a proof of Branch C)

Source of the Branch C shape: `Rule30BitCollapseTransfer.lean`, theorem
`addendum002_normalized_continuation_and_tail_free_even_M_k0_localization` (Part 2, Branch C):
normalized carrier `b`, `b 0 = false`, `b 1 = true`, `b 2 = false`, `b 3 = true`, and a separator
`k` with `4 ≤ k < M / 2`, `b k = false`, `b (k+1) = false`.
The Lean file only states the *shape*; the alternating prefix up to the FIRST separator k0 is
taken from the file's own use `a i = xor (a 0) (i % 2 = 1)` (see MSG-061 3.1).  Review needed.

`reconLeft` below is copied verbatim from `Rule30DeltaSliceCertificateChecker.lean`.
`BranchCSurvives` is OUR predicate, mirroring `scratch/survivor_search_20261029_v1/branchc.py`.

Nothing here is the official `Problem1`; the bridge R30-BR-140 stays open.
-/

namespace BranchCScratch

def recoverLeftBit (p q r : Bool) : Bool :=
  xor p (q || r)

def reconLeft (a : Nat → Bool) : Nat → Nat → Bool
  | 0, r => decide (r % 2 = 0)
  | 1, r => if r % 2 = 0 then true else !(a (r / 2))
  | d + 2, r =>
      recoverLeftBit
        (reconLeft a (d + 1) (r + 1))
        (reconLeft a (d + 1) r)
        (reconLeft a d r)

/-- Golden-Mean: no two adjacent ones. -/
def GoldenMean (a : Nat → Bool) : Prop := ∀ i, (a i && a (i + 1)) = false

/-- Branch C candidate: alternating `0101..` prefix up to an even first separator `k0 ≥ 4`
    (`a k0 = a (k0+1) = false`), localized `k0 < M/2`, Golden-Mean tail, and survival of
    every stage `s` (both boundary probes). -/
def BranchCSurvives (a : Nat → Bool) (M k0 : Nat) : Prop :=
  4 ≤ k0 ∧ k0 % 2 = 0 ∧ 2 * k0 < M ∧
  (∀ i, i < k0 → a i = decide (i % 2 = 1)) ∧
  a k0 = false ∧ a (k0 + 1) = false ∧
  GoldenMean a ∧
  ∀ s : Nat, reconLeft a (M + s) s = true ∧ reconLeft a (M + s) (s + 1) = true

/-- The OPEN statement (R30-BR-130 shape).  Stated as a `Prop` definition, NOT asserted. -/
def BranchCExclusionStatement : Prop :=
  ∀ (a : Nat → Bool) (M k0 : Nat), ¬ BranchCSurvives a M k0

/-- Finite-stage survival (stages 0 .. S-1). -/
def SurvivesUpTo (a : Nat → Bool) (M S : Nat) : Prop :=
  ∀ s, s < S → reconLeft a (M + s) s = true ∧ reconLeft a (M + s) (s + 1) = true

-- ---------------------------------------------------------------- witnesses (from SAT, branchc.py)
def bitsOf (l : List Bool) : Nat → Bool := fun i => l.getD i false

/-- M=19, k0=4: carrier 0101000100100100010000 -/
def w19 : Nat → Bool := bitsOf
  [false,true,false,true,false,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,false,false]

/-- stage-wise evaluation: stages 0..8 hold, stage 9 fails, for this carrier. -/
theorem w19_stages_0_to_8_hold :
    (List.range 9).all (fun s => reconLeft w19 (19 + s) s && reconLeft w19 (19 + s) (s + 1)) = true := by
  decide

theorem w19_stage9_fails :
    (reconLeft w19 28 9 && reconLeft w19 28 10) = false := by
  decide

end BranchCScratch

#print axioms BranchCScratch.w19_stages_0_to_8_hold
#print axioms BranchCScratch.w19_stage9_fails
