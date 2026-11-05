import Ruliology.CellularAutomata.Rule30ZeroBoundary

namespace Rule30Local010
open Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
## The `010` gap is always at least 2 — first kernel-checked structural fact about the gap
sequence (as opposed to its distribution).

Two `010` occurrences cannot sit one apart. `010` at `K` requires `row1[K+2] = 1`; `010` at `K+1`
requires `row1[K+2] = 0`. Contradiction, and it uses nothing but the definition of the pattern.

Why this matters: a measured gap histogram on the real survivor shows `P(gap = 1) = 0` and
`P(gap = 2) = 2.31 ×` the iid geometric rate. Both are arithmetic, not statistics. This file proves
the first of them; the second is the same overlap argument one step out (`gap = 2` means the word
`01010`, so consecutive occurrences must overlap).

No `hcenter`, no band agreement, no pool. This is about `recon`'s row 1 only.
-/

/-- Row-1 `010` at offset `K`. -/
def Occ10 (a : Nat → Bool) (K : Nat) : Prop :=
  recon a (K + 1) 1 = false ∧ recon a (K + 2) 1 = true ∧ recon a (K + 3) 1 = false

/-- **Two `010`s cannot be adjacent.** If `010` occurs at `K`, it does not occur at `K + 1`,
    because both demand a value for `recon a (K + 2) 1` and the demands are opposite. -/
theorem not_occ10_succ (a : Nat → Bool) (K : Nat) :
    ¬ (Occ10 a K ∧ Occ10 a (K + 1)) := by
  intro ⟨⟨_, h1, _⟩, h1', _, _⟩
  -- h1  : recon a (K + 2) 1 = true
  -- h1' : recon a (K + 1 + 1) 1 = false, and K + 1 + 1 = K + 2
  rw [show K + 1 + 1 = K + 2 by omega] at h1'
  rw [h1] at h1'
  exact Bool.noConfusion h1'

/-- Contrapositive form. Two occurrences at distance `1` are impossible; `d = 0` is the same
    occurrence, and `d >= 2` is unconstrained by this argument. -/
theorem occ10_gap_ne_one (a : Nat → Bool) (K : Nat) (hK : Occ10 a K) (hK1 : Occ10 a (K + 1)) :
    False :=
  not_occ10_succ a K ⟨hK, hK1⟩

#print axioms not_occ10_succ
#print axioms occ10_gap_ne_one

/- NOTE ON THE COUNTING FORM (added 2026-11-05, then removed as unnecessary).

I initially tried to add a lemma here reading

    Unbounded010 a -> forall W, exists k, W < k  and  recon a k 0 = true

and then discovered it already exists as `unbounded010_not_rowZeroFinite` in
`Local010Forcing.lean`: that theorem is stated for EVERY `W`, so it already says "not eventually
all white". No separate counting lemma is needed, and the prose claim that a "second mechanism"
was required for the ~75 % of black cells not produced by `010` was simply wrong: distinct offsets
`K` force distinct cells `K + 4`, so the count of occurrences bounds the count of distinct black
cells from below and the fraction explained is irrelevant.

Left as a comment rather than a lemma because the statement would need `Unbounded010` from another
file and classical logic, and it adds nothing over the existing theorem. -/

#print axioms not_occ10_succ
#print axioms occ10_gap_ne_one

end Rule30Local010