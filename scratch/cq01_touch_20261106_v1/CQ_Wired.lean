/-
# What happens when you touch the CQ line: the parts that connect

Each theorem here is checked against the real `Rule30PeriodTwoSideways`. Nothing is reconstructed.
-/
import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways
open Rule30Jen

/-- **D1, wired.** Supplying the periodicity premise closes `CQ01Empty` outright. This is the whole
content of the support door: one hypothesis, one line. -/
theorem cq01Empty_of_periodic_u (h : EventuallyPeriodic (u empty)) : CQ01Empty :=
  not_finSupp_Psi_of_eventuallyPeriodic empty h

/-- **The R2 door, with `R = ∅`.** `CQ01Empty` also follows from the right half two steps later. -/
theorem cq01Empty_of_R2empty (h : ¬ Rule30ZeroBoundary.FinSupp (Psi (R2 empty))) : CQ01Empty :=
  not_finSupp_Psi_of_R2 empty h

/-- And that right half is the word `11` at positions 1 and 2, white after. The docstring's
"which the white right half becomes two steps later", computed. -/
theorem R2_empty_word :
    R2 empty 1 = true ∧ R2 empty 2 = true ∧ R2 empty 3 = false := by decide

/-- **The dichotomy, proved.** A finitely supported `Psi empty` *refutes* periodicity of `u empty`.
Together with `cq01Empty_of_periodic_u` this says the two are mutually exclusive: `CQ01Empty` and
`FinSupp (Psi empty)` cannot both hold, so proving periodicity wins and proving finite support loses.
The point of writing it out: D1 is not independent content, it is the contrapositive of
`Rule30ZeroBoundary.free_not_eventuallyPeriodic` mediated by `Psi_free`. -/
theorem not_periodic_of_finsupp (hfin : Rule30ZeroBoundary.FinSupp (Psi empty)) :
    ¬ EventuallyPeriodic (u empty) := by
  intro hper
  have hz : ∀ s, Rule30ZeroBoundary.zrow (Psi empty) (2 * s + 1) 1 = !u empty s := by
    intro s; rw [Psi_free]; rfl
  have hper' : EventuallyPeriodic
      (fun s => Rule30ZeroBoundary.zrow (Psi empty) (2 * s + 1) 1) := by
    obtain ⟨T, P, hP, hstep⟩ := hper
    refine ⟨T, P, hP, fun t ht => ?_⟩
    show Rule30ZeroBoundary.zrow (Psi empty) (2 * (t + P) + 1) 1
        = Rule30ZeroBoundary.zrow (Psi empty) (2 * t + 1) 1
    rw [hz (t + P), hz t, hstep t ht]
  exact Rule30ZeroBoundary.free_not_eventuallyPeriodic hfin (Psi_inX empty) hper'

/-- Consequently the two branches of the dichotomy cannot both be open: -/
theorem not_both (hper : EventuallyPeriodic (u empty)) :
    ¬ Rule30ZeroBoundary.FinSupp (Psi empty) :=
  not_finSupp_Psi_of_eventuallyPeriodic empty hper
