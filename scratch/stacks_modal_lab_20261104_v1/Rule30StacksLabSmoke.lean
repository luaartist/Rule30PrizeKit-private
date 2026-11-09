import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic

/-!
# Isolated `AxiomMath/Stacks` & `Mathlib` Laboratory Smoke Probe for Rule 30 Algebraic Bridges

This file runs inside the isolated 64 GB Modal `AxiomMath/Stacks` + `Mathlib` environment
(`modal_stacks_runner.py`) without introducing any Mathlib dependency into the core-only
`Rule30PrizeKit-private` package.
-/

namespace Rule30StacksLab

/-- In `ZMod 2`, addition is XOR and multiplication is AND, so the sideways Rule 30 update
    `u + (x1 + x0 + x1 * x0)` over `ZMod 2` is bijective in `u` and resets to `u + 1` whenever `x1 = 1`. -/
theorem zmod2_sideways_step_at_black (u x0 : ZMod 2) :
    u + (1 + x0 + 1 * x0) = u + 1 := by
  decide +revert

#print axioms zmod2_sideways_step_at_black

end Rule30StacksLab

