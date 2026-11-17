import UAllGaps35
import RecurrenceTarget

/-!
# Unconditional Hookup Check against `RecurrenceTarget.lean`

Demonstrates directly that `Rule30RecurrenceTarget.recon_4_odd_false_of_gaps`
accepts `Rule30UAllGaps35.u_empty_weak_spacing` with zero remaining gap hypothesis.
-/

namespace Rule30RecurrenceHookup

open Ruliology.CellularAutomata.Rule30PeriodTwoSideways
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30UAllGaps35
open Rule30RecurrenceTarget

/-- Unconditional instantiation of `Rule30RecurrenceTarget.recon_4_odd_false_of_gaps`. -/
theorem recon_4_odd_false_hookup :
    ∀ s : Nat, 146 ≤ s → recon survivorDriver 4 (2 * s + 1) = false :=
  recon_4_odd_false_of_gaps u_empty_weak_spacing

#check @recon_4_odd_false_hookup
#print axioms recon_4_odd_false_hookup

end Rule30RecurrenceHookup
