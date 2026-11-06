/-
# Touching the CQ line for real

Imports the actual module rather than reconstructing it, and prints the statements so you can see
exactly what is being attempted.
-/
import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways
open Rule30Jen

#check @CQ01Empty
#check @CQ01Empty_iff
#check @CQ01Empty_of_CQ01
#check @CQ01_iff_Psi
#check @not_finSupp_Psi_of_eventuallyPeriodic
#check @not_finSupp_Psi_of_R2
#check @u
#check @Psi
#check @Meets
#check @R2
#check @u_R2
#check @Rule30ZeroBoundary.free_not_eventuallyPeriodic

-- the pieces the statements refer to
#check @empty
#check @Rule30ZeroBoundary.FinSupp
#check @Rule30ZeroBoundary.InX
#check @Rule30ZeroBoundary.zrow
#check @FinConfig
#check @Rule30PeriodTwoCoupled.CQ01
#check @Rule30PeriodTwo.Q01
#check @Psi_inX
#check @Psi_free
#check @Psi_col
#check @Rule30PeriodTwoCoupled.altCol

