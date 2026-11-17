import Ruliology.CellularAutomata.Rule30Prize
import Rule30SurvivorCampaign.UTrapForbiddenWords
import Rule30SurvivorCampaign.Sink1570RenormBridge
import Rule30SurvivorCampaign.SidewaysIslands
import Rule30SurvivorCampaign.SoficTransfer
import Rule30SurvivorCampaign.Avoid010Obstruction

/-!
# Unified Rule 30 Survivor Campaign Package (`Rule30SurvivorCampaign`)

Aggregates and exposes kernel-replayed headline theorems across all merged workflows
on `seam-exploration` + `main` (`Rule30UTrapForbiddenWords`, `Sink1570RenormBridge`,
`Rule30SidewaysIslands`, `SoficTransfer`, `MutagenPyramidRecon`) alongside the official
`Ruliology.CellularAutomata.Rule30Prize` definitions.
-/

namespace Rule30SurvivorCampaign

open Ruliology.CellularAutomata

theorem u_empty_no_33 (s : Nat) (hs : 155 ≤ s)
    (h0 : Rule30PeriodTwoSideways.u Rule30PeriodTwoSideways.empty s = true)
    (h3 : Rule30PeriodTwoSideways.u Rule30PeriodTwoSideways.empty (s + 3) = true) :
    Rule30PeriodTwoSideways.u Rule30PeriodTwoSideways.empty (s + 6) = false :=
  Rule30UTrapForbiddenWords.u_empty_no_33 s hs h0 h3

theorem u_empty_no_3553 (s : Nat) (hs : 155 ≤ s)
    (h0 : Rule30PeriodTwoSideways.u Rule30PeriodTwoSideways.empty s = true)
    (h3 : Rule30PeriodTwoSideways.u Rule30PeriodTwoSideways.empty (s + 3) = true)
    (h8 : Rule30PeriodTwoSideways.u Rule30PeriodTwoSideways.empty (s + 8) = true)
    (h13 : Rule30PeriodTwoSideways.u Rule30PeriodTwoSideways.empty (s + 13) = true) :
    Rule30PeriodTwoSideways.u Rule30PeriodTwoSideways.empty (s + 16) = false :=
  Rule30UTrapForbiddenWords.u_empty_no_3553 s hs h0 h3 h8 h13

theorem gate31_excluded_from_u_empty :
    ∀ T : Nat, ∃ s : Nat, T ≤ s ∧
      Rule30PeriodTwoSideways.u Rule30PeriodTwoSideways.empty s ≠ Rule30UTrapForbiddenWords.gate31 s :=
  Rule30UTrapForbiddenWords.gate31_excluded_from_u_empty

theorem CQ01Empty_of_unboundedRow1Black_sinkGate
    (h : Sink1570RenormBridge.UnboundedRow1Black
      (Sink1570RenormBridge.boundary Sink1570RenormBridge.sinkGate)) :
    Rule30PeriodTwoSideways.CQ01Empty :=
  Sink1570RenormBridge.CQ01Empty_of_unboundedRow1Black_sinkGate h

theorem CQ01Empty_of_unboundedRow1Black_transform_sinkGate
    (h : Sink1570RenormBridge.UnboundedRow1Black
      (Sink1570RenormBridge.boundary (Sink1570RenormBridge.transform Sink1570RenormBridge.sinkGate))) :
    Rule30PeriodTwoSideways.CQ01Empty :=
  Sink1570RenormBridge.CQ01Empty_of_unboundedRow1Black_transform_sinkGate h

theorem w4_exact_universal (u0 u1 : Bool) (h11 : (u0 && u1) = false) :
    Rule30SidewaysIslands.sidewaysStep u0 (!u0) (!u1) = u1 ∧
    Rule30SidewaysIslands.sidewaysStep u0 (!u1) (!u1) = false :=
  Rule30SidewaysIslands.w4_exact_universal u0 u1 h11

theorem f1000_all_shifts_avoid_010_from_9 (n K : Nat) (hK : 9 ≤ K) :
    SoficTransfer.is010
      (Rule30ZeroBoundary.zrow (Rule30ZeroBoundary.Theta (fun s => SoficTransfer.f1000 (s + n))) 1 (K + 1))
      (Rule30ZeroBoundary.zrow (Rule30ZeroBoundary.Theta (fun s => SoficTransfer.f1000 (s + n))) 1 (K + 2))
      (Rule30ZeroBoundary.zrow (Rule30ZeroBoundary.Theta (fun s => SoficTransfer.f1000 (s + n))) 1 (K + 3)) = false :=
  SoficTransfer.f1000_all_shifts_avoid_010_from_9 n K hK

theorem theta_shifts_collapse_Z_odd (f : Nat → Bool) (K : Nat) (hK : 1 ≤ K)
    (hshifts : ∀ n k, n ≤ 28 → K + 2 * n ≤ k → k ≤ K + 120 - 2 * n →
      SoficTransfer.is010
        (Rule30ZeroBoundary.zrow (Rule30ZeroBoundary.Theta (fun s => f (s + n))) 1 (k + 1))
        (Rule30ZeroBoundary.zrow (Rule30ZeroBoundary.Theta (fun s => f (s + n))) 1 (k + 2))
        (Rule30ZeroBoundary.zrow (Rule30ZeroBoundary.Theta (fun s => f (s + n))) 1 (k + 3)) = false) :
    SoficTransfer.zodd13MaskFromCycles.testBit (SoficTransfer.encMSB (Rule30ZeroBoundary.Theta f) (K + 56) 13) = true :=
  SoficTransfer.theta_shifts_collapse_Z_odd f K hK hshifts

theorem cq01Empty_of_frontierBreak (hbreak : MutagenPyramidRecon.SurvivorFrontierBreakHypothesis) :
    Rule30PeriodTwoSideways.CQ01Empty :=
  MutagenPyramidRecon.cq01Empty_of_frontierBreak hbreak

end Rule30SurvivorCampaign
