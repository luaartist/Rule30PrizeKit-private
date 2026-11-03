import ErrorConnector_Section3_GeneralPeriodAndBlockTree

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Rule30GeneralPeriod

/-!
## Slack-horizon probe — new results, not in the audited module

The module proves attrition (`|L_final| = 1`, `D = K - 1`) **under** `hcenter`, routed through
`PeriodicCenterSub25Witness`, which `not_periodicCenterSub25Witness` shows is an *unsatisfiable*
predicate. The theorems below show that the attrition is pure combinatorics: it needs no
periodicity hypothesis at all. They also expose the horizon continuum `U - 25 - k` that the
module only ever evaluates at `k = 0`.
-/

/-- **Slack-horizon pair bound (unconditional).** At horizon `W = U - 25 - k`, any two distinct
    survivors `t < u` of the concrete pool must satisfy `U - k < u`. No periodicity is used:
    everything comes from the unconditional band invariant
    (`refinePoolSteps_global_horizon_gap_descent`) plus the unconditional width law
    `bandAgree_imp_add_twenty_five_lt`. -/
theorem slack_horizon_pair_bound {T P K k t u : Nat}
    (ht : t ∈ refinePoolSteps 0 (((max T 54) + (K - 1) * P) - 25 - k)
            (phaseAlignedPool (max T 54) P K))
    (hu : u ∈ refinePoolSteps 0 (((max T 54) + (K - 1) * P) - 25 - k)
            (phaseAlignedPool (max T 54) P K))
    (htu : t < u) :
    ((max T 54) + (K - 1) * P) - k < u := by
  have hinv := refinePoolSteps_global_horizon_gap_descent
    (((max T 54) + (K - 1) * P) - 25 - k) 0 (phaseAlignedPool (max T 54) P K)
  have hband : BandAgree (((max T 54) + (K - 1) * P) - 25 - k) t u := by
    have h := hinv.2.2.1 (fun a b _ _ => bandAgree_zero a b) t u ht hu
    simpa using h
  have hu_L0 : u ∈ phaseAlignedPool (max T 54) P K := hinv.2.1 u hu
  have hu_b := phaseAlignedPool_mem_bounds_and_mod K (max T 54) P u hu_L0
  have hu54 : 54 ≤ u := by have h := hu_b.1; omega
  have hlt := bandAgree_imp_add_twenty_five_lt htu hu54 hband
  omega

/-- **Unconditional singleton squeeze.** At the module's own horizon `U - 25` (`k = 0`), no two
    distinct pool elements can survive. Consequently `|refinePoolSteps 0 (U - 25) L0| <= 1` and,
    together with `nonempty_pool_retains_at_least_one`, `D = K - 1` — **with no `hcenter`
    hypothesis**. This is the direct route to the module's `35cc` conclusion, bypassing the
    unsatisfiable `PeriodicCenterSub25Witness` detour entirely. -/
theorem pool_survivor_unique_at_squeeze {T P K t u : Nat}
    (ht : t ∈ refinePoolSteps 0 (((max T 54) + (K - 1) * P) - 25)
            (phaseAlignedPool (max T 54) P K))
    (hu : u ∈ refinePoolSteps 0 (((max T 54) + (K - 1) * P) - 25)
            (phaseAlignedPool (max T 54) P K)) :
    t = u := by
  have hmem : ∀ s : Nat, s ∈ refinePoolSteps 0 (((max T 54) + (K - 1) * P) - 25)
      (phaseAlignedPool (max T 54) P K) → s ≤ ((max T 54) + (K - 1) * P) := by
    intro s hs
    exact (phaseAlignedPool_mem_bounds_and_mod K (max T 54) P s
      ((refinePoolSteps_global_horizon_gap_descent (((max T 54) + (K - 1) * P) - 25) 0
        (phaseAlignedPool (max T 54) P K)).2.1 s hs)).2.1
  rcases Nat.lt_trichotomy t u with hlt | heq | hgt
  · have hb := slack_horizon_pair_bound (k := 0) ht hu hlt
    have hle := hmem u hu
    omega
  · exact heq
  · have hb := slack_horizon_pair_bound (k := 0) hu ht hgt
    have hle := hmem t ht
    omega

#print axioms slack_horizon_pair_bound
#print axioms pool_survivor_unique_at_squeeze

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
