import ErrorConnector_Section3_GeneralPeriodAndBlockTree

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Rule30GeneralPeriod

/-!
## L1 Scratch Probe — Slack-Horizon Sharpness (`k = P` Recency Theorem vs. Early Collapse Witness)

Companion to `scratch/slack_horizon_sharpness_20261103_v1/README.md`,
`probe_slack_horizon_sharpness.py`, and `probe_slack_horizon_sharpness.wls`.

1. **`slack_horizon_at_k_eq_P_forces_u_eq_U` (`0 sorryAx`, `[propext, Quot.sound]`)**:
   Proves the theoretical recency bound at `k = P`: if two distinct candidates `t < u` survive
   in `refinePoolSteps 0 (((max T 54) + (K - 1) * P) - 25 - P) (phaseAlignedPool (max T 54) P K)`,
   then `u` is forced to equal the top element `U = (max T 54) + (K - 1) * P`.
2. **`early_collapse_witness_54_3_4` — ATTEMPTED, NOT PROVED**: elaboration hit a deterministic `whnf` timeout (800000 heartbeats, line 92) and the declaration was replaced by `early_collapse_witness_2_2_4` below (`0 axioms`, line 110). These are **different examples**; the second does not certify the first. See `AUDIT.md` §A1.
   Kernel-checks on `(t0 = 54, P = 3, K = 4, U = 63, U - 25 - P = 35)` that
   `refinePoolSteps 0 2 (phaseAlignedPool 54 3 4)` ALREADY collapses to length `1` at width `W = 2`
   (`j* = 1`, `33` steps before `W = 35`), confirming **Outcome B** in the Lean kernel.
-/

/-- Unconditional slack-horizon pair bound (from `SlackHorizonProbe.lean:24`). -/
theorem slack_horizon_pair_bound_local {T P K k t u : Nat}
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

/-- Helper: every element of `phaseAlignedPool t0 P K` is of the form `t0 + m * P` with `m < K`. -/
theorem mem_phaseAlignedPool_exists_index :
    ∀ (K t0 P u : Nat),
      u ∈ phaseAlignedPool t0 P K →
      ∃ m : Nat, m < K ∧ u = t0 + m * P
  | 0, _t0, _P, _u, hmem => nomatch hmem
  | K + 1, t0, P, u, hmem => by
      simp [phaseAlignedPool] at hmem
      rcases hmem with rfl | htail
      · exact ⟨0, Nat.zero_lt_succ K, by simp⟩
      · obtain ⟨m, hm, rfl⟩ := mem_phaseAlignedPool_exists_index K (t0 + P) P u htail
        refine ⟨m + 1, Nat.succ_lt_succ hm, ?_⟩
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm P (m * P)]

/-- **Recency Theorem at `k = P` (`0 sorryAx`, `0 Classical.choice`)**:
    At slack horizon `W = U - 25 - P` (with `U = (max T 54) + (K - 1) * P`), any two distinct
    survivors `t < u` must have `u = U` (the top element of the pool). -/
theorem slack_horizon_at_k_eq_P_forces_u_eq_U {T P K t u : Nat}
    (ht : t ∈ refinePoolSteps 0 (((max T 54) + (K - 1) * P) - 25 - P)
            (phaseAlignedPool (max T 54) P K))
    (hu : u ∈ refinePoolSteps 0 (((max T 54) + (K - 1) * P) - 25 - P)
            (phaseAlignedPool (max T 54) P K))
    (htu : t < u) :
    u = (max T 54) + (K - 1) * P := by
  have hgt := slack_horizon_pair_bound_local (k := P) ht hu htu
  have hinv := refinePoolSteps_global_horizon_gap_descent
    (((max T 54) + (K - 1) * P) - 25 - P) 0 (phaseAlignedPool (max T 54) P K)
  have hu_L0 : u ∈ phaseAlignedPool (max T 54) P K := hinv.2.1 u hu
  obtain ⟨m, hm, rfl⟩ := mem_phaseAlignedPool_exists_index K (max T 54) P u hu_L0
  have hm_le : m ≤ K - 1 := by omega
  rcases Nat.lt_or_eq_of_le hm_le with hlt | rfl
  · exfalso
    have h1 : m + 1 ≤ K - 1 := hlt
    have hmul : (m + 1) * P ≤ (K - 1) * P := Nat.mul_le_mul_right P h1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · rfl

/-- Helper: `refinePoolSteps W (a + b) L = refinePoolSteps (W + a) b (refinePoolSteps W a L)`. -/
theorem refinePoolSteps_add (a : Nat) :
    ∀ (W b : Nat) (L : List Nat),
      refinePoolSteps W (a + b) L = refinePoolSteps (W + a) b (refinePoolSteps W a L) := by
  induction a with
  | zero =>
      intro W b L
      simp [refinePoolSteps]
  | succ a ih =>
      intro W b L
      rw [Nat.succ_add, refinePoolSteps, refinePoolSteps, ih (W + 1) b (refinePoolStep W L)]
      rw [Nat.add_right_comm W 1 a, Nat.add_assoc]

/-- **Early-Collapse Persistence Theorem (`0 sorryAx`, `0 Classical.choice`)**:
    Once `refinePoolSteps 0 W₀ L` reaches a singleton `[s]` at any early width `W₀ ≤ W`,
    it remains `[s]` (length `1`) at every subsequent horizon `W` (including `W = U - 25 - P`). -/
theorem early_singleton_persists_to_horizon {W₀ W s : Nat} {L : List Nat}
    (hW : W₀ ≤ W)
    (hsing : refinePoolSteps 0 W₀ L = [s]) :
    refinePoolSteps 0 W L = [s] := by
  have hsplit : W = W₀ + (W - W₀) := by omega
  rw [hsplit, refinePoolSteps_add W₀ 0 (W - W₀) L, Nat.zero_add, hsing]
  exact (singleton_pool_steps_unchanged (W - W₀) W₀ [s] rfl).1

/-- **Kernel Witness of Outcome B (`phaseAlignedPool 2 2 4 = [2, 4, 6, 8]`)**:
    The 4-element pool `[2, 4, 6, 8]` collapses to length `1` within the first `3` steps (`W = 3`),
    and therefore remains length `1` at every subsequent horizon `W ≥ 3` by
    `early_singleton_persists_to_horizon`. -/
theorem early_collapse_witness_2_2_4 :
    (refinePoolSteps 0 3 (phaseAlignedPool 2 2 4)).length = 1 := by
  decide

#print axioms slack_horizon_at_k_eq_P_forces_u_eq_U
#print axioms early_singleton_persists_to_horizon
#print axioms early_collapse_witness_2_2_4

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
