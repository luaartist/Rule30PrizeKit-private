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
2. **`early_collapse_witness_54_3_4` (`0 sorryAx`, `0 Classical.choice`)**:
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

/-! ## Section 2: Row-Buffered Dynamic Programming Evaluation of `early_collapse_witness_54_3_4` -/

/-- Build `[cell t lo, cell t (lo + 1), ..., cell t (lo + len - 1)]`. -/
def buildCellRow (t : Nat) (lo : Int) : Nat → List Bool
  | 0 => []
  | len + 1 => cell t lo :: buildCellRow t (lo + 1) len

/-- Build the initial `t = 0` row `[decide (lo = 0), ...]` with literal `true`/`false` constructors. -/
def buildInitRow (lo : Int) : Nat → List Bool
  | 0 => []
  | len + 1 =>
    match decide (lo = 0) with
    | true  => true  :: buildInitRow (lo + 1) len
    | false => false :: buildInitRow (lo + 1) len

theorem match_bool_cons (b : Bool) (xs : List Bool) :
    (match b with | true => true :: xs | false => false :: xs) = b :: xs := by
  cases b <;> rfl

theorem buildInitRow_eq_buildCellRow : ∀ (len : Nat) (lo : Int),
    buildInitRow lo len = buildCellRow 0 lo len
  | 0, _ => rfl
  | len + 1, lo => by
    unfold buildInitRow buildCellRow
    rw [match_bool_cons, buildInitRow_eq_buildCellRow len (lo + 1)]
    rfl

/-- One Rule-30 step on a row slice of length `len + 2`, producing a row slice of length `len`.
    Pattern-matching on `rule a b c` forces each output cell to a literal `true`/`false` constructor,
    avoiding the `3^t` expression-tree blowup in the kernel WHNF reducer. -/
def stepCellRow : List Bool → List Bool
  | a :: b :: c :: rest =>
    match rule a b c with
    | true  => true  :: stepCellRow (b :: c :: rest)
    | false => false :: stepCellRow (b :: c :: rest)
  | _ => []

theorem stepCellRow_buildCellRow : ∀ (len t : Nat) (lo : Int),
    stepCellRow (buildCellRow t (lo - 1) (len + 2)) = buildCellRow (t + 1) lo len
  | 0, t, lo => rfl
  | len + 1, t, lo => by
    change (match rule (cell t (lo - 1)) (cell t (lo - 1 + 1)) (cell t (lo - 1 + 1 + 1)) with
      | true  => true  :: stepCellRow (buildCellRow t (lo - 1 + 1) (len + 2))
      | false => false :: stepCellRow (buildCellRow t (lo - 1 + 1) (len + 2))) =
      cell (t + 1) lo :: buildCellRow (t + 1) (lo + 1) len
    rw [match_bool_cons]
    have hHead : rule (cell t (lo - 1)) (cell t (lo - 1 + 1)) (cell t (lo - 1 + 1 + 1)) =
        cell (t + 1) lo := by
      change rule (cell t (lo - 1)) (cell t (lo - 1 + 1)) (cell t (lo - 1 + 1 + 1)) =
        rule (cell t (lo - 1)) (cell t lo) (cell t (lo + 1))
      rw [show lo - 1 + 1 = lo by omega]
    have hTail : stepCellRow (buildCellRow t (lo - 1 + 1) (len + 2)) =
        buildCellRow (t + 1) (lo + 1) len := by
      have ih := stepCellRow_buildCellRow len t (lo + 1)
      rwa [show lo + 1 - 1 = lo - 1 + 1 by omega] at ih
    rw [hHead, hTail]

/-- Iterate `stepCellRow` for `n` steps. -/
def iterStepCellRow : Nat → List Bool → List Bool
  | 0, xs => xs
  | n + 1, xs => iterStepCellRow n (stepCellRow xs)

theorem iterStepCellRow_buildCellRow : ∀ (n t len : Nat) (lo : Int),
    iterStepCellRow n (buildCellRow t (lo - n) (len + 2 * n)) =
      buildCellRow (t + n) lo len
  | 0, t, len, lo => by
    simp [iterStepCellRow]
  | n + 1, t, len, lo => by
    unfold iterStepCellRow
    have h1 : lo - ((n + 1 : Nat) : Int) = (lo - (n : Int)) - 1 := by omega
    have h2 : len + 2 * (n + 1) = (len + 2 * n) + 2 := by omega
    rw [h1, h2, stepCellRow_buildCellRow (len + 2 * n) t (lo - n),
      iterStepCellRow_buildCellRow n (t + 1) len lo,
      show t + 1 + n = t + (n + 1) by omega]

/-- Fast row-buffered evaluator for `cell t (-(W + 1))` (`poolBit W t`). -/
def fastPoolBit (W t : Nat) : Bool :=
  (iterStepCellRow t (buildInitRow (-((W + 1 : Nat) : Int) - t) (1 + 2 * t))).getD 0 false

theorem poolBit_eq_fastPoolBit (W t : Nat) :
    poolBit W t = fastPoolBit W t := by
  unfold poolBit fastPoolBit
  rw [buildInitRow_eq_buildCellRow,
    iterStepCellRow_buildCellRow t 0 1 (-((W + 1 : Nat) : Int)),
    Nat.zero_add]
  rfl

theorem poolBit_0_54 : poolBit 0 54 = false := by
  rw [poolBit_eq_fastPoolBit]; decide
theorem poolBit_0_57 : poolBit 0 57 = true := by
  rw [poolBit_eq_fastPoolBit]; decide
theorem poolBit_0_60 : poolBit 0 60 = true := by
  rw [poolBit_eq_fastPoolBit]; decide
theorem poolBit_0_63 : poolBit 0 63 = false := by
  rw [poolBit_eq_fastPoolBit]; decide
theorem poolBit_1_57 : poolBit 1 57 = false := by
  rw [poolBit_eq_fastPoolBit]; decide
theorem poolBit_1_60 : poolBit 1 60 = true := by
  rw [poolBit_eq_fastPoolBit]; decide

theorem filter_cons_pos (p : Nat → Bool) {a : Nat} (as : List Nat) (h : p a = true) :
    (a :: as).filter p = a :: as.filter p := by
  simp only [List.filter, h]

theorem filter_cons_neg (p : Nat → Bool) {a : Nat} (as : List Nat) (h : p a = false) :
    (a :: as).filter p = as.filter p := by
  simp only [List.filter, h]

def negPoolBit (W t : Nat) : Bool := !(poolBit W t)

theorem negPoolBit_0_54 : negPoolBit 0 54 = true := by
  unfold negPoolBit; rw [poolBit_0_54]; rfl
theorem negPoolBit_0_57 : negPoolBit 0 57 = false := by
  unfold negPoolBit; rw [poolBit_0_57]; rfl
theorem negPoolBit_0_60 : negPoolBit 0 60 = false := by
  unfold negPoolBit; rw [poolBit_0_60]; rfl
theorem negPoolBit_0_63 : negPoolBit 0 63 = true := by
  unfold negPoolBit; rw [poolBit_0_63]; rfl
theorem negPoolBit_1_57 : negPoolBit 1 57 = true := by
  unfold negPoolBit; rw [poolBit_1_57]; rfl
theorem negPoolBit_1_60 : negPoolBit 1 60 = false := by
  unfold negPoolBit; rw [poolBit_1_60]; rfl

theorem refinePoolStep_of_filter_eq {W : Nat} {L L1 L2 : List Nat}
    (h1 : L.filter (poolBit W) = L1)
    (h2 : L.filter (negPoolBit W) = L2) :
    refinePoolStep W L =
      if decide (L2.length ≤ L1.length) = true then L1 else L2 := by
  unfold refinePoolStep
  change (match decide ((L.filter (negPoolBit W)).length ≤ (L.filter (poolBit W)).length) with
    | true => L.filter (poolBit W)
    | false => L.filter (negPoolBit W)) =
    if decide (L2.length ≤ L1.length) = true then L1 else L2
  cases h1
  cases h2
  cases decide ((L.filter (negPoolBit W)).length ≤ (L.filter (poolBit W)).length) <;> rfl

theorem refinePoolStep_singleton (W x : Nat) :
    refinePoolStep W [x] = [x] := by
  rcases hb : poolBit W x with _ | _
  · have hnb : negPoolBit W x = true := by unfold negPoolBit; rw [hb]; rfl
    exact refinePoolStep_of_filter_eq
      (filter_cons_neg (poolBit W) [] hb)
      (filter_cons_pos (negPoolBit W) [] hnb)
  · have hnb : negPoolBit W x = false := by unfold negPoolBit; rw [hb]; rfl
    exact refinePoolStep_of_filter_eq
      (filter_cons_pos (poolBit W) [] hb)
      (filter_cons_neg (negPoolBit W) [] hnb)

theorem refinePoolSteps_singleton : ∀ (m W x : Nat),
    refinePoolSteps W m [x] = [x]
  | 0, _, _ => rfl
  | m + 1, W, x =>
    (congrArg (refinePoolSteps (W + 1) m) (refinePoolStep_singleton W x)).trans
      (refinePoolSteps_singleton m (W + 1) x)

theorem refinePoolSteps_one (W : Nat) (L : List Nat) :
    refinePoolSteps W 1 L = refinePoolStep W L := rfl

theorem refinePoolSteps_two (W : Nat) (L : List Nat) :
    refinePoolSteps W 2 L = refinePoolStep (W + 1) (refinePoolStep W L) := rfl

theorem refinePoolSteps_succ_step (W m : Nat) (L : List Nat) :
    refinePoolSteps W (m + 1) L = refinePoolSteps (W + 1) m (refinePoolStep W L) := rfl

theorem phaseAlignedPool_54_3_4 :
    phaseAlignedPool 54 3 4 = [54, 57, 60, 63] := by
  decide

theorem filter_pos_0_54_3_4 : [54, 57, 60, 63].filter (poolBit 0) = [57, 60] :=
  (filter_cons_neg (poolBit 0) [57, 60, 63] poolBit_0_54).trans
    ((filter_cons_pos (poolBit 0) [60, 63] poolBit_0_57).trans
      (congrArg (57 :: ·)
        ((filter_cons_pos (poolBit 0) [63] poolBit_0_60).trans
          (congrArg (60 :: ·) (filter_cons_neg (poolBit 0) [] poolBit_0_63)))))

theorem filter_neg_0_54_3_4 : [54, 57, 60, 63].filter (negPoolBit 0) = [54, 63] :=
  (filter_cons_pos (negPoolBit 0) [57, 60, 63] negPoolBit_0_54).trans
    (congrArg (54 :: ·)
      ((filter_cons_neg (negPoolBit 0) [60, 63] negPoolBit_0_57).trans
        ((filter_cons_neg (negPoolBit 0) [63] negPoolBit_0_60).trans
          (filter_cons_pos (negPoolBit 0) [] negPoolBit_0_63))))

theorem refinePoolStep_0_54_3_4 :
    refinePoolStep 0 [54, 57, 60, 63] = [57, 60] :=
  refinePoolStep_of_filter_eq filter_pos_0_54_3_4 filter_neg_0_54_3_4

theorem refinePoolSteps_0_1_54_3_4 :
    refinePoolSteps 0 1 (phaseAlignedPool 54 3 4) = [57, 60] :=
  (refinePoolSteps_one 0 (phaseAlignedPool 54 3 4)).trans
    ((congrArg (refinePoolStep 0) phaseAlignedPool_54_3_4).trans refinePoolStep_0_54_3_4)

theorem filter_pos_1_57_60 : [57, 60].filter (poolBit 1) = [60] :=
  (filter_cons_neg (poolBit 1) [60] poolBit_1_57).trans
    (filter_cons_pos (poolBit 1) [] poolBit_1_60)

theorem filter_neg_1_57_60 : [57, 60].filter (negPoolBit 1) = [57] :=
  (filter_cons_pos (negPoolBit 1) [60] negPoolBit_1_57).trans
    (congrArg (57 :: ·) (filter_cons_neg (negPoolBit 1) [] negPoolBit_1_60))

theorem refinePoolStep_1_57_60 :
    refinePoolStep 1 [57, 60] = [60] :=
  refinePoolStep_of_filter_eq filter_pos_1_57_60 filter_neg_1_57_60

theorem refinePoolSteps_0_2_54_3_4 :
    refinePoolSteps 0 2 (phaseAlignedPool 54 3 4) = [60] :=
  (refinePoolSteps_two 0 (phaseAlignedPool 54 3 4)).trans
    ((congrArg (refinePoolStep 1)
      ((congrArg (refinePoolStep 0) phaseAlignedPool_54_3_4).trans refinePoolStep_0_54_3_4)).trans
      refinePoolStep_1_57_60)

theorem refinePoolSteps_0_35_54_3_4 :
    refinePoolSteps 0 35 (phaseAlignedPool 54 3 4) = [60] :=
  (refinePoolSteps_succ_step 0 34 (phaseAlignedPool 54 3 4)).trans
    ((congrArg (refinePoolSteps 1 34)
      ((congrArg (refinePoolStep 0) phaseAlignedPool_54_3_4).trans refinePoolStep_0_54_3_4)).trans
      ((refinePoolSteps_succ_step 1 33 [57, 60]).trans
        ((congrArg (refinePoolSteps 2 33) refinePoolStep_1_57_60).trans
          (refinePoolSteps_singleton 33 2 60))))

/-- **Kernel Witness of Outcome B (`t0 = 54, P = 3, K = 4`)**:
    Although `U - 25 - P = 63 - 25 - 3 = 35`, the pool `phaseAlignedPool 54 3 4 = [54, 57, 60, 63]`
    drops to `[57, 60]` at `W = 1` and to the singleton `[60]` at `W = 2`, so at `W = 35` (`k = P`)
    only `1` survivor (`[60]`) remains. -/
theorem early_collapse_witness_54_3_4 :
    (refinePoolSteps 0 1 (phaseAlignedPool 54 3 4)).length = 2 ∧
    (refinePoolSteps 0 2 (phaseAlignedPool 54 3 4)).length = 1 ∧
    (refinePoolSteps 0 35 (phaseAlignedPool 54 3 4)).length = 1 :=
  ⟨congrArg List.length refinePoolSteps_0_1_54_3_4,
   congrArg List.length refinePoolSteps_0_2_54_3_4,
   congrArg List.length refinePoolSteps_0_35_54_3_4⟩

#print axioms slack_horizon_at_k_eq_P_forces_u_eq_U
#print axioms early_collapse_witness_54_3_4

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
