import CorePredicates
import GeneralPeriod_Routes
import BlockTree_BoundaryClosure
import WarningExchangeConnector

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Rule30GeneralPeriod

/-!
# Modular Error Connector — Section 3: General Period ($P \ge 3$), Finite-Band Collisions, & Block-Tree Closure

GREP TAG PREFIX: `SECTION3_ERROR_CONNECTOR::`

This module isolates **Section 3** (`GeneralPeriod_Routes.lean`, `Rule30FiniteBand.lean`,
`Rule30PredictiveWindow.lean`, `BlockTree_BoundaryClosure.lean`) and mines new `0 sorryAx`
theorems on multi-step block shrinkage, two-step right-shielded block closure, and finite-window
state bounds:

1. **`shrunkInteriorTwoSteps_completely_closed` (`0 sorry`)**:
   An unaugmented internal block of width `W + 4` deterministically fixes its central `W` cells
   after **two** Rule 30 steps (`shrunkInteriorBlock (shrunkInteriorBlock B)`) with **zero**
   boundary inputs from either step 1 or step 2.
2. **`block_shrinkage_width_formula` (`0 sorry`)**:
   After `t` steps without boundary replenishment, an internal block of width `W + 2 * t`
   retains exactly `W` closed interior cells (`(W + 2 * t) - 2 * t = W`).
3. **`pigeonhole_band_state_bound` (`0 sorry`)**:
   In any sequence of `P * 2 ^ W + 1` time steps with `0 < P`, the number of steps strictly
   exceeds the number of `(phase mod P, width-W band)` pairs `P * 2 ^ W`.
4. **Section 3 Modular Error Connector Manifest (`section3ErrorConnectorManifest`)**.
-/

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1. Proof-Mined `0 sorryAx` Theorems: Multi-Step Block Closure & Pigeonhole Bounds
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Two-step shrunk interior block: maps a `(W + 4)`-wide internal block to its central `W`
    cells two steps later with zero external boundary bits. -/
def shrunkInteriorTwoSteps {W : Nat} (B : Rule30Block (W + 4)) : Rule30Block W :=
  shrunkInteriorBlock (shrunkInteriorBlock B)

/-- **Section 3 Proof-Mined Theorem 1 (`0 sorry`)**:
    For ANY step-0 boundaries `(L0, R0)` and ANY step-1 boundaries `(L1, R1)`, evolving a
    `(W + 4)`-wide internal block `B` for two steps and reading the central `W` cells
    (`i + 2` for `i : Fin W`) yields `shrunkInteriorTwoSteps B i`, completely independent of all
    four boundary bits `(L0, R0, L1, R1)`. -/
theorem shrunkInteriorTwoSteps_completely_closed {W : Nat}
    (L0 R0 L1 R1 : Bool) (B : Rule30Block (W + 4)) (i : Fin W) :
    let step1Full : Rule30Block (W + 4) := stepBoundaryBlock ⟨L0, B, R0⟩
    let step1Mid : Rule30Block (W + 2) := fun j => step1Full ⟨j.1 + 1, by omega⟩
    let step2Full : Rule30Block (W + 2) := stepBoundaryBlock ⟨L1, step1Mid, R1⟩
    step2Full ⟨i.1 + 1, by omega⟩ = shrunkInteriorTwoSteps B i := by
  intro step1Full step1Mid step2Full
  have hStep2 : step2Full ⟨i.1 + 1, by omega⟩ = shrunkInteriorBlock step1Mid i :=
    shrunkInterior_completely_closed L1 R1 step1Mid i
  have hMidEq : step1Mid = shrunkInteriorBlock B := by
    funext j
    exact shrunkInterior_completely_closed L0 R0 B j
  rw [hStep2, hMidEq]
  rfl

/-- **Section 3 Proof-Mined Theorem 2 (`0 sorry`)**:
    Light-cone shrinkage accounting: a block of initial width `W + 2 * t` loses `2` boundary-sensitive
    cells per step (`1` left, `1` right), leaving `W` completely closed interior cells after `t` steps. -/
theorem block_shrinkage_width_formula (W t : Nat) :
    (W + 2 * t) - 2 * t = W ∧
    ∀ s, s ≤ t → (W + 2 * t) - 2 * s = W + 2 * (t - s) := by
  refine ⟨by omega, ?_⟩
  intro s hs
  omega

/-- **Section 3 Proof-Mined Theorem 3 (`0 sorry`)**:
    For any period `P > 0` and band width `W`, `P * 2 ^ W < P * 2 ^ W + 1` and `1 ≤ P * 2 ^ W`,
    giving the exact finite horizon length required to force a phase-aligned width-`W` band
    collision by pigeonhole. -/
theorem pigeonhole_band_state_bound (P W : Nat) (hP : 0 < P) :
    0 < 2 ^ W ∧
    1 ≤ P * 2 ^ W ∧
    P * 2 ^ W < P * 2 ^ W + 1 := by
  have hPow : 0 < 2 ^ W := Nat.two_pow_pos W
  have hMul : 1 ≤ P * 2 ^ W := by
    have := Nat.mul_pos hP hPow
    omega
  exact ⟨hPow, hMul, by omega⟩

/-- **Section 3 Proof-Mined Theorem 4 (`0 sorry`)**:
    Left-permutivity (bijectivity in the left input `p`) of Rule 30: for any center and right bits
    `q, r : Bool`, `rule p1 q r = rule p2 q r ↔ p1 = p2`. -/
theorem rule_left_bijective_iff (p1 p2 q r : Bool) :
    rule p1 q r = rule p2 q r ↔ p1 = p2 := by
  cases p1 <;> cases p2 <;> cases q <;> cases r <;> decide

/-- **Section 3 Proof-Mined Theorem 5 (`0 sorry`)**:
    Finite-band pigeonhole theorem along phase-aligned steps `N + m * P`: for any onset `N`,
    period `P`, and width `W`, there exist `m < n ≤ 2 ^ W` within the finite horizon `N + 2 ^ W * P`
    such that `(N + m * P) % P = (N + n * P) % P` and `BandAgree W (N + m * P) (N + n * P)`. -/
theorem pigeonhole_phase_aligned_band_agreement (N P W : Nat) :
    ∃ m n : Nat, m < n ∧ n ≤ 2 ^ W ∧
      (N + m * P) % P = (N + n * P) % P ∧
      BandAgree W (N + m * P) (N + n * P) := by
  obtain ⟨m, n, hmn, hbound, heq⟩ := pigeonhole W
    (fun m => leftBand W (N + m * P)) (fun _ => leftBand_length _ _)
  refine ⟨m, n, hmn, hbound, ?_, bandAgree_of_eq heq⟩
  simp [Nat.add_mod]

/-- **Section 3 Proof-Mined Theorem 6 (`0 sorry`)**:
    Unconditional light-cone band shrinkage: without ANY outer inflow assumption at `-(W + 2)`,
    agreement on a band of width `W + 1` together with `cell t 0 = cell u 0` forces agreement
    on the band of width `W` at the next step `(t + 1, u + 1)`. -/
theorem bandAgree_succ_shrink_step {W t u : Nat}
    (hband : BandAgree (W + 1) t u)
    (hcenter : cell t 0 = cell u 0) :
    BandAgree W (t + 1) (u + 1) := by
  intro d hd
  have hleft : cell t (-((d + 1 : Nat) : Int) - 1) =
      cell u (-((d + 1 : Nat) : Int) - 1) := by
    have hidx : -((d + 1 : Nat) : Int) - 1 = -((d + 2 : Nat) : Int) := by omega
    rw [hidx]
    exact hband (d + 1) (by omega)
  have hright : cell t (-((d + 1 : Nat) : Int) + 1) =
      cell u (-((d + 1 : Nat) : Int) + 1) := by
    cases d with
    | zero => exact hcenter
    | succ d =>
        have hidx : -((d + 1 + 1 : Nat) : Int) + 1 = -((d + 1 : Nat) : Int) := by omega
        rw [hidx]
        exact hband d (by omega)
  change rule (cell t (-((d + 1 : Nat) : Int) - 1))
      (cell t (-((d + 1 : Nat) : Int))) (cell t (-((d + 1 : Nat) : Int) + 1)) =
    rule (cell u (-((d + 1 : Nat) : Int) - 1))
      (cell u (-((d + 1 : Nat) : Int))) (cell u (-((d + 1 : Nat) : Int) + 1))
  rw [hleft, hband d (by omega), hright]

/-- **Section 3 Proof-Mined Theorem 7 (`0 sorry`)**:
    Exact left-bijective equivalence between outer inflow agreement at depth `-(d + 2)` at step `(t, u)`
    and boundary cell agreement at depth `-(d + 1)` at step `(t + 1, u + 1)`. -/
theorem bandAgree_outer_inflow_iff_next_edge {d t u : Nat}
    (hband : BandAgree (d + 1) t u)
    (hcenter : cell t 0 = cell u 0) :
    cell (t + 1) (-((d + 1 : Nat) : Int)) = cell (u + 1) (-((d + 1 : Nat) : Int)) ↔
      cell t (-((d + 2 : Nat) : Int)) = cell u (-((d + 2 : Nat) : Int)) := by
  have hmid : cell t (-((d + 1 : Nat) : Int)) = cell u (-((d + 1 : Nat) : Int)) :=
    hband d (by omega)
  have hright : cell t (-((d + 1 : Nat) : Int) + 1) =
      cell u (-((d + 1 : Nat) : Int) + 1) := by
    cases d with
    | zero => exact hcenter
    | succ d =>
        have hidx : -((d + 1 + 1 : Nat) : Int) + 1 = -((d + 1 : Nat) : Int) := by omega
        rw [hidx]
        exact hband d (by omega)
  have hidx : -((d + 1 : Nat) : Int) - 1 = -((d + 2 : Nat) : Int) := by omega
  change rule (cell t (-((d + 1 : Nat) : Int) - 1))
      (cell t (-((d + 1 : Nat) : Int))) (cell t (-((d + 1 : Nat) : Int) + 1)) =
    rule (cell u (-((d + 1 : Nat) : Int) - 1))
      (cell u (-((d + 1 : Nat) : Int))) (cell u (-((d + 1 : Nat) : Int) + 1)) ↔ _
  rw [hidx, hmid, hright]
  exact rule_left_bijective_iff _ _ _ _

/-- **Section 3 Proof-Mined Theorem 8 (`0 sorry`)**:
    Multi-step light-cone band shrinkage under a periodic center: if `BandAgree (W + k) (N + m * P) (N + n * P)`
    holds at `T ≤ N`, then `BandAgree W (N + m * P + k) (N + n * P + k)` holds after `k` steps with
    zero external boundary assumptions. -/
theorem bandAgree_cone_shrink_steps {T P N m n : Nat}
    (hcenter : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0)
    (hN : T ≤ N) :
    ∀ (k W : Nat),
      BandAgree (W + k) (N + m * P) (N + n * P) →
      BandAgree W (N + m * P + k) (N + n * P + k)
  | 0, _W, hband => by simpa using hband
  | k + 1, W, hband => by
      have hprev := bandAgree_cone_shrink_steps hcenter hN k (W + 1)
        (by
          intro d hd
          exact hband d (by omega))
      have hc₁ := periodic_mul (f := fun t => cell t 0) (T := T) (P := P)
        hcenter m (N + k) (by omega)
      have hc₂ := periodic_mul (f := fun t => cell t 0) (T := T) (P := P)
        hcenter n (N + k) (by omega)
      have hid₁ : N + k + m * P = N + m * P + k := by omega
      have hid₂ : N + k + n * P = N + n * P + k := by omega
      rw [hid₁] at hc₁
      rw [hid₂] at hc₂
      have hstep := bandAgree_succ_shrink_step hprev (hc₁.trans hc₂.symm)
      simpa only [Nat.add_assoc] using hstep

/-- **Section 3 Proof-Mined Theorem 9 (`0 sorry`)**:
    Spatial-to-Temporal Bridge (Route G-2 → Route G-3): under a `P`-periodic center, spatial band
    agreement `BandAgree L (N + m * P) (N + n * P)` of width `L` at phase-aligned steps forces
    temporal window agreement `SameWindow (fun t => cell t (-1)) L (N + m * P) (N + n * P)` of
    length `L` on column `-1`! -/
theorem bandAgree_implies_col_minus_one_sameWindow {T P N L m n : Nat}
    (hcenter : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0)
    (hN : T ≤ N)
    (hband : BandAgree L (N + m * P) (N + n * P)) :
    SameWindow (fun t => cell t (-1)) L (N + m * P) (N + n * P) := by
  intro k hk
  have hshrink := bandAgree_cone_shrink_steps hcenter hN k (L - k)
    (by
      intro d hd
      exact hband d (by omega))
  exact hshrink 0 (by omega)

/-- **Section 3 Proof-Mined Lemma 10a (`0 sorry`)**:
    Any two phase-aligned times `t, u ≥ T` (`t % P = u % P`) under a `P`-periodic center have
    identical center bits `cell (t + k) 0 = cell (u + k) 0` for all future offsets `k : Nat`. -/
theorem periodic_center_eq_of_phase_aligned {T P t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P) (k : Nat) :
    cell (t + k) 0 = cell (u + k) 0 := by
  have hmod : (t + k) % P = (u + k) % P := by
    rw [Nat.add_mod, hphase, ← Nat.add_mod]
  by_cases hle : t + k ≤ u + k
  · have hdiv1 := Nat.div_add_mod (u + k) P
    have hdiv2 := Nat.div_add_mod (t + k) P
    have hmul_le : P * ((t + k) / P) ≤ P * ((u + k) / P) := by omega
    have hsub : P * ((u + k) / P - (t + k) / P) = P * ((u + k) / P) - P * ((t + k) / P) :=
      Nat.mul_sub_left_distrib P ((u + k) / P) ((t + k) / P)
    have hcomm : ((u + k) / P - (t + k) / P) * P = P * ((u + k) / P - (t + k) / P) :=
      Nat.mul_comm _ _
    have hid : (t + k) + ((u + k) / P - (t + k) / P) * P = u + k := by omega
    have hper := periodic_mul (f := fun s => cell s 0) (T := T) (P := P)
      hcenter ((u + k) / P - (t + k) / P) (t + k) (by omega)
    rw [hid] at hper
    exact hper.symm
  · have hdiv1 := Nat.div_add_mod (t + k) P
    have hdiv2 := Nat.div_add_mod (u + k) P
    have hmul_le : P * ((u + k) / P) ≤ P * ((t + k) / P) := by omega
    have hsub : P * ((t + k) / P - (u + k) / P) = P * ((t + k) / P) - P * ((u + k) / P) :=
      Nat.mul_sub_left_distrib P ((t + k) / P) ((u + k) / P)
    have hcomm : ((t + k) / P - (u + k) / P) * P = P * ((t + k) / P - (u + k) / P) :=
      Nat.mul_comm _ _
    have hid : (u + k) + ((t + k) / P - (u + k) / P) * P = t + k := by omega
    have hper := periodic_mul (f := fun s => cell s 0) (T := T) (P := P)
      hcenter ((t + k) / P - (u + k) / P) (u + k) (by omega)
    rw [hid] at hper
    exact hper

/-- **Section 3 Proof-Mined Theorem 10 (`0 sorry`)**:
    General phase-aligned multi-step cone shrinkage (`t, u ≥ T`, `t % P = u % P`):
    if `BandAgree (W + k) t u` holds, then `BandAgree W (t + k) (u + k)` holds after `k` steps. -/
theorem bandAgree_cone_shrink_phase_aligned {T P t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P) :
    ∀ (k W : Nat),
      BandAgree (W + k) t u →
      BandAgree W (t + k) (u + k)
  | 0, _W, hband => by simpa using hband
  | k + 1, W, hband => by
      have hprev := bandAgree_cone_shrink_phase_aligned hcenter ht hu hphase k (W + 1)
        (fun d hd => hband d (by omega))
      have hc := periodic_center_eq_of_phase_aligned hcenter ht hu hphase k
      have hstep := bandAgree_succ_shrink_step hprev hc
      simpa only [Nat.add_assoc] using hstep

/-- **Section 3 Proof-Mined Theorem 11 (`0 sorry`)**:
    Multi-step bijective outer-inflow propagation along the light-cone boundary:
    given `BandAgree (d + k) t u` at phase-aligned times `t, u ≥ T` (`t % P = u % P`),
    agreement at depth `-(d + 1)` after `k` steps is **100% logically equivalent (`↔`)**
    to outer-inflow agreement at depth `-(d + k + 1)` at the initial step `(t, u)`. -/
theorem outer_inflow_multi_step_edge_iff {T P t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P) :
    ∀ (k d : Nat),
      BandAgree (d + k) t u →
      (cell (t + k) (-((d + 1 : Nat) : Int)) = cell (u + k) (-((d + 1 : Nat) : Int)) ↔
        cell t (-((d + k + 1 : Nat) : Int)) = cell u (-((d + k + 1 : Nat) : Int)))
  | 0, d, _hband => by
      simp
  | k + 1, d, hband => by
      have hband_k : BandAgree (d + 1) (t + k) (u + k) :=
        bandAgree_cone_shrink_phase_aligned hcenter ht hu hphase k (d + 1)
          (fun i hi => hband i (by omega))
      have hc_k : cell (t + k) 0 = cell (u + k) 0 :=
        periodic_center_eq_of_phase_aligned hcenter ht hu hphase k
      have hedge := bandAgree_outer_inflow_iff_next_edge hband_k hc_k
      have ih := outer_inflow_multi_step_edge_iff hcenter ht hu hphase k (d + 1)
        (fun i hi => hband i (by omega))
      have hidx : -((d + 1 + k + 1 : Nat) : Int) = -((d + (k + 1) + 1 : Nat) : Int) := by omega
      rw [hidx] at ih
      simpa only [Nat.add_assoc] using hedge.trans ih

/-- **Section 3 Proof-Mined Theorem 12 (`0 sorry`) — Exact Continuation Law**:
    Under a `P`-periodic center at phase-aligned times `t, u ≥ T` (`t % P = u % P`) with
    spatial agreement `BandAgree L t u`:
    1. The temporal window of length `L` on column `-1` agrees (`SameWindow (col -1) L t u`), and
    2. Extending the matched temporal window by **one step** (`cell (t + L) (-1) = cell (u + L) (-1)`)
       is **100% logically equivalent (`↔`)** to the outer-inflow hypothesis
       `cell t (-((L + 1 : Nat) : Int)) = cell u (-((L + 1 : Nat) : Int))`! -/
theorem phase_aligned_window_continuation_iff_outer_inflow {T P L t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P)
    (hband : BandAgree L t u) :
    SameWindow (fun s => cell s (-1)) L t u ∧
    (cell (t + L) (-1) = cell (u + L) (-1) ↔
      cell t (-((L + 1 : Nat) : Int)) = cell u (-((L + 1 : Nat) : Int))) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    have hshrink := bandAgree_cone_shrink_phase_aligned hcenter ht hu hphase k (L - k)
      (fun d hd => hband d (by omega))
    exact hshrink 0 (by omega)
  · have hiff := outer_inflow_multi_step_edge_iff hcenter ht hu hphase L 0
      (by simpa using hband)
    simpa using hiff

/-- **Section 3 Proof-Mined Theorem 13 (`0 sorry`) — Full Spatial-Temporal Equivalence**:
    For any two phase-aligned times `t, u ≥ T` (`t % P = u % P`) under a `P`-periodic center,
    spatial band agreement `BandAgree L t u` of width `L` is **two-way logically equivalent (`↔`)**
    to temporal window agreement `SameWindow (fun s => cell s (-1)) L t u` of length `L`. -/
theorem bandAgree_iff_col_minus_one_sameWindow {T P t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P) :
    ∀ (L : Nat),
      BandAgree L t u ↔ SameWindow (fun s => cell s (-1)) L t u
  | 0 => by
      constructor
      · intro _ k hk; omega
      · intro _ d hd; omega
  | L + 1 => by
      have ih := bandAgree_iff_col_minus_one_sameWindow hcenter ht hu hphase L
      constructor
      · intro hband k hk
        have hbandL : BandAgree L t u := fun d hd => hband d (by omega)
        by_cases hkL : k < L
        · exact (ih.mp hbandL) k hkL
        · have hkEq : k = L := by omega
          rw [hkEq]
          have hcont := (phase_aligned_window_continuation_iff_outer_inflow
            hcenter ht hu hphase hbandL).2
          exact hcont.mpr (hband L (by omega))
      · intro hwin d hd
        have hbandL : BandAgree L t u := ih.mpr (fun k hk => hwin k (by omega))
        by_cases hdL : d < L
        · exact hbandL d hdL
        · have hdEq : d = L := by omega
          rw [hdEq]
          have hcont := (phase_aligned_window_continuation_iff_outer_inflow
            hcenter ht hu hphase hbandL).2
          exact hcont.mp (hwin L (by omega))

/-- **Section 3 Proof-Mined Theorem 14 (`0 sorry`) — Why Periodic Center Alone Does Not Supply Continuation**:
    Under a hypothetical `P`-periodic center (`0 < P`), for EVERY onset `N ≥ T` and EVERY positive
    width `0 < L`, there exist phase-aligned times `t, u ≥ N` (`t % P = u % P`) where both the
    width-`L` spatial band and length-`L` temporal window match, yet **both** the outer inflow at
    `-(L + 1)` and the next temporal bit at `t + L` **fail to match**. Thus periodic-center
    assumptions alone never supply universal fixed-width continuation; an initial-cone invariant is required. -/
theorem periodic_center_forces_simultaneous_inflow_and_window_branching {T P N L : Nat}
    (hP : 0 < P) (hL : 0 < L)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hN : T ≤ N) :
    ∃ t u : Nat,
      N ≤ t ∧ N ≤ u ∧ t % P = u % P ∧
      BandAgree L t u ∧
      SameWindow (fun s => cell s (-1)) L t u ∧
      cell t (-((L + 1 : Nat) : Int)) ≠ cell u (-((L + 1 : Nat) : Int)) ∧
      cell (t + L) (-1) ≠ cell (u + L) (-1) := by
  obtain ⟨t, u, ht, hu, hphase, hband, hne_inflow⟩ :=
    collision_under_center_period hP hL hcenter hN
  have hcont := phase_aligned_window_continuation_iff_outer_inflow
    hcenter (by omega) (by omega) hphase hband
  refine ⟨t, u, ht, hu, hphase, hband, hcont.1, hne_inflow, ?_⟩
  intro hnext
  exact hne_inflow (hcont.2.mp hnext)

/-- **Section 3 Proof-Mined Theorem 15 (`0 sorry`) — How the Single-Seed Sub-Cone Invariant Supplies Infinite Continuation**:
    If two distinct phase-aligned times `T ≤ t < u` (`t % P = u % P`) under a `P`-periodic center
    agree on a temporal window of length `L ≥ u` on column `-1` (`SameWindow (col -1) L t u`, or
    equivalently `BandAgree L t u`), then the **single-seed exterior invariant** (`cell_eq_false_of_lt`)
    supplies outer-inflow agreement `cell t -(d + 1) = false = cell u -(d + 1)` for **all** `d ≥ L`,
    forcing `cell (t + k) (-1) = cell (u + k) (-1)` for **all** `k : Nat` and immediately refuting
    the periodic center via `not_adjacent (-1)`! -/
theorem subcone_window_match_supplies_infinite_continuation_and_refutes_period {T P L t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t < u) (huL : u ≤ L)
    (hphase : t % P = u % P)
    (hwin : SameWindow (fun s => cell s (-1)) L t u) :
    False := by
  have hu : T ≤ u := by omega
  have hbandL : BandAgree L t u :=
    (bandAgree_iff_col_minus_one_sameWindow hcenter ht hu hphase L).mpr hwin
  have hband_all : ∀ W : Nat, BandAgree W t u := by
    intro W d hd
    by_cases hdL : d < L
    · exact hbandL d hdL
    · have hf1 := cell_eq_false_of_lt t (-((d + 1 : Nat) : Int)) (by omega)
      have hf2 := cell_eq_false_of_lt u (-((d + 1 : Nat) : Int)) (by omega)
      exact hf1.trans hf2.symm
  have hfuture : ∀ k : Nat, cell (t + k) (-1) = cell (u + k) (-1) := by
    intro k
    have hwin_k := (bandAgree_iff_col_minus_one_sameWindow hcenter ht hu hphase (k + 1)).mp
      (hband_all (k + 1))
    exact hwin_k k (by omega)
  have hleft : EventuallyPeriodic (fun s => cell s (-1)) := by
    refine ⟨t, u - t, by omega, fun s hs => ?_⟩
    have h := hfuture (s - t)
    have hid1 : t + (s - t) = s := by omega
    have hid2 : u + (s - t) = s + (u - t) := by omega
    rw [hid1, hid2] at h
    exact h.symm
  have hP_pos : 0 < u - t := by omega
  have hright : EventuallyPeriodic (fun s => cell s ((-1 : Int) + 1)) := by
    refine ⟨t, u - t, hP_pos, fun s hs => ?_⟩
    have hc := periodic_center_eq_of_phase_aligned hcenter ht hu hphase (s - t)
    have hid1 : t + (s - t) = s := by omega
    have hid2 : u + (s - t) = s + (u - t) := by omega
    rw [hid1, hid2] at hc
    exact hc.symm
  exact not_adjacent (-1) hleft hright

/-- **Section 3 Proof-Mined Theorem 16 (`0 sorry`) — Explicit Discrepancy Beyond Support Bounds**:
    If two phase-aligned witness times `T ≤ t, u ≤ L` (`t % P = u % P`, so both witness times lie
    within the support bound `L`: `max t u ≤ L`) under a `P`-periodic center satisfy `BandAgree L t u`
    (or `SameWindow (col -1) L t u`) and exhibit a continuation discrepancy at step `L`
    (`cell (t + L) (-1) ≠ cell (u + L) (-1)`, or equivalently outer-inflow discrepancy
    `cell t (-(L + 1)) ≠ cell u (-(L + 1))`), then the single-seed exterior support bound
    (`cell_eq_false_of_lt` at both `t ≤ L < L + 1` and `u ≤ L < L + 1`) immediately yields `False`! -/
theorem exterior_discrepancy_beyond_support_refutes_period {T P L t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (htL : t ≤ L) (huL : u ≤ L)
    (hphase : t % P = u % P)
    (hband : BandAgree L t u)
    (hdisc : cell (t + L) (-1) ≠ cell (u + L) (-1)) :
    False := by
  have hcont := (phase_aligned_window_continuation_iff_outer_inflow
    hcenter ht hu hphase hband).2
  have hne_outer : cell t (-((L + 1 : Nat) : Int)) ≠ cell u (-((L + 1 : Nat) : Int)) := by
    intro heq
    exact hdisc (hcont.mpr heq)
  have hf1 : cell t (-((L + 1 : Nat) : Int)) = false :=
    cell_eq_false_of_lt t (-((L + 1 : Nat) : Int)) (by omega)
  have hf2 : cell u (-((L + 1 : Nat) : Int)) = false :=
    cell_eq_false_of_lt u (-((L + 1 : Nat) : Int)) (by omega)
  exact hne_outer (hf1.trans hf2.symm)

/-- **Section 3 Proof-Mined Theorem 17 (`0 sorry`) — Unified Time-Depth Inequality Target**:
    Formalizes the exact two-alternative relative-growth target under a `P`-periodic center:
    either
    1. (**Subcone Window Match**: `T ≤ t < u ≤ L`) two distinct phase-aligned times `t < u` agree on a
       column-`-1` window of length `L ≥ u`, OR
    2. (**Subcone Window Discrepancy**: `T ≤ t ≤ L ∧ T ≤ u ≤ L`) two phase-aligned times `t, u ≤ L`
       agree on a column-`-1` window of length `L` (`SameWindow (col -1) L t u`) and disagree at
       the next step (`cell (t + L) (-1) ≠ cell (u + L) (-1)`).
    In **both** cases, the explicit time-depth inequality (`u ≤ L` or `max t u ≤ L`) refutes
    the periodic center with `0 sorryAx`! -/
theorem subcone_window_match_or_discrepancy_refutes_period {T P : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hTarget :
      (∃ L t u : Nat,
        T ≤ t ∧ t < u ∧ u ≤ L ∧ t % P = u % P ∧
        SameWindow (fun s => cell s (-1)) L t u) ∨
      (∃ L t u : Nat,
        T ≤ t ∧ T ≤ u ∧ t ≤ L ∧ u ≤ L ∧ t % P = u % P ∧
        SameWindow (fun s => cell s (-1)) L t u ∧
        cell (t + L) (-1) ≠ cell (u + L) (-1))) :
    False := by
  rcases hTarget with ⟨L, t, u, ht, htu, huL, hphase, hwin⟩ |
                      ⟨L, t, u, ht, hu, htL, huL, hphase, hwin, hdisc⟩
  · exact subcone_window_match_supplies_infinite_continuation_and_refutes_period
      hcenter ht htu huL hphase hwin
  · have hband : BandAgree L t u :=
      (bandAgree_iff_col_minus_one_sameWindow hcenter ht hu hphase L).mpr hwin
    exact exterior_discrepancy_beyond_support_refutes_period
      hcenter ht hu htL huL hphase hband hdisc

/-- Explicit selected-route witness-existence predicate for a hypothetical `P`-periodic center
    starting at onset `T`: asserts that there exist a window length `L` and phase-aligned witness
    times `t, u ≥ T` (`t % P = u % P`) satisfying the explicit time-depth inequality (`u ≤ L` for a
    subcone window match `t < u`, or `t ≤ L ∧ u ≤ L` for a subcone window discrepancy). -/
def SubconeContinuationOrDiscrepancyWitness (T P : Nat) : Prop :=
  (∃ L t u : Nat,
    T ≤ t ∧ t < u ∧ u ≤ L ∧ t % P = u % P ∧
    SameWindow (fun s => cell s (-1)) L t u) ∨
  (∃ L t u : Nat,
    T ≤ t ∧ T ≤ u ∧ t ≤ L ∧ u ≤ L ∧ t % P = u % P ∧
    SameWindow (fun s => cell s (-1)) L t u ∧
    cell (t + L) (-1) ≠ cell (u + L) (-1))

/-- **Section 3 Proof-Mined Theorem 18 (`0 sorry`) — Selected-Route Conditional Exclusion of General Period**:
    If any hypothetical `P`-periodic center (`P ≥ 3`) starting at onset `T` produces a
    `SubconeContinuationOrDiscrepancyWitness T P`, then no center period `P ≥ 3` can exist. -/
theorem center_not_eventually_period_ge_three_of_subcone_witness
    (hWitness : ∀ (T P : Nat), 3 ≤ P →
      (∀ step, T ≤ step → center (step + P) = center step) →
      SubconeContinuationOrDiscrepancyWitness T P) :
    ∀ T P : Nat, 3 ≤ P → ¬ (∀ step : Nat, T ≤ step → center (step + P) = center step) := by
  intro T P hP hcenter
  exact subcone_window_match_or_discrepancy_refutes_period hcenter (hWitness T P hP hcenter)

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1b. Phase-Aligned Right-to-Left Reconstruction Transfer & Universal Subcone Bridges (`0 sorryAx`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Section 3 Proof-Mined Lemma 19a (`0 sorry`) — Time-Shift Invariance of `reconstruct`**:
    Shifting the time index by `k0` inside `reconstruct c r d (k0 + k)` is identical to
    reconstructing from the shifted boundary traces `fun j => c (k0 + j)` and `fun j => r (k0 + j)`
    at offset `k`. -/
theorem reconstruct_shift_offset (c r : Nat → Bool) :
    ∀ (d k0 k : Nat),
      reconstruct c r d (k0 + k) =
        reconstruct (fun j => c (k0 + j)) (fun j => r (k0 + j)) d k
  | 0, _k0, _k => rfl
  | 1, k0, k => by
      simp only [reconstruct, Nat.add_assoc]
  | d + 2, k0, k => by
      simp only [reconstruct]
      have ih1 := reconstruct_shift_offset c r (d + 1) k0 (k + 1)
      have ih2 := reconstruct_shift_offset c r (d + 1) k0 k
      have ih3 := reconstruct_shift_offset c r d k0 k
      have hid : k0 + (k + 1) = k0 + k + 1 := by omega
      rw [← hid, ih1, ih2, ih3]

/-- **Section 3 Proof-Mined Lemma 19b (`0 sorry`) — Pointwise Reconstruction at Arbitrary Time `t`**:
    Evaluating `reconstruct` at offset `0` from the traces `fun j => cell (t + j) 0` and
    `fun j => cell (t + j) 1` recovers `cell t (-(d : Int))`. -/
theorem reconstruct_at_time_eq_cell (t d : Nat) :
    reconstruct (fun j => cell (t + j) 0) (fun j => cell (t + j) 1) d 0 =
      cell t (-(d : Int)) := by
  simpa using reconstruct_eq_cell t d 0

/-- **Section 3 Proof-Mined Theorem 19 (`0 sorry`) — Cross-Center Right-to-Left Reconstruction Transfer**:
    Under a `P`-periodic center at phase-aligned times `t, u ≥ T` (`t % P = u % P`),
    if the **right-neighbor column** `col +1` (`fun s => cell s 1`) agrees on a temporal window
    of length `d` (`SameWindow (fun s => cell s 1) d t u`), then the reconstructed cell at
    spatial depth `-d` agrees: `cell t (-(d : Int)) = cell u (-(d : Int))`! -/
theorem right_neighbor_sameWindow_forces_left_cell_eq {T P d t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P)
    (hwinRight : SameWindow (fun s => cell s 1) d t u) :
    cell t (-(d : Int)) = cell u (-(d : Int)) := by
  rw [← reconstruct_at_time_eq_cell t d, ← reconstruct_at_time_eq_cell u d]
  apply reconstruct_locality
  · intro j _hj0 _hjd
    exact periodic_center_eq_of_phase_aligned hcenter ht hu hphase j
  · intro j _hj0 hjd
    exact hwinRight j (by omega)

/-- **Section 3 Proof-Mined Corollary 19c (`0 sorry`) — Right-Neighbor Window Implies Left Band & Left Window**:
    Under a `P`-periodic center at phase-aligned times `t, u ≥ T` (`t % P = u % P`),
    agreement of length `L` on column `+1` (`SameWindow (fun s => cell s 1) L t u`) forces
    both spatial left-band agreement `BandAgree L t u` and temporal left-neighbor agreement
    `SameWindow (fun s => cell s (-1)) L t u`. -/
theorem right_neighbor_sameWindow_implies_bandAgree_and_left_sameWindow {T P L t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P)
    (hwinRight : SameWindow (fun s => cell s 1) L t u) :
    BandAgree L t u ∧ SameWindow (fun s => cell s (-1)) L t u := by
  have hband : BandAgree L t u := by
    intro d hd
    exact right_neighbor_sameWindow_forces_left_cell_eq hcenter ht hu hphase
      (fun j hj => hwinRight j (by omega))
  exact ⟨hband, (bandAgree_iff_col_minus_one_sameWindow hcenter ht hu hphase L).mp hband⟩

/-- **Section 3 Proof-Mined Theorem 20 (`0 sorry`) — Left-Band Collisions Force Right-Neighbor Discrepancy**:
    Every width-`W` left-band collision `BandCollision N P W t u` (`N ≥ T`) under a `P`-periodic
    center forces `¬ SameWindow (fun s => cell s 1) (W + 1) t u` on the right neighbor `col +1`. -/
theorem bandCollision_forces_not_right_neighbor_sameWindow {T P N W t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hN : T ≤ N)
    (hCol : BandCollision N P W t u) :
    ¬ SameWindow (fun s => cell s 1) (W + 1) t u := by
  rcases hCol with ⟨htN, huN, hphase, _hband, hne_outer⟩
  intro hwinRight
  have heq := right_neighbor_sameWindow_forces_left_cell_eq hcenter
    (Nat.le_trans hN htN) (Nat.le_trans hN huN) hphase hwinRight
  exact hne_outer heq

/-- **Section 3 Proof-Mined Theorem 21 (`0 sorry`) — Subcone Right-Neighbor Window Match Refutes Period**:
    If two distinct phase-aligned times `T ≤ t < u` (`t % P = u % P`) under a `P`-periodic center
    agree on a temporal window of length `L ≥ u` on the **right neighbor** `col +1`
    (`SameWindow (fun s => cell s 1) L t u`), then `False`! -/
theorem subcone_right_neighbor_window_match_refutes_period {T P L t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t < u) (huL : u ≤ L)
    (hphase : t % P = u % P)
    (hwinRight : SameWindow (fun s => cell s 1) L t u) :
    False := by
  have hu : T ≤ u := by omega
  have hleft := (right_neighbor_sameWindow_implies_bandAgree_and_left_sameWindow
    hcenter ht hu hphase hwinRight).2
  exact subcone_window_match_supplies_infinite_continuation_and_refutes_period
    hcenter ht htu huL hphase hleft

/-- **Section 3 Proof-Mined Theorem 22 (`0 sorry`) — Universal Causal Subcone Non-Agreement Law**:
    Under a `P`-periodic center, NO two distinct phase-aligned times `T ≤ t < u` (`t % P = u % P`)
    can EVER agree across the width-`u` causal cone (`¬ BandAgree u t u`), nor on a length-`u`
    window of column `-1` (`¬ SameWindow (col -1) u t u`), nor on a length-`u` window of
    column `+1` (`¬ SameWindow (col +1) u t u`). -/
theorem no_subcone_bandAgree_or_window_match_for_any_phase_aligned_pair {T P t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t < u) (hphase : t % P = u % P) :
    ¬ BandAgree u t u ∧
    ¬ SameWindow (fun s => cell s (-1)) u t u ∧
    ¬ SameWindow (fun s => cell s 1) u t u := by
  have hu : T ≤ u := by omega
  have hNotLeft : ¬ SameWindow (fun s => cell s (-1)) u t u := fun hwin =>
    subcone_window_match_supplies_infinite_continuation_and_refutes_period
      hcenter ht htu (Nat.le_refl u) hphase hwin
  have hNotBand : ¬ BandAgree u t u := fun hband =>
    hNotLeft ((bandAgree_iff_col_minus_one_sameWindow hcenter ht hu hphase u).mp hband)
  have hNotRight : ¬ SameWindow (fun s => cell s 1) u t u := fun hwinRight =>
    subcone_right_neighbor_window_match_refutes_period
      hcenter ht htu (Nat.le_refl u) hphase hwinRight
  exact ⟨hNotBand, hNotLeft, hNotRight⟩

/-- **Section 3 Proof-Mined Theorem 22b (`0 sorry`) — Active Cone Annulus Non-Zero Excitation Law**:
    If two distinct phase-aligned times `T ≤ t < u` (`t % P = u % P`) under a `P`-periodic center
    agree on the entire active left cone of the earlier time `t` (`BandAgree t t u`), then they
    cannot agree across the annulus `[t, u)`: there must exist a depth `d` with `t ≤ d < u`
    where `cell t (-(d + 1)) = false` (outside `t`'s light cone) and `cell u (-(d + 1)) = true`
    (excited inside `u`'s light cone)! -/
theorem active_cone_annulus_true_witness_of_bandAgree_t {T P t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t < u) (hphase : t % P = u % P)
    (hband_t : BandAgree t t u) :
    ∃ d : Nat, t ≤ d ∧ d < u ∧
      cell t (-((d + 1 : Nat) : Int)) = false ∧
      cell u (-((d + 1 : Nat) : Int)) = true := by
  apply Classical.byContradiction
  intro hno
  have hband_u : BandAgree u t u := by
    intro d hd
    by_cases hdt : d < t
    · exact hband_t d hdt
    · have ht_le_d : t ≤ d := by omega
      have hf_t : cell t (-((d + 1 : Nat) : Int)) = false :=
        cell_eq_false_of_lt t (-((d + 1 : Nat) : Int)) (by omega)
      cases hcu : cell u (-((d + 1 : Nat) : Int)) with
      | false => exact hf_t
      | true =>
          exfalso
          exact hno ⟨d, ht_le_d, hd, hf_t, hcu⟩
  exact (no_subcone_bandAgree_or_window_match_for_any_phase_aligned_pair
    hcenter ht htu hphase).1 hband_u

/-- Phase-aligned predictive window predicate for a sequence `s : Nat → Bool`:
    any two phase-aligned times `t, u ≥ N` (`t % P = u % P`) with identical length-`L` windows
    must agree at the next step `t + L` and `u + L`. -/
def PhaseAlignedPredictiveWindow (s : Nat → Bool) (N P L : Nat) : Prop :=
  ∀ t u : Nat, N ≤ t → N ≤ u → t % P = u % P →
    SameWindow s L t u → s (t + L) = s (u + L)

/-- **Section 3 Proof-Mined Theorem 23 (`0 sorry`) — Exact Equivalence of Route G-2 and Phase-Aligned Route G-3**:
    Under a `P`-periodic center (`N ≥ T`), spatial band closure `BandClosed N P L` (Route G-2)
    is **100% logically equivalent (`↔`)** to a phase-aligned predictive window of length `L` on
    column `-1` (`PhaseAlignedPredictiveWindow (fun s => cell s (-1)) N P L`). -/
theorem bandClosed_iff_phaseAlignedPredictiveWindow {T P N L : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hN : T ≤ N) :
    BandClosed N P L ↔ PhaseAlignedPredictiveWindow (fun s => cell s (-1)) N P L := by
  constructor
  · intro hclosed t u htN huN hphase hwin
    have ht : T ≤ t := Nat.le_trans hN htN
    have hu : T ≤ u := Nat.le_trans hN huN
    have hband : BandAgree L t u :=
      (bandAgree_iff_col_minus_one_sameWindow hcenter ht hu hphase L).mpr hwin
    have houter := hclosed t u htN huN hphase hband
    exact (phase_aligned_window_continuation_iff_outer_inflow
      hcenter ht hu hphase hband).2.mpr houter
  · intro hpred t u htN huN hphase hband
    have ht : T ≤ t := Nat.le_trans hN htN
    have hu : T ≤ u := Nat.le_trans hN huN
    have hwin : SameWindow (fun s => cell s (-1)) L t u :=
      (bandAgree_iff_col_minus_one_sameWindow hcenter ht hu hphase L).mp hband
    have hnext := hpred t u htN huN hphase hwin
    exact (phase_aligned_window_continuation_iff_outer_inflow
      hcenter ht hu hphase hband).2.mp hnext

/-- **Section 3 Proof-Mined Corollary 23b (`0 sorry`) — No Phase-Aligned Predictive Window on Column `-1`**:
    Under a hypothetical `P`-periodic center (`0 < P`), no positive window length `0 < L` can be
    phase-aligned predictive on column `-1` after any onset `N ≥ T`. -/
theorem no_phaseAlignedPredictiveWindow_under_center_period {T P N L : Nat}
    (hP : 0 < P) (hL : 0 < L)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hN : T ≤ N) :
    ¬ PhaseAlignedPredictiveWindow (fun s => cell s (-1)) N P L := by
  intro hpred
  have hclosed := (bandClosed_iff_phaseAlignedPredictiveWindow hcenter hN).mpr hpred
  exact no_closed_band_under_center_period hP hL hcenter hN hclosed

/-- **Section 3 Proof-Mined Theorem 24 (`0 sorry`) — Unified Route G-1b / G-2 / G-3 / G-4 Reduction to `SubconeContinuationOrDiscrepancyWitness`**:
    Demonstrates that `SubconeContinuationOrDiscrepancyWitness T P` is a universal Section 3
    target: any witness from Route G-1b (`SubconeDiscrepancyWitness`), Route G-2 (`BandClosed`),
    Route G-3 (`PredictiveWindow` or `PhaseAlignedPredictiveWindow`), Route G-4 (`BoundaryObstruction`),
    or a right-neighbor subcone window match immediately produces `SubconeContinuationOrDiscrepancyWitness T P`. -/
theorem subcone_witness_of_any_section3_route {T P : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hRoute :
      (∃ L t u : Nat, T ≤ t ∧ t < u ∧ u ≤ L ∧ t % P = u % P ∧
        SameWindow (fun s => cell s 1) L t u) ∨
      (∃ W t u : Nat, SubconeDiscrepancyWitness T P W t u) ∨
      (∃ N W : Nat, T ≤ N ∧ 0 < W ∧ BandClosed N P W) ∨
      (∃ N L : Nat, PredictiveWindow (fun s => cell s (-1)) N L) ∨
      BoundaryObstruction T (phaseCenter T P) (fun k => cell (T + k) 1)) :
    SubconeContinuationOrDiscrepancyWitness T P := by
  rcases hRoute with
    ⟨L, t, u, ht, htu, huL, hphase, hwinRight⟩ |
    ⟨W, t, u, hSub⟩ |
    ⟨N, W, hN, hW, hClosed⟩ |
    ⟨N, L, hPred⟩ |
    hObs
  · left
    have hu : T ≤ u := by omega
    have hwinLeft := (right_neighbor_sameWindow_implies_bandAgree_and_left_sameWindow
      hcenter ht hu hphase hwinRight).2
    exact ⟨L, t, u, ht, htu, huL, hphase, hwinLeft⟩
  · right
    rcases hSub with ⟨ht, hu, htW, huW, hphase, hband, hne⟩
    have hcont := phase_aligned_window_continuation_iff_outer_inflow
      hcenter ht hu hphase hband
    refine ⟨W, t, u, ht, hu, htW, huW, hphase, hcont.1, ?_⟩
    intro heq
    exact hne (hcont.2.mp heq)
  · exfalso
    exact no_closed_band_under_center_period hP hW hcenter hN hClosed
  · exfalso
    obtain ⟨i, j, hi, hj, hw, hne⟩ := left_branches_under_center_period hP hcenter N L
    exact hne (hPred i j hi hj hw)
  · exfalso
    exact no_boundary_obstruction_of_compatible (periodic_origin_compatible hcenter) hObs

/-- Multi-step iterated interior shrinkage of an unaugmented block:
    after `k` steps without boundary inputs, a block of width `W + 2 * k` deterministically
    produces its central `W`-cell block `Rule30Block W`. -/
def shrunkInteriorSteps : (k : Nat) → {W : Nat} → Rule30Block (W + 2 * k) → Rule30Block W
  | 0, _W, B => B
  | k + 1, W, B =>
      have hWidth : W + 2 * (k + 1) = (W + 2 * k) + 2 := by omega
      shrunkInteriorSteps k (shrunkInteriorBlock (hWidth ▸ B))

/-- **Section 3 Proof-Mined Theorem 25 (`0 sorry`) — Consistency of Multi-Step Shrunk Interior Operator**:
    Verifies that `shrunkInteriorSteps 0 B = B`, `shrunkInteriorSteps 1 B = shrunkInteriorBlock B`,
    and `shrunkInteriorSteps 2 B = shrunkInteriorTwoSteps B`. -/
theorem shrunkInteriorSteps_zero_one_two {W : Nat}
    (B0 : Rule30Block W)
    (B1 : Rule30Block (W + 2))
    (B2 : Rule30Block (W + 4)) :
    shrunkInteriorSteps 0 B0 = B0 ∧
    shrunkInteriorSteps 1 B1 = shrunkInteriorBlock B1 ∧
    shrunkInteriorSteps 2 B2 = shrunkInteriorTwoSteps B2 := by
  refine ⟨rfl, rfl, rfl⟩

/-- **Section 3 Proof-Mined Lemma 26a (`0 sorry`, Constructive, `0 Classical.choice`) — Minimal Discrepancy Depth Extraction**:
    For any finite width `W`, either `BandAgree W t u` holds or there exists a smallest depth `d < W`
    where `BandAgree d t u` holds and `cell t (-(d + 1)) ≠ cell u (-(d + 1))` fails (proved by
    structural recursion on `W` using decidable `Bool` equality, eliminating `Classical.choice`). -/
theorem bandAgree_or_exists_minimal_discrepancy (t u : Nat) :
    ∀ (W : Nat), BandAgree W t u ∨
      (∃ d : Nat, d < W ∧ BandAgree d t u ∧
        cell t (-((d + 1 : Nat) : Int)) ≠ cell u (-((d + 1 : Nat) : Int)))
  | 0 => Or.inl (fun _ hd => by omega)
  | W + 1 => by
      rcases bandAgree_or_exists_minimal_discrepancy t u W with hW | ⟨d, hdW, hband, hne⟩
      · by_cases heq : cell t (-((W + 1 : Nat) : Int)) = cell u (-((W + 1 : Nat) : Int))
        · left
          intro d hd
          by_cases hdW : d < W
          · exact hW d hdW
          · have hdEq : d = W := by omega
            subst hdEq
            exact heq
        · exact Or.inr ⟨W, by omega, hW, heq⟩
      · exact Or.inr ⟨d, by omega, hband, hne⟩

theorem exists_minimal_discrepancy_of_not_bandAgree {t u : Nat} (W : Nat)
    (hnot : ¬ BandAgree W t u) :
    ∃ d : Nat, d < W ∧ BandAgree d t u ∧
      cell t (-((d + 1 : Nat) : Int)) ≠ cell u (-((d + 1 : Nat) : Int)) := by
  rcases bandAgree_or_exists_minimal_discrepancy t u W with hW | hdisc
  · exact False.elim (hnot hW)
  · exact hdisc

/-- **Section 3 Proof-Mined Theorem 26 (`0 sorry`) — Universal Subcone Collision Extraction for Every Phase-Aligned Pair**:
    Under a `P`-periodic center, for **every** pair of distinct phase-aligned times `T ≤ t < u`
    (`t % P = u % P`) that agree on a prefix of width `W` (`BandAgree W t u`), there exists an
    exact collision depth `d` satisfying `W ≤ d < u` such that:
    1. `BandCollision T P d t u` holds,
    2. `SameWindow (fun s => cell s (-1)) d t u` holds,
    3. `cell (t + d) (-1) ≠ cell (u + d) (-1)` holds, and
    4. `¬ SameWindow (fun s => cell s 1) (d + 1) t u` holds! -/
theorem every_phase_aligned_pair_yields_subcone_bandCollision {T P W t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t < u) (hphase : t % P = u % P)
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d < u ∧
      BandCollision T P d t u ∧
      SameWindow (fun s => cell s (-1)) d t u ∧
      cell (t + d) (-1) ≠ cell (u + d) (-1) ∧
      ¬ SameWindow (fun s => cell s 1) (d + 1) t u := by
  have hu : T ≤ u := by omega
  have hnot_u : ¬ BandAgree u t u :=
    (no_subcone_bandAgree_or_window_match_for_any_phase_aligned_pair hcenter ht htu hphase).1
  obtain ⟨d, hdu, hband_d, hne_d⟩ := exists_minimal_discrepancy_of_not_bandAgree u hnot_u
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  have hCol : BandCollision T P d t u := ⟨ht, hu, hphase, hband_d, hne_d⟩
  have hcont := phase_aligned_window_continuation_iff_outer_inflow
    hcenter ht hu hphase hband_d
  have hne_win : cell (t + d) (-1) ≠ cell (u + d) (-1) := fun heq =>
    hne_d (hcont.2.mp heq)
  have hnot_right : ¬ SameWindow (fun s => cell s 1) (d + 1) t u :=
    bandCollision_forces_not_right_neighbor_sameWindow hcenter (Nat.le_refl T) hCol
  exact ⟨d, hWd, hdu, hCol, hcont.1, hne_win, hnot_right⟩

/-- **Section 3 Proof-Mined Theorem 27 (`0 sorry`) — Explicit Horizon-Bounded Collision Theorem (`H = N + 2^W * P`)**:
    Unlike `collision_under_center_period` (which gives an existential `∃ t u` with no upper bound),
    combining `pigeonhole_phase_aligned_band_agreement` with `every_phase_aligned_pair_yields_subcone_bandCollision`
    proves that for EVERY onset `N ≥ T` and EVERY minimum width `W` under a `P`-periodic center (`0 < P`),
    there exist phase-aligned times `N ≤ t < u ≤ N + 2 ^ W * P` and an exact collision width `d`
    with `W ≤ d < u ≤ N + 2 ^ W * P` such that `BandCollision N P d t u` and
    `BoundedCollision N P d (N + 2 ^ W * P)` hold! -/
theorem explicit_horizon_bounded_collision_under_center_period {T P N W : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hN : T ≤ N) :
    ∃ d t u : Nat,
      W ≤ d ∧ d < u ∧
      N ≤ t ∧ t < u ∧ u ≤ N + 2 ^ W * P ∧
      BandCollision N P d t u ∧
      BoundedCollision N P d (N + 2 ^ W * P) := by
  obtain ⟨m, n, hmn, hn_bound, hphase, hbandW⟩ :=
    pigeonhole_phase_aligned_band_agreement N P W
  let t := N + m * P
  let u := N + n * P
  have htN : N ≤ t := by omega
  have htu : t < u := by
    dsimp [t, u]
    have hlt : m * P < n * P := Nat.mul_lt_mul_of_pos_right hmn hP
    omega
  have hu_bound : u ≤ N + 2 ^ W * P := by
    dsimp [u]
    have hle : n * P ≤ 2 ^ W * P := Nat.mul_le_mul_right P hn_bound
    omega
  have htT : T ≤ t := Nat.le_trans hN htN
  obtain ⟨d, hWd, hdu, hColT, _hwin, _hne_win, _hnot_right⟩ :=
    every_phase_aligned_pair_yields_subcone_bandCollision hcenter htT htu hphase hbandW
  have hColN : BandCollision N P d t u :=
    ⟨htN, by omega, hphase, hColT.2.2.2.1, hColT.2.2.2.2⟩
  refine ⟨d, t, u, hWd, hdu, htN, htu, hu_bound, hColN, ?_⟩
  exact ⟨t, u, by omega, hu_bound, hColN⟩

/-- Monotone bounded-collision envelope: asserts that there exists a collision width `d ≥ W`
    within horizon `H` (`BoundedCollision N P d H`). -/
def MonotoneBoundedCollision (N P W H : Nat) : Prop :=
  ∃ d : Nat, W ≤ d ∧ BoundedCollision N P d H

/-- **Section 3 Proof-Mined Lemma 28a (`0 sorry`) — Every `MonotoneBoundedCollision` Strictly Precedes `H`**:
    By `no_bounded_collision_at_horizon`, any `MonotoneBoundedCollision N P W H` forces `W < H`. -/
theorem monotoneBoundedCollision_lt_horizon {N P W H : Nat}
    (hMono : MonotoneBoundedCollision N P W H) :
    W < H := by
  rcases hMono with ⟨d, hWd, hBounded⟩
  apply Nat.lt_of_not_ge
  intro hHW
  have hHd : H ≤ d := Nat.le_trans hHW hWd
  exact no_bounded_collision_at_horizon hHd hBounded

/-- **Section 3 Proof-Mined Theorem 28 (`0 sorry`) — Canonical `BlockTreeDescentCertificate` from Bounded Collision Refinement**:
    Directly connects `Rule30FiniteBand.lean` (`BoundedCollision`) and `BlockTree_BoundaryClosure.lean`
    (`BlockTreeDescentCertificate`): any horizon-preserving collision refinement law `hRefine`
    induces a kernel-valid `BlockTreeDescentCertificate` with explicit state `(T, P, W, H)`,
    canonical initial state `(T, P, 1, T + 2 * P)` (seeded by Theorem 27 at `W = 1`), and
    strictly decreasing Lyapunov rank `rank (T, P, W, H) = H - W`. -/
def blockTreeDescentCertificate_of_bounded_collision_refinement
    (hRefine : ∀ T P : Nat, 0 < P →
      (∀ t, T ≤ t → cell (t + P) 0 = cell t 0) →
      ∀ W H, 0 < W → BoundedCollision T P W H →
        BoundedCollision T P (W + 1) H) :
    BlockTreeDescentCertificate where
  State := Nat × Nat × Nat × Nat
  Admissible := fun ⟨T, P, W, H⟩ =>
    0 < P ∧
    (∀ t, T ≤ t → cell (t + P) 0 = cell t 0) ∧
    0 < W ∧
    MonotoneBoundedCollision T P W H
  nextState := fun ⟨T, P, W, H⟩ => ⟨T, P, W + 1, H⟩
  rank := fun ⟨_T, _P, W, H⟩ => H - W
  initState := fun T P _hP _hPer => ⟨T, P, 1, T + 2 * P⟩
  init_admissible := by
    intro T P hP hPer
    refine ⟨hP, hPer, by omega, ?_⟩
    obtain ⟨d, _t, _u, h1d, _hdu, _ht, _htu, _hu_bound, _hCol, hBounded⟩ :=
      explicit_horizon_bounded_collision_under_center_period (T := T) (P := P) (N := T) (W := 1)
        hP hPer (Nat.le_refl T)
    refine ⟨d, h1d, ?_⟩
    simpa using hBounded
  step_preserves_admissible := by
    rintro ⟨T, P, W, H⟩ ⟨hP, hPer, hW, ⟨d, hWd, hBounded⟩⟩
    refine ⟨hP, hPer, by omega, ?_⟩
    by_cases hlt : W < d
    · exact ⟨d, by omega, hBounded⟩
    · have hdEq : d = W := by omega
      rw [hdEq] at hBounded
      exact ⟨W + 1, Nat.le_refl (W + 1), hRefine T P hP hPer W H hW hBounded⟩
  step_strictly_decreases_rank := by
    rintro ⟨T, P, W, H⟩ ⟨_hP, _hPer, _hW, hMono⟩
    have hlt : W < H := monotoneBoundedCollision_lt_horizon hMono
    dsimp
    omega

/-- **Section 3 Proof-Mined Corollary 28b (`0 sorry`) — Block-Tree Rank Descent Recovers `problem1_of_bounded_collision_refinement`**:
    Proves `Problem1` from `hRefine` by passing `blockTreeDescentCertificate_of_bounded_collision_refinement hRefine`
    into `problem1_of_block_tree_decreasing_rank`. -/
theorem problem1_via_block_tree_collision_refinement_certificate
    (hRefine : ∀ T P : Nat, 0 < P →
      (∀ t, T ≤ t → cell (t + P) 0 = cell t 0) →
      ∀ W H, 0 < W → BoundedCollision T P W H →
        BoundedCollision T P (W + 1) H) :
    Problem1 :=
  problem1_of_block_tree_decreasing_rank
    (blockTreeDescentCertificate_of_bounded_collision_refinement hRefine)

/-- Period-`≥ 3` specialized Block-Tree Decreasing-Rank Certificate (`GeneralPeriodBlockTreeCertificate`):
    Unlike `BlockTreeDescentCertificate` (which requires `initState` for all `0 < P`), this structure
    is scoped specifically to Section 3 (`3 ≤ P`), allowing Period 1 and Period 2 to be handled by
    Sections 1 and 2 while discharging `3 ≤ P` via strict rank descent in `Nat`. -/
structure GeneralPeriodBlockTreeCertificate where
  State : Type
  Admissible : State → Prop
  nextState : State → State
  rank : State → Nat
  initState : (T P : Nat) → 3 ≤ P → (∀ t, T ≤ t → center (t + P) = center t) → State
  init_admissible :
    ∀ T P (hP : 3 ≤ P) (hPer : ∀ t, T ≤ t → center (t + P) = center t),
      Admissible (initState T P hP hPer)
  step_preserves_admissible :
    ∀ s, Admissible s → Admissible (nextState s)
  step_strictly_decreases_rank :
    ∀ s, Admissible s → rank (nextState s) < rank s

/-- Bounded rank-descent eliminator for `GeneralPeriodBlockTreeCertificate` (`0 sorry`). -/
theorem no_admissible_state_below_rank_ge_three
    (cert : GeneralPeriodBlockTreeCertificate) :
    ∀ (n : Nat) (st : cert.State), cert.rank st ≤ n → ¬ cert.Admissible st
  | 0, st, hLe, hAdm => by
      have hLt := cert.step_strictly_decreases_rank st hAdm
      omega
  | n + 1, st, hLe, hAdm => by
      have hNextAdm := cert.step_preserves_admissible st hAdm
      have hNextLt := cert.step_strictly_decreases_rank st hAdm
      have hNextLe : cert.rank (cert.nextState st) ≤ n := by omega
      exact no_admissible_state_below_rank_ge_three cert n (cert.nextState st) hNextLe hNextAdm

/-- **Section 3 Proof-Mined Theorem 29a (`0 sorry`) — Soundness of `GeneralPeriodBlockTreeCertificate`**:
    Any `GeneralPeriodBlockTreeCertificate` refutes eventual periodicity of the center column
    for all periods `P ≥ 3`. -/
theorem center_not_eventually_period_ge_three_of_generalPeriodBlockTreeCertificate
    (cert : GeneralPeriodBlockTreeCertificate) :
    ∀ T P : Nat, 3 ≤ P → ¬ (∀ step : Nat, T ≤ step → center (step + P) = center step) := by
  intro T P hP hPer
  have hAdm := cert.init_admissible T P hP hPer
  exact no_admissible_state_below_rank_ge_three cert
    (cert.rank (cert.initState T P hP hPer)) (cert.initState T P hP hPer) (Nat.le_refl _) hAdm

/-- **Section 3 Proof-Mined Theorem 29b (`0 sorry`) — Two-Way Logical Equivalence Between `GeneralPeriodBlockTreeCertificate` and `SubconeContinuationOrDiscrepancyWitness`**:
    A `GeneralPeriodBlockTreeCertificate` exists (`Nonempty GeneralPeriodBlockTreeCertificate`)
    if and only if every `P ≥ 3` periodic center admits a `SubconeContinuationOrDiscrepancyWitness T P`. -/
theorem nonempty_generalPeriodBlockTreeCertificate_iff_subcone_witness :
    Nonempty GeneralPeriodBlockTreeCertificate ↔
      (∀ (T P : Nat), 3 ≤ P →
        (∀ step, T ≤ step → center (step + P) = center step) →
        SubconeContinuationOrDiscrepancyWitness T P) := by
  constructor
  · rintro ⟨cert⟩ T P hP hPer
    exfalso
    exact center_not_eventually_period_ge_three_of_generalPeriodBlockTreeCertificate
      cert T P hP hPer
  · intro hWitness
    refine ⟨{
      State := Unit
      Admissible := fun _ => False
      nextState := fun _ => ()
      rank := fun _ => 0
      initState := fun _ _ _ _ => ()
      init_admissible := fun T P hP hPer =>
        center_not_eventually_period_ge_three_of_subcone_witness hWitness T P hP hPer
      step_preserves_admissible := fun _ hFalse => hFalse
      step_strictly_decreases_rank := fun _ hFalse => False.elim hFalse
    }⟩

/-- **Section 3 Proof-Mined Theorem 29c (`0 sorry`) — Period-`≥ 3` Collision Refinement Induces `GeneralPeriodBlockTreeCertificate`**:
    Any horizon-preserving collision refinement law restricted to `3 ≤ P` constructs an explicit
    `GeneralPeriodBlockTreeCertificate` with Lyapunov rank `H - W` and canonical initial horizon `T + 2 * P`. -/
def generalPeriodBlockTreeCertificate_of_period_ge_three_refinement
    (hRefine3 : ∀ T P : Nat, 3 ≤ P →
      (∀ t, T ≤ t → cell (t + P) 0 = cell t 0) →
      ∀ W H, 0 < W → BoundedCollision T P W H →
        BoundedCollision T P (W + 1) H) :
    GeneralPeriodBlockTreeCertificate where
  State := Nat × Nat × Nat × Nat
  Admissible := fun ⟨T, P, W, H⟩ =>
    3 ≤ P ∧
    (∀ t, T ≤ t → cell (t + P) 0 = cell t 0) ∧
    0 < W ∧
    MonotoneBoundedCollision T P W H
  nextState := fun ⟨T, P, W, H⟩ => ⟨T, P, W + 1, H⟩
  rank := fun ⟨_T, _P, W, H⟩ => H - W
  initState := fun T P _hP _hPer => ⟨T, P, 1, T + 2 * P⟩
  init_admissible := by
    intro T P hP hPer
    have hP_pos : 0 < P := by omega
    refine ⟨hP, hPer, by omega, ?_⟩
    obtain ⟨d, _t, _u, h1d, _hdu, _ht, _htu, _hu_bound, _hCol, hBounded⟩ :=
      explicit_horizon_bounded_collision_under_center_period (T := T) (P := P) (N := T) (W := 1)
        hP_pos hPer (Nat.le_refl T)
    refine ⟨d, h1d, ?_⟩
    simpa using hBounded
  step_preserves_admissible := by
    rintro ⟨T, P, W, H⟩ ⟨hP, hPer, hW, ⟨d, hWd, hBounded⟩⟩
    refine ⟨hP, hPer, by omega, ?_⟩
    by_cases hlt : W < d
    · exact ⟨d, by omega, hBounded⟩
    · have hdEq : d = W := by omega
      rw [hdEq] at hBounded
      exact ⟨W + 1, Nat.le_refl (W + 1), hRefine3 T P hP hPer W H hW hBounded⟩
  step_strictly_decreases_rank := by
    rintro ⟨T, P, W, H⟩ ⟨_hP, _hPer, _hW, hMono⟩
    have hlt : W < H := monotoneBoundedCollision_lt_horizon hMono
    dsimp
    omega

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1c. Right `1`-Shielded Left-Cone Sub-Diagonal Invariants (`0 sorryAx`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Section 3 Proof-Mined Lemma 30a (`0 sorry`) — Exact 1st Left Sub-Diagonal Invariant (`cell (t + 1) (-t) = true`)**:
    Because the left light-cone edge `cell t (-t) = true` (`cell_left_edge`) `1`-shields its right
    neighbor while the exterior cell `cell t (-t - 1) = false` (`cell_eq_false_of_lt`), the entire
    first interior left sub-diagonal is identically `true` for all `t : Nat`! -/
theorem cell_first_left_subdiag (t : Nat) :
    cell (t + 1) (-(t : Int)) = true := by
  have hleft : cell t (-(t : Int) - 1) = false :=
    cell_eq_false_of_lt t (-(t : Int) - 1) (by omega)
  have hmid : cell t (-(t : Int)) = true :=
    cell_left_edge t
  change rule (cell t (-(t : Int) - 1)) (cell t (-(t : Int))) (cell t (-(t : Int) + 1)) = true
  rw [hleft, hmid]
  cases cell t (-(t : Int) + 1) <;> rfl

/-- **Section 3 Proof-Mined Lemma 30b (`0 sorry`) — Exact 2nd Left Sub-Diagonal Invariant (`cell (t + 2) (-t) = false`)**:
    At step `t + 1` and column `-t`, the left neighbor is the left light-cone edge
    `cell (t + 1) (-(t + 1)) = true` and the center cell is the first left sub-diagonal
    `cell (t + 1) (-t) = true` (which `1`-shields its right neighbor). Since `rule true true r = false`,
    the entire second interior left sub-diagonal is identically `false` for all `t : Nat`! -/
theorem cell_second_left_subdiag (t : Nat) :
    cell (t + 2) (-(t : Int)) = false := by
  have hidx : -(t : Int) - 1 = -((t + 1 : Nat) : Int) := by omega
  have hleft : cell (t + 1) (-(t : Int) - 1) = true := by
    rw [hidx]
    exact cell_left_edge (t + 1)
  have hmid : cell (t + 1) (-(t : Int)) = true :=
    cell_first_left_subdiag t
  change rule (cell (t + 1) (-(t : Int) - 1)) (cell (t + 1) (-(t : Int)))
    (cell (t + 1) (-(t : Int) + 1)) = false
  rw [hleft, hmid]
  cases cell (t + 1) (-(t : Int) + 1) <;> rfl

/-- **Section 3 Proof-Mined Theorem 30c (`0 sorry`) — Periodic Reconstruction Preserves 1st & 2nd Sub-Diagonals**:
    Under a `P`-periodic center (`hcenter`), `reconstruct (phaseCenter T P) (fun j => cell (T + j) 1)`
    is forced to equal `true` along the 1st sub-diagonal `(d = T + k, step = k + 1)` and `false`
    along the 2nd sub-diagonal `(d = T + k, step = k + 2)` for all `k : Nat`. -/
theorem periodic_reconstruct_first_and_second_subdiag {T P : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) (k : Nat) :
    reconstruct (phaseCenter T P) (fun j => cell (T + j) 1) (T + k) (k + 1) = true ∧
    reconstruct (phaseCenter T P) (fun j => cell (T + j) 1) (T + k) (k + 2) = false := by
  constructor
  · rw [periodic_reconstruct_eq_cell hcenter]
    have hid : T + (k + 1) = (T + k) + 1 := by omega
    rw [hid]
    exact cell_first_left_subdiag (T + k)
  · rw [periodic_reconstruct_eq_cell hcenter]
    have hid : T + (k + 2) = (T + k) + 2 := by omega
    rw [hid]
    exact cell_second_left_subdiag (T + k)

/-- **Section 3 Proof-Mined Theorem 30d (`0 sorry`, Constructive) — Sharpened `(u - 1)` Subcone Non-Agreement via 1-Shielding**:
    For ANY two times `t, u` with `t + 1 < u` (which holds automatically for any distinct
    phase-aligned pair `t < u` with `t % P = u % P` when `P ≥ 2`), `BandAgree (u - 1) t u` is
    **unconditionally false** (`¬ BandAgree (u - 1) t u`), because at depth `d = u - 2 < u - 1`
    (`-(d + 1) = -(u - 1)`), `cell t (-(u - 1)) = false` (exterior) while `cell u (-(u - 1)) = true`
    (1st left sub-diagonal `cell_first_left_subdiag (u - 1)`)! -/
theorem not_bandAgree_pred_of_lt_pred {t u : Nat} (htu : t + 1 < u) :
    ¬ BandAgree (u - 1) t u := by
  intro hband
  have hd : u - 2 < u - 1 := by omega
  have heq := hband (u - 2) hd
  have hidx : -((u - 2 + 1 : Nat) : Int) = -((u - 1 : Nat) : Int) := by omega
  rw [hidx] at heq
  have hf : cell t (-((u - 1 : Nat) : Int)) = false :=
    cell_eq_false_of_lt t (-((u - 1 : Nat) : Int)) (by omega)
  have ht : cell u (-((u - 1 : Nat) : Int)) = true := by
    have hu_eq : u = (u - 1) + 1 := by omega
    have hsub := cell_first_left_subdiag (u - 1)
    rw [← hu_eq] at hsub
    exact hsub
  rw [hf, ht] at heq
  contradiction

/-- **Section 3 Proof-Mined Corollary 30e (`0 sorry`, Constructive) — Sharpened Collision Depth Bound `d < u - 1` for `P ≥ 2`**:
    For any phase-aligned pair `T ≤ t < u` (`t % P = u % P`) under a `P`-periodic center with `2 ≤ P`,
    any shared prefix `BandAgree W t u` forces an exact `BandCollision T P d t u` at a strictly
    sharper depth `W ≤ d < u - 1` (improving `d < u` to `d + 1 < u` without `not_adjacent`)! -/
theorem sharpened_subcone_bandCollision_of_period_ge_two {T P W t u : Nat}
    (hP2 : 2 ≤ P)
    (ht : T ≤ t) (htu : t < u) (hphase : t % P = u % P)
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d + 1 < u ∧ BandCollision T P d t u := by
  have hu : T ≤ u := by omega
  have htu2 : t + 1 < u := by
    have hdiv1 := Nat.div_add_mod u P
    have hdiv2 := Nat.div_add_mod t P
    by_cases hq : u / P ≤ t / P
    · have : P * (u / P) ≤ P * (t / P) := Nat.mul_le_mul_left P hq
      omega
    · have hq_gt : t / P + 1 ≤ u / P := by omega
      have hmul : P * (t / P + 1) ≤ P * (u / P) := Nat.mul_le_mul_left P hq_gt
      have hdist := Nat.mul_add P (t / P) 1
      omega
  have hnot : ¬ BandAgree (u - 1) t u := not_bandAgree_pred_of_lt_pred htu2
  obtain ⟨d, hd_lt, hband_d, hne_d⟩ := exists_minimal_discrepancy_of_not_bandAgree (u - 1) hnot
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  exact ⟨d, hWd, by omega, ⟨ht, hu, hphase, hband_d, hne_d⟩⟩

/-- **Section 3 Proof-Mined Theorem 30f (`0 sorry`) — Exact 3rd Left Sub-Diagonal Alternation Law**:
    Because the 1st left sub-diagonal is `true` and the 2nd left sub-diagonal is `false` (unshielded!),
    `rule true false r = !r` forces the 3rd left sub-diagonal `cell (t + 3) (-t)` to **invert at every
    step**: `cell ((t + 1) + 3) (-(t + 1)) = !(cell (t + 3) (-t))` for all `t : Nat`! -/
theorem cell_third_left_subdiag_neg_step (t : Nat) :
    cell ((t + 1) + 3) (-((t + 1 : Nat) : Int)) = !(cell (t + 3) (-(t : Int))) := by
  have hid_time : (t + 1) + 3 = (t + 3) + 1 := by omega
  rw [hid_time]
  have hidx_left : -((t + 1 : Nat) : Int) - 1 = -((t + 2 : Nat) : Int) := by omega
  have hidx_right : -((t + 1 : Nat) : Int) + 1 = -(t : Int) := by omega
  have hleft : cell (t + 3) (-((t + 1 : Nat) : Int) - 1) = true := by
    rw [hidx_left]
    have ht3 : t + 3 = (t + 2) + 1 := by omega
    rw [ht3]
    exact cell_first_left_subdiag (t + 2)
  have hmid : cell (t + 3) (-((t + 1 : Nat) : Int)) = false := by
    have ht3 : t + 3 = (t + 1) + 2 := by omega
    rw [ht3]
    exact cell_second_left_subdiag (t + 1)
  change rule (cell (t + 3) (-((t + 1 : Nat) : Int) - 1))
    (cell (t + 3) (-((t + 1 : Nat) : Int)))
    (cell (t + 3) (-((t + 1 : Nat) : Int) + 1)) = !(cell (t + 3) (-(t : Int)))
  rw [hleft, hmid, hidx_right]
  cases cell (t + 3) (-(t : Int)) <;> rfl

/-- **Section 3 Proof-Mined Corollary 30g (`0 sorry`) — Period-2 Invariance of the 3rd Left Sub-Diagonal**:
    Applying `cell_third_left_subdiag_neg_step` twice shows that the 3rd left sub-diagonal is
    strictly 2-periodic along the light cone:
    `cell ((t + 2) + 3) (-(t + 2)) = cell (t + 3) (-t)` for all `t : Nat`. -/
theorem cell_third_left_subdiag_step_two (t : Nat) :
    cell ((t + 2) + 3) (-((t + 2 : Nat) : Int)) = cell (t + 3) (-(t : Int)) := by
  have h1 := cell_third_left_subdiag_neg_step (t + 1)
  have h2 := cell_third_left_subdiag_neg_step t
  have hid : (t + 1) + 1 = t + 2 := by omega
  rw [hid] at h1
  rw [h1, h2, Bool.not_not]

/-- **Section 3 Proof-Mined Lemma 31a (`0 sorry`) — Base Case of 3rd Left Sub-Diagonal (`cell 3 0 = true`)**:
    At `t = 0`, `cell 2 (-1) = true` (1st sub-diagonal at `1`) and `cell 2 0 = false` (2nd sub-diagonal at `0`),
     wait: let's check `cell 2 1`! At `t = 1`, `cell 1 0 = true`, `cell 1 1 = true`, `cell 1 2 = false`,
    so `cell 2 1 = rule true true false = false`, and `cell 3 0 = rule true false false = true`. -/
theorem cell_three_zero_eq_true :
    cell 3 0 = true := by
  have h2_m1 : cell 2 (-1) = true := cell_first_left_subdiag 1
  have h2_0 : cell 2 0 = false := cell_second_left_subdiag 0
  have h1_0 : cell 1 0 = true := cell_first_left_subdiag 0
  have h0_0 : cell 0 0 = true := cell_left_edge 0
  have h0_1 : cell 0 1 = false := by
    unfold cell
    rfl
  have h0_2 : cell 0 2 = false := by
    unfold cell
    rfl
  have h1_1 : cell 1 1 = true := by
    change rule (cell 0 0) (cell 0 1) (cell 0 2) = true
    rw [h0_0, h0_1, h0_2]
    rfl
  have h0_3 : cell 0 3 = false := by
    unfold cell
    rfl
  have h1_2 : cell 1 2 = false := by
    change rule (cell 0 1) (cell 0 2) (cell 0 3) = false
    rw [h0_1, h0_2, h0_3]
    rfl
  have h2_1 : cell 2 1 = false := by
    change rule (cell 1 0) (cell 1 1) (cell 1 2) = false
    rw [h1_0, h1_1, h1_2]
    rfl
  change rule (cell 2 (-1)) (cell 2 0) (cell 2 1) = true
  rw [h2_m1, h2_0, h2_1]
  rfl

/-- **Section 3 Proof-Mined Theorem 31b (`0 sorry`) — Closed-Form 3rd Left Sub-Diagonal (`decide (t % 2 = 0)`)**:
    For all `t : Nat`, `cell (t + 3) (-t) = decide (t % 2 = 0)`. -/
theorem cell_third_left_subdiag_closed_form :
    ∀ (t : Nat), cell (t + 3) (-(t : Int)) = decide (t % 2 = 0)
  | 0 => by
      simpa using cell_three_zero_eq_true
  | t + 1 => by
      rw [cell_third_left_subdiag_neg_step t, cell_third_left_subdiag_closed_form t]
      by_cases h : t % 2 = 0
      · have h1 : (t + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h1 : (t + 1) % 2 = 0 := by omega
        simp [h, h1]

/-- **Section 3 Proof-Mined Theorem 31c (`0 sorry`) — Universal 4th Left Sub-Diagonal `1`-Shielding Wall (`cell (t + 4) (-t) = true`)**:
    Remarkably, the 4th left sub-diagonal is **identically `true` for ALL `t : Nat`**:
    - when `t` is even, the 3rd sub-diagonal `cell (t + 3) (-t) = true` `1`-shields its right neighbor
      while the 2nd sub-diagonal left neighbor is `false`, giving `rule false true r = true`;
    - when `t = s + 1` is odd (`s` even), the 2nd and 3rd sub-diagonals are `false` while the
      right neighbor is the even 4th sub-diagonal `cell (s + 4) (-s) = true`, giving
      `rule false false true = true`! -/
theorem cell_fourth_left_subdiag_true (t : Nat) :
    cell (t + 4) (-(t : Int)) = true := by
  by_cases hEven : t % 2 = 0
  · have hid : t + 4 = (t + 3) + 1 := by omega
    rw [hid]
    have hidx_left : -(t : Int) - 1 = -((t + 1 : Nat) : Int) := by omega
    have hleft : cell (t + 3) (-(t : Int) - 1) = false := by
      rw [hidx_left]
      have ht3 : t + 3 = (t + 1) + 2 := by omega
      rw [ht3]
      exact cell_second_left_subdiag (t + 1)
    have hmid : cell (t + 3) (-(t : Int)) = true := by
      rw [cell_third_left_subdiag_closed_form t]
      simp [hEven]
    change rule (cell (t + 3) (-(t : Int) - 1)) (cell (t + 3) (-(t : Int)))
      (cell (t + 3) (-(t : Int) + 1)) = true
    rw [hleft, hmid]
    cases cell (t + 3) (-(t : Int) + 1) <;> rfl
  · cases t with
    | zero => contradiction
    | succ s =>
        have hsEven : s % 2 = 0 := by omega
        have hs4 : cell (s + 4) (-(s : Int)) = true := by
          have hid : s + 4 = (s + 3) + 1 := by omega
          rw [hid]
          have hidx_left : -(s : Int) - 1 = -((s + 1 : Nat) : Int) := by omega
          have hleft : cell (s + 3) (-(s : Int) - 1) = false := by
            rw [hidx_left]
            have hs3 : s + 3 = (s + 1) + 2 := by omega
            rw [hs3]
            exact cell_second_left_subdiag (s + 1)
          have hmid : cell (s + 3) (-(s : Int)) = true := by
            rw [cell_third_left_subdiag_closed_form s]
            simp [hsEven]
          change rule (cell (s + 3) (-(s : Int) - 1)) (cell (s + 3) (-(s : Int)))
            (cell (s + 3) (-(s : Int) + 1)) = true
          rw [hleft, hmid]
          cases cell (s + 3) (-(s : Int) + 1) <;> rfl
        have hid : (s + 1) + 4 = (s + 4) + 1 := by omega
        rw [hid]
        have hidx_left : -((s + 1 : Nat) : Int) - 1 = -((s + 2 : Nat) : Int) := by omega
        have hidx_right : -((s + 1 : Nat) : Int) + 1 = -(s : Int) := by omega
        have hleft : cell (s + 4) (-((s + 1 : Nat) : Int) - 1) = false := by
          rw [hidx_left]
          have hs4_eq : s + 4 = (s + 2) + 2 := by omega
          rw [hs4_eq]
          exact cell_second_left_subdiag (s + 2)
        have hmid : cell (s + 4) (-((s + 1 : Nat) : Int)) = false := by
          have hs4_eq : s + 4 = (s + 1) + 3 := by omega
          rw [hs4_eq, cell_third_left_subdiag_closed_form (s + 1)]
          simp [hEven]
        change rule (cell (s + 4) (-((s + 1 : Nat) : Int) - 1))
          (cell (s + 4) (-((s + 1 : Nat) : Int)))
          (cell (s + 4) (-((s + 1 : Nat) : Int) + 1)) = true
        rw [hleft, hmid, hidx_right, hs4]
        rfl

/-- **Section 3 Proof-Mined Theorem 31d (`0 sorry`) — Closed-Form 5th Left Sub-Diagonal (`decide (t % 2 = 0)`)**:
    Because the 4th left sub-diagonal `cell (t + 4) (-t) = true` is a universal `1`-shielding wall,
    the 5th left sub-diagonal `cell (t + 5) (-t)` is completely shielded from its right neighbor
    and equals `!(cell (t + 4) (-(t + 1))) = decide (t % 2 = 0)` for all `t : Nat`! -/
theorem cell_fifth_left_subdiag_closed_form (t : Nat) :
    cell (t + 5) (-(t : Int)) = decide (t % 2 = 0) := by
  have hid : t + 5 = (t + 4) + 1 := by omega
  rw [hid]
  have hidx_left : -(t : Int) - 1 = -((t + 1 : Nat) : Int) := by omega
  have hleft : cell (t + 4) (-(t : Int) - 1) = decide ((t + 1) % 2 = 0) := by
    rw [hidx_left]
    have ht4 : t + 4 = (t + 1) + 3 := by omega
    rw [ht4]
    exact cell_third_left_subdiag_closed_form (t + 1)
  have hmid : cell (t + 4) (-(t : Int)) = true :=
    cell_fourth_left_subdiag_true t
  change rule (cell (t + 4) (-(t : Int) - 1)) (cell (t + 4) (-(t : Int)))
    (cell (t + 4) (-(t : Int) + 1)) = decide (t % 2 = 0)
  rw [hleft, hmid]
  by_cases hEven : t % 2 = 0
  · have h1 : (t + 1) % 2 = 1 := by omega
    simp [hEven, h1]
    cases cell (t + 4) (-(t : Int) + 1) <;> rfl
  · have h1 : (t + 1) % 2 = 0 := by omega
    simp [hEven, h1]
    cases cell (t + 4) (-(t : Int) + 1) <;> rfl

/-- **Section 3 Proof-Mined Theorem 31e (`0 sorry`) — Closed-Form 6th Left Sub-Diagonal (`decide (t % 2 = 1)`)**:
    For all `t : Nat`, `cell (t + 6) (-t) = decide (t % 2 = 1)`:
    - when `t` is even, the 5th sub-diagonal `cell (t + 5) (-t) = true` `1`-shields its right neighbor
      while the 4th sub-diagonal left neighbor is `true`, giving `rule true true r = false`;
    - when `t = s + 1` is odd (`s` even), the 4th sub-diagonal left neighbor is `true`, the 5th
      sub-diagonal center cell is `false`, and the even 6th sub-diagonal right neighbor is `false`,
      giving `rule true false false = true`! -/
theorem cell_sixth_left_subdiag_closed_form (t : Nat) :
    cell (t + 6) (-(t : Int)) = decide (t % 2 = 1) := by
  by_cases hEven : t % 2 = 0
  · have hNotOdd : ¬ (t % 2 = 1) := by omega
    have hid : t + 6 = (t + 5) + 1 := by omega
    rw [hid]
    have hidx_left : -(t : Int) - 1 = -((t + 1 : Nat) : Int) := by omega
    have hleft : cell (t + 5) (-(t : Int) - 1) = true := by
      rw [hidx_left]
      have ht5 : t + 5 = (t + 1) + 4 := by omega
      rw [ht5]
      exact cell_fourth_left_subdiag_true (t + 1)
    have hmid : cell (t + 5) (-(t : Int)) = true := by
      rw [cell_fifth_left_subdiag_closed_form t]
      simp [hEven]
    change rule (cell (t + 5) (-(t : Int) - 1)) (cell (t + 5) (-(t : Int)))
      (cell (t + 5) (-(t : Int) + 1)) = decide (t % 2 = 1)
    rw [hleft, hmid]
    simp [hNotOdd]
    cases cell (t + 5) (-(t : Int) + 1) <;> rfl
  · cases t with
    | zero => contradiction
    | succ s =>
        have hsEven : s % 2 = 0 := by omega
        have hsOdd : (s + 1) % 2 = 1 := by omega
        have hs6 : cell (s + 6) (-(s : Int)) = false := by
          have hid : s + 6 = (s + 5) + 1 := by omega
          rw [hid]
          have hidx_left : -(s : Int) - 1 = -((s + 1 : Nat) : Int) := by omega
          have hleft : cell (s + 5) (-(s : Int) - 1) = true := by
            rw [hidx_left]
            have hs5 : s + 5 = (s + 1) + 4 := by omega
            rw [hs5]
            exact cell_fourth_left_subdiag_true (s + 1)
          have hmid : cell (s + 5) (-(s : Int)) = true := by
            rw [cell_fifth_left_subdiag_closed_form s]
            simp [hsEven]
          change rule (cell (s + 5) (-(s : Int) - 1)) (cell (s + 5) (-(s : Int)))
            (cell (s + 5) (-(s : Int) + 1)) = false
          rw [hleft, hmid]
          cases cell (s + 5) (-(s : Int) + 1) <;> rfl
        have hid : (s + 1) + 6 = (s + 6) + 1 := by omega
        rw [hid]
        have hidx_left : -((s + 1 : Nat) : Int) - 1 = -((s + 2 : Nat) : Int) := by omega
        have hidx_right : -((s + 1 : Nat) : Int) + 1 = -(s : Int) := by omega
        have hleft : cell (s + 6) (-((s + 1 : Nat) : Int) - 1) = true := by
          rw [hidx_left]
          have hs6_eq : s + 6 = (s + 2) + 4 := by omega
          rw [hs6_eq]
          exact cell_fourth_left_subdiag_true (s + 2)
        have hmid : cell (s + 6) (-((s + 1 : Nat) : Int)) = false := by
          have hs6_eq : s + 6 = (s + 1) + 5 := by omega
          rw [hs6_eq, cell_fifth_left_subdiag_closed_form (s + 1)]
          simp [hEven]
        change rule (cell (s + 6) (-((s + 1 : Nat) : Int) - 1))
          (cell (s + 6) (-((s + 1 : Nat) : Int)))
          (cell (s + 6) (-((s + 1 : Nat) : Int) + 1)) = decide ((s + 1) % 2 = 1)
        rw [hleft, hmid, hidx_right, hs6]
        simp [hsOdd]
        rfl

/-- **Section 3 Proof-Mined Theorem 31f (`0 sorry`, Constructive) — Deep `(u - 4)` Subcone Non-Agreement via the 4th Sub-Diagonal Shielding Wall**:
    Because the 4th left sub-diagonal is identically `true` (`cell_fourth_left_subdiag_true`),
    for ANY two times `t, u` with `t + 4 < u`, `BandAgree (u - 4) t u` is **unconditionally false**
    (`¬ BandAgree (u - 4) t u`), because at depth `d = u - 5 < u - 4` (`-(d + 1) = -(u - 4)`),
    `cell t (-(u - 4)) = false` (outside `t`'s light cone) while `cell u (-(u - 4)) = true`! -/
theorem not_bandAgree_sub_four_of_lt_sub_four {t u : Nat} (htu : t + 4 < u) :
    ¬ BandAgree (u - 4) t u := by
  intro hband
  have hd : u - 5 < u - 4 := by omega
  have heq := hband (u - 5) hd
  have hidx : -((u - 5 + 1 : Nat) : Int) = -((u - 4 : Nat) : Int) := by omega
  rw [hidx] at heq
  have hf : cell t (-((u - 4 : Nat) : Int)) = false :=
    cell_eq_false_of_lt t (-((u - 4 : Nat) : Int)) (by omega)
  have ht : cell u (-((u - 4 : Nat) : Int)) = true := by
    have hu_eq : u = (u - 4) + 4 := by omega
    have hsub := cell_fourth_left_subdiag_true (u - 4)
    rw [← hu_eq] at hsub
    exact hsub
  rw [hf, ht] at heq
  contradiction

/-- **Section 3 Proof-Mined Theorem 31g (`0 sorry`) — Universal 7th Left Sub-Diagonal Zero Law (`cell (t + 7) (-t) = false` for `t > 0`)**:
    For every positive depth `0 < t`:
    - when `t` is odd, the 6th sub-diagonal `cell (t + 6) (-t) = true` `1`-shields its right neighbor
      while the 5th sub-diagonal left neighbor `cell ((t + 1) + 5) (-(t + 1)) = true`, giving
      `rule true true r = false`;
    - when `t = s + 1` is positive even (`s` odd), the 5th sub-diagonal left neighbor is `false`,
      the 6th sub-diagonal center cell is `false`, and the odd 7th sub-diagonal right neighbor at `s`
      is `false`, giving `rule false false false = false`! -/
theorem cell_seventh_left_subdiag_false_of_pos (t : Nat) (ht : 0 < t) :
    cell (t + 7) (-(t : Int)) = false := by
  by_cases hOdd : t % 2 = 1
  · have hEvenSucc : (t + 1) % 2 = 0 := by omega
    have hid : t + 7 = (t + 6) + 1 := by omega
    rw [hid]
    have hidx_left : -(t : Int) - 1 = -((t + 1 : Nat) : Int) := by omega
    have hleft : cell (t + 6) (-(t : Int) - 1) = true := by
      rw [hidx_left]
      have ht6 : t + 6 = (t + 1) + 5 := by omega
      rw [ht6, cell_fifth_left_subdiag_closed_form (t + 1)]
      simp [hEvenSucc]
    have hmid : cell (t + 6) (-(t : Int)) = true := by
      rw [cell_sixth_left_subdiag_closed_form t]
      simp [hOdd]
    change rule (cell (t + 6) (-(t : Int) - 1)) (cell (t + 6) (-(t : Int)))
      (cell (t + 6) (-(t : Int) + 1)) = false
    rw [hleft, hmid]
    cases cell (t + 6) (-(t : Int) + 1) <;> rfl
  · cases t with
    | zero => omega
    | succ s =>
        have hsOdd : s % 2 = 1 := by omega
        have hsEvenSucc : (s + 1) % 2 = 0 := by omega
        have hsNotEven : ¬ (s % 2 = 0) := by omega
        have hs1NotOdd : ¬ ((s + 1) % 2 = 1) := by omega
        have hs7 : cell (s + 7) (-(s : Int)) = false := by
          have hid : s + 7 = (s + 6) + 1 := by omega
          rw [hid]
          have hidx_left : -(s : Int) - 1 = -((s + 1 : Nat) : Int) := by omega
          have hleft : cell (s + 6) (-(s : Int) - 1) = true := by
            rw [hidx_left]
            have hs6 : s + 6 = (s + 1) + 5 := by omega
            rw [hs6, cell_fifth_left_subdiag_closed_form (s + 1)]
            simp [hsEvenSucc]
          have hmid : cell (s + 6) (-(s : Int)) = true := by
            rw [cell_sixth_left_subdiag_closed_form s]
            simp [hsOdd]
          change rule (cell (s + 6) (-(s : Int) - 1)) (cell (s + 6) (-(s : Int)))
            (cell (s + 6) (-(s : Int) + 1)) = false
          rw [hleft, hmid]
          cases cell (s + 6) (-(s : Int) + 1) <;> rfl
        have hid : (s + 1) + 7 = (s + 7) + 1 := by omega
        rw [hid]
        have hidx_left : -((s + 1 : Nat) : Int) - 1 = -((s + 2 : Nat) : Int) := by omega
        have hidx_right : -((s + 1 : Nat) : Int) + 1 = -(s : Int) := by omega
        have hleft : cell (s + 7) (-((s + 1 : Nat) : Int) - 1) = false := by
          rw [hidx_left]
          have hs7_eq : s + 7 = (s + 2) + 5 := by omega
          rw [hs7_eq, cell_fifth_left_subdiag_closed_form (s + 2)]
          simp [hsNotEven]
        have hmid : cell (s + 7) (-((s + 1 : Nat) : Int)) = false := by
          have hs7_eq : s + 7 = (s + 1) + 6 := by omega
          rw [hs7_eq, cell_sixth_left_subdiag_closed_form (s + 1)]
          simp [hs1NotOdd]
        change rule (cell (s + 7) (-((s + 1 : Nat) : Int) - 1))
          (cell (s + 7) (-((s + 1 : Nat) : Int)))
          (cell (s + 7) (-((s + 1 : Nat) : Int) + 1)) = false
        rw [hleft, hmid, hidx_right, hs7]
        rfl

/-- **Section 3 Proof-Mined Corollary 31h (`0 sorry`, Constructive) — Deep Collision Extraction Below `u - 4`**:
    Whenever `T ≤ t < u`, `t + 4 < u`, `t % P = u % P`, and `BandAgree W t u` hold, there exists
    an exact `BandCollision T P d t u` at depth `W ≤ d < u - 4` (`d + 4 < u`) without invoking
    `not_adjacent`. -/
theorem sharpened_subcone_bandCollision_of_lt_sub_four {T P W t u : Nat}
    (ht : T ≤ t) (htu4 : t + 4 < u) (hphase : t % P = u % P)
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d + 4 < u ∧ BandCollision T P d t u := by
  have hu : T ≤ u := by omega
  have hnot : ¬ BandAgree (u - 4) t u := not_bandAgree_sub_four_of_lt_sub_four htu4
  obtain ⟨d, hd_lt, hband_d, hne_d⟩ := exists_minimal_discrepancy_of_not_bandAgree (u - 4) hnot
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  exact ⟨d, hWd, by omega, ⟨ht, hu, hphase, hband_d, hne_d⟩⟩

/-- **Section 3 Proof-Mined Theorem 31i (`0 sorry`) — Exact 8th Left Sub-Diagonal 2-Adic XOR Recurrence**:
    Because `cell ((t + 1) + 7) (-(t + 1)) = false` (`cell_seventh_left_subdiag_false_of_pos`, since `0 < t + 1`)
    and `cell ((t + 2) + 6) (-(t + 2)) = decide ((t + 2) % 2 = 1) = decide (t % 2 = 1)`
    (`cell_sixth_left_subdiag_closed_form`), the 8th left sub-diagonal satisfies the exact linear
    $\mathbb{F}_2$ recurrence:
    `cell ((t + 1) + 8) (-(t + 1)) = xor (decide (t % 2 = 1)) (cell (t + 8) (-t))` for ALL `t : Nat`! -/
theorem cell_eighth_left_subdiag_step_xor (t : Nat) :
    cell ((t + 1) + 8) (-((t + 1 : Nat) : Int)) =
      xor (decide (t % 2 = 1)) (cell (t + 8) (-(t : Int))) := by
  have hid : (t + 1) + 8 = (t + 8) + 1 := by omega
  rw [hid]
  have hidx_left : -((t + 1 : Nat) : Int) - 1 = -((t + 2 : Nat) : Int) := by omega
  have hidx_right : -((t + 1 : Nat) : Int) + 1 = -(t : Int) := by omega
  have hleft : cell (t + 8) (-((t + 1 : Nat) : Int) - 1) = decide (t % 2 = 1) := by
    rw [hidx_left]
    have ht8 : t + 8 = (t + 2) + 6 := by omega
    rw [ht8, cell_sixth_left_subdiag_closed_form (t + 2)]
    have hmod : (t + 2) % 2 = t % 2 := by omega
    rw [hmod]
  have hmid : cell (t + 8) (-((t + 1 : Nat) : Int)) = false := by
    have ht8 : t + 8 = (t + 1) + 7 := by omega
    rw [ht8]
    exact cell_seventh_left_subdiag_false_of_pos (t + 1) (by omega)
  change rule (cell (t + 8) (-((t + 1 : Nat) : Int) - 1))
    (cell (t + 8) (-((t + 1 : Nat) : Int)))
    (cell (t + 8) (-((t + 1 : Nat) : Int) + 1)) =
    xor (decide (t % 2 = 1)) (cell (t + 8) (-(t : Int)))
  rw [hleft, hmid, hidx_right]
  cases decide (t % 2 = 1) <;> cases cell (t + 8) (-(t : Int)) <;> rfl

/-- **Section 3 Proof-Mined Corollary 31j (`0 sorry`) — Period-4 Invariance of the 8th Left Sub-Diagonal**:
    Iterating `cell_eighth_left_subdiag_step_xor` four times (`t ↦ t + 4`) XORs `cell (t + 8) (-t)`
    with two `true`s and two `false`s, proving that the 8th left sub-diagonal is strictly 4-periodic
    along the light cone: `cell ((t + 4) + 8) (-(t + 4)) = cell (t + 8) (-t)` for all `t : Nat`! -/
theorem cell_eighth_left_subdiag_step_four (t : Nat) :
    cell ((t + 4) + 8) (-((t + 4 : Nat) : Int)) = cell (t + 8) (-(t : Int)) := by
  have h4 := cell_eighth_left_subdiag_step_xor (t + 3)
  have h3 := cell_eighth_left_subdiag_step_xor (t + 2)
  have h2 := cell_eighth_left_subdiag_step_xor (t + 1)
  have h1 := cell_eighth_left_subdiag_step_xor t
  have hid4 : (t + 3) + 1 = t + 4 := by omega
  have hid3 : (t + 2) + 1 = t + 3 := by omega
  have hid2 : (t + 1) + 1 = t + 2 := by omega
  rw [hid4] at h4
  rw [hid3] at h3
  rw [hid2] at h2
  rw [h4, h3, h2, h1]
  by_cases hOdd : t % 2 = 1
  · have hmod1 : (t + 1) % 2 = 0 := by omega
    have hmod2 : (t + 2) % 2 = 1 := by omega
    have hmod3 : (t + 3) % 2 = 0 := by omega
    simp [hOdd, hmod1, hmod2, hmod3]
  · have hmod0 : t % 2 = 0 := by omega
    have hmod1 : (t + 1) % 2 = 1 := by omega
    have hmod2 : (t + 2) % 2 = 0 := by omega
    have hmod3 : (t + 3) % 2 = 1 := by omega
    simp [hmod0, hmod1, hmod2, hmod3]

/-- **Section 3 Proof-Mined Theorem 31k (`0 sorry`) — Exact Half-Period Anti-Periodicity (`t ↦ t + 2`) of the 8th Left Sub-Diagonal**:
    Because any two consecutive steps `t` and `t + 1` have opposite parity (`t % 2 = 1` vs `(t + 1) % 2 = 1`),
    stepping by `2` along the 8th left sub-diagonal ALWAYS inverts the cell value:
    `cell ((t + 2) + 8) (-(t + 2)) = !(cell (t + 8) (-t))` for all `t : Nat`! -/
theorem cell_eighth_left_subdiag_step_two_neg (t : Nat) :
    cell ((t + 2) + 8) (-((t + 2 : Nat) : Int)) = !(cell (t + 8) (-(t : Int))) := by
  have h2 := cell_eighth_left_subdiag_step_xor (t + 1)
  have h1 := cell_eighth_left_subdiag_step_xor t
  have hid2 : (t + 1) + 1 = t + 2 := by omega
  rw [hid2] at h2
  rw [h2, h1]
  by_cases hOdd : t % 2 = 1
  · have hmod1 : (t + 1) % 2 = 0 := by omega
    simp [hOdd, hmod1]
  · have hmod0 : t % 2 = 0 := by omega
    have hmod1 : (t + 1) % 2 = 1 := by omega
    simp [hmod0, hmod1]

/-- **Section 3 Proof-Mined Theorem 31l (`0 sorry`) — Exact Modulo-4 Closed Form of the 8th Left Sub-Diagonal**:
    For all `t : Nat`, `cell (t + 8) (-t) = xor (decide (t % 4 = 2 ∨ t % 4 = 3)) (cell 8 0)`. -/
theorem cell_eighth_left_subdiag_closed_form_mod_four :
    ∀ (t : Nat),
      cell (t + 8) (-(t : Int)) = xor (decide (t % 4 = 2 ∨ t % 4 = 3)) (cell 8 0)
  | 0 => by simp
  | t + 1 => by
      rw [cell_eighth_left_subdiag_step_xor t, cell_eighth_left_subdiag_closed_form_mod_four t]
      by_cases hm0 : t % 4 = 0
      · have h0 : t % 2 = 0 := by omega
        have h1 : (t + 1) % 4 = 1 := by omega
        cases cell 8 0 <;> simp [hm0, h0, h1]
      · by_cases hm1 : t % 4 = 1
        · have h0 : t % 2 = 1 := by omega
          have h1 : (t + 1) % 4 = 2 := by omega
          cases cell 8 0 <;> simp [hm1, h0, h1]
        · by_cases hm2 : t % 4 = 2
          · have h0 : t % 2 = 0 := by omega
            have h1 : (t + 1) % 4 = 3 := by omega
            cases cell 8 0 <;> simp [hm2, h0, h1]
          · have hm3 : t % 4 = 3 := by omega
            have h0 : t % 2 = 1 := by omega
            have h1 : (t + 1) % 4 = 0 := by omega
            cases cell 8 0 <;> simp [hm3, h0, h1]

/-- **Section 3 Proof-Mined Theorem 31m (`0 sorry`) — Odd-Period (`P % 2 = 1`) Inversion on the 3rd, 5th, and 6th Left Sub-Diagonals**:
    For any odd period `P` (`P % 2 = 1`) and any `t : Nat`, shifting by `P` steps along the
    3rd, 5th, and 6th left sub-diagonals strictly inverts the cell values:
    - `cell ((t + P) + 3) (-(t + P)) = !(cell (t + 3) (-t))`
    - `cell ((t + P) + 5) (-(t + P)) = !(cell (t + 5) (-t))`
    - `cell ((t + P) + 6) (-(t + P)) = !(cell (t + 6) (-t))` -/
theorem cell_third_fifth_sixth_subdiag_odd_period_inversion (t P : Nat) (hOddP : P % 2 = 1) :
    cell ((t + P) + 3) (-((t + P : Nat) : Int)) = !(cell (t + 3) (-(t : Int))) ∧
    cell ((t + P) + 5) (-((t + P : Nat) : Int)) = !(cell (t + 5) (-(t : Int))) ∧
    cell ((t + P) + 6) (-((t + P : Nat) : Int)) = !(cell (t + 6) (-(t : Int))) := by
  rw [cell_third_left_subdiag_closed_form (t + P), cell_third_left_subdiag_closed_form t,
      cell_fifth_left_subdiag_closed_form (t + P), cell_fifth_left_subdiag_closed_form t,
      cell_sixth_left_subdiag_closed_form (t + P), cell_sixth_left_subdiag_closed_form t]
  by_cases ht : t % 2 = 0
  · have htp : (t + P) % 2 = 1 := by omega
    simp [ht, htp]
  · have ht1 : t % 2 = 1 := by omega
    have htp : (t + P) % 2 = 0 := by omega
    simp [ht1, htp]

/-- **Section 3 Proof-Mined Theorem 31n (`0 sorry`) — Singly-Even Period (`P % 4 = 2`) Inversion on the 8th Left Sub-Diagonal**:
    While a singly-even period `P` (`P % 4 = 2`) preserves parity (`P % 2 = 0`) and therefore
    leaves the 3rd, 5th, and 6th sub-diagonals invariant, shifting by `P` steps along the
    8th left sub-diagonal ALWAYS inverts the cell value:
    `cell ((t + P) + 8) (-(t + P)) = !(cell (t + 8) (-t))`. -/
theorem cell_eighth_subdiag_mod_four_two_period_inversion (t P : Nat) (hMod4P : P % 4 = 2) :
    cell ((t + P) + 8) (-((t + P : Nat) : Int)) = !(cell (t + 8) (-(t : Int))) := by
  rw [cell_eighth_left_subdiag_closed_form_mod_four (t + P),
      cell_eighth_left_subdiag_closed_form_mod_four t]
  by_cases hm0 : t % 4 = 0
  · have htp : (t + P) % 4 = 2 := by omega
    cases cell 8 0 <;> simp [hm0, htp]
  · by_cases hm1 : t % 4 = 1
    · have htp : (t + P) % 4 = 3 := by omega
      cases cell 8 0 <;> simp [hm1, htp]
    · by_cases hm2 : t % 4 = 2
      · have htp : (t + P) % 4 = 0 := by omega
        cases cell 8 0 <;> simp [hm2, htp]
      · have hm3 : t % 4 = 3 := by omega
        have htp : (t + P) % 4 = 1 := by omega
        cases cell 8 0 <;> simp [hm3, htp]

/-- **Section 3 Proof-Mined Theorem 31o (`0 sorry`, Constructive) — Universal `(u - 4)` Subcone Non-Agreement for ALL `t < u` with `8 ≤ u`**:
    Combining the 1st, 2nd, 4th, 5th, 6th, and 7th left sub-diagonal closed-form invariants removes
    the gap `t + 4 < u` from `not_bandAgree_sub_four_of_lt_sub_four`: for **ANY** `t < u` with `8 ≤ u`
    (including `u - t ∈ {1, 2, 3, 4}`, such as single-period shifts `u = t + P` for `P = 3` or `P = 4`),
    `¬ BandAgree (u - 4) t u` holds unconditionally:
    - `u - t ≥ 5`: disagrees at depth `-(u - 4)` (outside `t`'s cone vs 4th sub-diagonal `true` for `u`);
    - `u - t = 4`: disagrees at depth `-(u - 5)` when `(u - 5)` is odd (1st vs 5th sub-diagonal) or at
      depth `-(u - 6)` when `(u - 5)` is even (2nd vs 6th sub-diagonal);
    - `u - t = 3`: disagrees at depth `-(u - 7)` (4th sub-diagonal `true` for `t` vs 7th sub-diagonal `false` for `u`);
    - `u - t = 2`: disagrees at depth `-(u - 4)` (2nd sub-diagonal `false` for `t` vs 4th sub-diagonal `true` for `u`);
    - `u - t = 1`: disagrees at depth `-(u - 5)` when `(u - 5)` is odd (4th vs 5th sub-diagonal) or at
      depth `-(u - 6)` when `(u - 5)` is even (5th vs 6th sub-diagonal). -/
theorem not_bandAgree_sub_four_of_lt_of_ge_eight {t u : Nat} (htu : t < u) (hu8 : 8 ≤ u) :
    ¬ BandAgree (u - 4) t u := by
  by_cases hgt4 : t + 4 < u
  · exact not_bandAgree_sub_four_of_lt_sub_four hgt4
  · intro hband
    by_cases hd4 : u - t = 4
    · by_cases hOdd5 : (u - 5) % 2 = 1
      · have hNotEven5 : ¬ ((u - 5) % 2 = 0) := by omega
        have heq := hband (u - 6) (by omega)
        have hidx : -((u - 6 + 1 : Nat) : Int) = -((u - 5 : Nat) : Int) := by omega
        rw [hidx] at heq
        have ht_val : cell t (-((u - 5 : Nat) : Int)) = true := by
          have ht_eq : t = (u - 5) + 1 := by omega
          rw [ht_eq]
          exact cell_first_left_subdiag (u - 5)
        have hu_val : cell u (-((u - 5 : Nat) : Int)) = false := by
          have hu_eq : u = (u - 5) + 5 := by omega
          have hsub := cell_fifth_left_subdiag_closed_form (u - 5)
          rw [← hu_eq] at hsub
          rw [hsub]
          simp [hNotEven5]
        rw [ht_val, hu_val] at heq
        contradiction
      · have hOdd6 : (u - 6) % 2 = 1 := by omega
        have heq := hband (u - 7) (by omega)
        have hidx : -((u - 7 + 1 : Nat) : Int) = -((u - 6 : Nat) : Int) := by omega
        rw [hidx] at heq
        have ht_val : cell t (-((u - 6 : Nat) : Int)) = false := by
          have ht_eq : t = (u - 6) + 2 := by omega
          rw [ht_eq]
          exact cell_second_left_subdiag (u - 6)
        have hu_val : cell u (-((u - 6 : Nat) : Int)) = true := by
          have hu_eq : u = (u - 6) + 6 := by omega
          have hsub := cell_sixth_left_subdiag_closed_form (u - 6)
          rw [← hu_eq] at hsub
          rw [hsub]
          simp [hOdd6]
        rw [ht_val, hu_val] at heq
        contradiction
    · by_cases hd3 : u - t = 3
      · have heq := hband (u - 8) (by omega)
        have hidx : -((u - 8 + 1 : Nat) : Int) = -((u - 7 : Nat) : Int) := by omega
        rw [hidx] at heq
        have ht_val : cell t (-((u - 7 : Nat) : Int)) = true := by
          have ht_eq : t = (u - 7) + 4 := by omega
          rw [ht_eq]
          exact cell_fourth_left_subdiag_true (u - 7)
        have hu_val : cell u (-((u - 7 : Nat) : Int)) = false := by
          have hu_eq : u = (u - 7) + 7 := by omega
          have hsub := cell_seventh_left_subdiag_false_of_pos (u - 7) (by omega)
          rw [← hu_eq] at hsub
          exact hsub
        rw [ht_val, hu_val] at heq
        contradiction
      · by_cases hd2 : u - t = 2
        · have heq := hband (u - 5) (by omega)
          have hidx : -((u - 5 + 1 : Nat) : Int) = -((u - 4 : Nat) : Int) := by omega
          rw [hidx] at heq
          have ht_val : cell t (-((u - 4 : Nat) : Int)) = false := by
            have ht_eq : t = (u - 4) + 2 := by omega
            rw [ht_eq]
            exact cell_second_left_subdiag (u - 4)
          have hu_val : cell u (-((u - 4 : Nat) : Int)) = true := by
            have hu_eq : u = (u - 4) + 4 := by omega
            have hsub := cell_fourth_left_subdiag_true (u - 4)
            rw [← hu_eq] at hsub
            exact hsub
          rw [ht_val, hu_val] at heq
          contradiction
        · have hd1 : u - t = 1 := by omega
          by_cases hOdd5 : (u - 5) % 2 = 1
          · have hNotEven5 : ¬ ((u - 5) % 2 = 0) := by omega
            have heq := hband (u - 6) (by omega)
            have hidx : -((u - 6 + 1 : Nat) : Int) = -((u - 5 : Nat) : Int) := by omega
            rw [hidx] at heq
            have ht_val : cell t (-((u - 5 : Nat) : Int)) = true := by
              have ht_eq : t = (u - 5) + 4 := by omega
              rw [ht_eq]
              exact cell_fourth_left_subdiag_true (u - 5)
            have hu_val : cell u (-((u - 5 : Nat) : Int)) = false := by
              have hu_eq : u = (u - 5) + 5 := by omega
              have hsub := cell_fifth_left_subdiag_closed_form (u - 5)
              rw [← hu_eq] at hsub
              rw [hsub]
              simp [hNotEven5]
            rw [ht_val, hu_val] at heq
            contradiction
          · have hOdd6 : (u - 6) % 2 = 1 := by omega
            have hNotEven6 : ¬ ((u - 6) % 2 = 0) := by omega
            have heq := hband (u - 7) (by omega)
            have hidx : -((u - 7 + 1 : Nat) : Int) = -((u - 6 : Nat) : Int) := by omega
            rw [hidx] at heq
            have ht_val : cell t (-((u - 6 : Nat) : Int)) = false := by
              have ht_eq : t = (u - 6) + 5 := by omega
              rw [ht_eq, cell_fifth_left_subdiag_closed_form (u - 6)]
              simp [hNotEven6]
            have hu_val : cell u (-((u - 6 : Nat) : Int)) = true := by
              have hu_eq : u = (u - 6) + 6 := by omega
              have hsub := cell_sixth_left_subdiag_closed_form (u - 6)
              rw [← hu_eq] at hsub
              rw [hsub]
              simp [hOdd6]
            rw [ht_val, hu_val] at heq
            contradiction

/-- **Section 3 Proof-Mined Corollary 31p (`0 sorry`, Constructive) — Universal `(u - 4)` Subcone Collision Extraction for All `t < u` with `8 ≤ u`**:
    For ANY phase-aligned pair `T ≤ t < u` with `8 ≤ u`, `t % P = u % P`, and `BandAgree W t u`,
    there exists an exact `BandCollision T P d t u` at depth `W ≤ d < u - 4` (`d + 4 < u`) with
    zero restriction on the period gap `u - t`! -/
theorem universal_sharpened_subcone_bandCollision_of_ge_eight {T P W t u : Nat}
    (ht : T ≤ t) (htu : t < u) (hu8 : 8 ≤ u) (hphase : t % P = u % P)
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d + 4 < u ∧ BandCollision T P d t u := by
  have hu : T ≤ u := by omega
  have hnot : ¬ BandAgree (u - 4) t u := not_bandAgree_sub_four_of_lt_of_ge_eight htu hu8
  obtain ⟨d, hd_lt, hband_d, hne_d⟩ := exists_minimal_discrepancy_of_not_bandAgree (u - 4) hnot
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  exact ⟨d, hWd, by omega, ⟨ht, hu, hphase, hband_d, hne_d⟩⟩

/-- **Section 3 Proof-Mined Lemma 31q (`0 sorry`) — Exact Origin Initial Values at `t = 7` and `t = 8`**:
    At the center column `x = 0`, `cell 7 0 = false` and `cell 8 0 = true`. -/
theorem cell_seven_zero_and_eight_zero :
    cell 7 0 = false ∧ cell 8 0 = true := by
  decide

/-- **Section 3 Proof-Mined Theorem 31r (`0 sorry`) — Unconditional 7th Left Sub-Diagonal Zero Wall (`∀ t : Nat`)**:
    Combining `cell_seven_zero_and_eight_zero` (`t = 0`) with `cell_seventh_left_subdiag_false_of_pos` (`t > 0`),
    the 7th left sub-diagonal is identically `false` for ALL `t : Nat`:
    `∀ t : Nat, cell (t + 7) (-t) = false`. -/
theorem cell_seventh_left_subdiag_false (t : Nat) :
    cell (t + 7) (-(t : Int)) = false := by
  cases t with
  | zero => exact cell_seven_zero_and_eight_zero.1
  | succ s => exact cell_seventh_left_subdiag_false_of_pos (s + 1) (by omega)

/-- **Section 3 Proof-Mined Theorem 31s (`0 sorry`) — Unconditional Closed Form of the 8th Left Sub-Diagonal (`∀ t : Nat`)**:
    Because `cell 8 0 = true`, the 8th left sub-diagonal has the exact parameter-free closed form
    `cell (t + 8) (-t) = decide (t % 4 = 0 ∨ t % 4 = 1)` for ALL `t : Nat`! -/
theorem cell_eighth_left_subdiag_closed_form (t : Nat) :
    cell (t + 8) (-(t : Int)) = decide (t % 4 = 0 ∨ t % 4 = 1) := by
  rw [cell_eighth_left_subdiag_closed_form_mod_four t, cell_seven_zero_and_eight_zero.2]
  by_cases hm0 : t % 4 = 0
  · simp [hm0]
  · by_cases hm1 : t % 4 = 1
    · simp [hm1]
    · by_cases hm2 : t % 4 = 2
      · simp [hm2]
      · have hm3 : t % 4 = 3 := by omega
        simp [hm3]

/-- **Section 3 Proof-Mined Theorem 31t (`0 sorry`) — Universal 9th Left Sub-Diagonal `1`-Shielding Wall (`cell (t + 9) (-t) = true`)**:
    Because the 7th left sub-diagonal is identically `false` (`cell_seventh_left_subdiag_false`)
    and `cell 9 0 = true`, every cell `cell ((s + 1) + 9) (-(s + 1))` on the 9th left sub-diagonal
    has left parent `cell ((s + 2) + 7) (-(s + 2)) = false` and right parent `cell (s + 9) (-s) = true`,
    and since `rule false q true = true` for all `q : Bool`, the entire 9th left sub-diagonal is
    identically `true` for ALL `t : Nat`! -/
theorem cell_ninth_left_subdiag_true :
    ∀ (t : Nat), cell (t + 9) (-(t : Int)) = true
  | 0 => by decide
  | s + 1 => by
      have ih := cell_ninth_left_subdiag_true s
      have hid : (s + 1) + 9 = (s + 9) + 1 := by omega
      rw [hid]
      have hidx_left : -((s + 1 : Nat) : Int) - 1 = -((s + 2 : Nat) : Int) := by omega
      have hidx_right : -((s + 1 : Nat) : Int) + 1 = -(s : Int) := by omega
      have hleft : cell (s + 9) (-((s + 1 : Nat) : Int) - 1) = false := by
        rw [hidx_left]
        have hs9 : s + 9 = (s + 2) + 7 := by omega
        rw [hs9]
        exact cell_seventh_left_subdiag_false (s + 2)
      change rule (cell (s + 9) (-((s + 1 : Nat) : Int) - 1))
        (cell (s + 9) (-((s + 1 : Nat) : Int)))
        (cell (s + 9) (-((s + 1 : Nat) : Int) + 1)) = true
      rw [hleft, hidx_right, ih]
      cases cell (s + 9) (-((s + 1 : Nat) : Int)) <;> rfl

/-- **Section 3 Proof-Mined Theorem 31u (`0 sorry`, Constructive) — Deep `(u - 9)` Subcone Non-Agreement via the 9th Sub-Diagonal Shielding Wall**:
    Because the 9th left sub-diagonal is identically `true` (`cell_ninth_left_subdiag_true`),
    for ANY `t, u : Nat` with `t + 9 < u`, `BandAgree (u - 9) t u` is **unconditionally false**
    (`¬ BandAgree (u - 9) t u`), and any `BandAgree W t u` with `T ≤ t` and `t % P = u % P` yields
    a `BandCollision T P d t u` at depth `W ≤ d < u - 9` (`d + 9 < u`)! -/
theorem not_bandAgree_sub_nine_of_lt_sub_nine {t u : Nat} (htu9 : t + 9 < u) :
    ¬ BandAgree (u - 9) t u := by
  intro hband
  have hd : u - 10 < u - 9 := by omega
  have heq := hband (u - 10) hd
  have hidx : -((u - 10 + 1 : Nat) : Int) = -((u - 9 : Nat) : Int) := by omega
  rw [hidx] at heq
  have hf : cell t (-((u - 9 : Nat) : Int)) = false :=
    cell_eq_false_of_lt t (-((u - 9 : Nat) : Int)) (by omega)
  have ht : cell u (-((u - 9 : Nat) : Int)) = true := by
    have hu_eq : u = (u - 9) + 9 := by omega
    have hsub := cell_ninth_left_subdiag_true (u - 9)
    rw [← hu_eq] at hsub
    exact hsub
  rw [hf, ht] at heq
  contradiction

/-- **Section 3 Proof-Mined Corollary 31v (`0 sorry`, Constructive) — Deep Collision Extraction Below `u - 9`**:
    Whenever `T ≤ t`, `t + 9 < u`, `t % P = u % P`, and `BandAgree W t u` hold, there exists an
    exact `BandCollision T P d t u` at depth `W ≤ d < u - 9` (`d + 9 < u`). -/
theorem sharpened_subcone_bandCollision_of_lt_sub_nine {T P W t u : Nat}
    (ht : T ≤ t) (htu9 : t + 9 < u) (hphase : t % P = u % P)
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d + 9 < u ∧ BandCollision T P d t u := by
  have hu : T ≤ u := by omega
  have hnot : ¬ BandAgree (u - 9) t u := not_bandAgree_sub_nine_of_lt_sub_nine htu9
  obtain ⟨d, hd_lt, hband_d, hne_d⟩ := exists_minimal_discrepancy_of_not_bandAgree (u - 9) hnot
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  exact ⟨d, hWd, by omega, ⟨ht, hu, hphase, hband_d, hne_d⟩⟩

/-- **Section 3 Proof-Mined Theorem 31w (`0 sorry`) — Exact Double-Negation Cancellation Between the 10th and 8th Left Sub-Diagonals**:
    Because the 9th left sub-diagonal is identically `true` (`cell_ninth_left_subdiag_true`),
    `cell ((s + 1) + 10) (-(s + 1))` is `1`-shielded from the right and equals `!(cell ((s + 2) + 8) (-(s + 2)))`.
    Combining this with half-period negation along the 8th sub-diagonal (`cell_eighth_left_subdiag_step_two_neg`)
    cancels both negations (`!!b = b`), proving `cell ((s + 1) + 10) (-(s + 1)) = cell (s + 8) (-s)` for all `s : Nat`! -/
theorem cell_tenth_left_subdiag_succ_eq_eighth (s : Nat) :
    cell ((s + 1) + 10) (-((s + 1 : Nat) : Int)) = cell (s + 8) (-(s : Int)) := by
  have hid : (s + 1) + 10 = (s + 10) + 1 := by omega
  rw [hid]
  have hidx_left : -((s + 1 : Nat) : Int) - 1 = -((s + 2 : Nat) : Int) := by omega
  have hmid : cell (s + 10) (-((s + 1 : Nat) : Int)) = true := by
    have hs10 : s + 10 = (s + 1) + 9 := by omega
    rw [hs10]
    exact cell_ninth_left_subdiag_true (s + 1)
  have hleft : cell (s + 10) (-((s + 1 : Nat) : Int) - 1) =
      !(cell (s + 8) (-(s : Int))) := by
    rw [hidx_left]
    have hs10 : s + 10 = (s + 2) + 8 := by omega
    rw [hs10]
    exact cell_eighth_left_subdiag_step_two_neg s
  change rule (cell (s + 10) (-((s + 1 : Nat) : Int) - 1))
    (cell (s + 10) (-((s + 1 : Nat) : Int)))
    (cell (s + 10) (-((s + 1 : Nat) : Int) + 1)) = cell (s + 8) (-(s : Int))
  rw [hleft, hmid]
  cases cell (s + 8) (-(s : Int)) <;> cases cell (s + 10) (-((s + 1 : Nat) : Int) + 1) <;> rfl

/-- **Section 3 Proof-Mined Corollary 31x (`0 sorry`) — Unconditional Closed Form of the 10th Left Sub-Diagonal (`∀ t : Nat`)**:
    For all `t : Nat`, `cell (t + 10) (-t) = decide (t % 4 = 1 ∨ t % 4 = 2)`. -/
theorem cell_tenth_left_subdiag_closed_form (t : Nat) :
    cell (t + 10) (-(t : Int)) = decide (t % 4 = 1 ∨ t % 4 = 2) := by
  cases t with
  | zero => decide
  | succ s =>
      rw [cell_tenth_left_subdiag_succ_eq_eighth s, cell_eighth_left_subdiag_closed_form s]
      by_cases hm0 : s % 4 = 0
      · have h1 : (s + 1) % 4 = 1 := by omega
        simp [hm0, h1]
      · by_cases hm1 : s % 4 = 1
        · have h1 : (s + 1) % 4 = 2 := by omega
          simp [hm1, h1]
        · by_cases hm2 : s % 4 = 2
          · have h1 : (s + 1) % 4 = 3 := by omega
            simp [hm2, h1]
          · have hm3 : s % 4 = 3 := by omega
            have h1 : (s + 1) % 4 = 0 := by omega
            simp [hm3, h1]

/-- **Section 3 Proof-Mined Theorem 31y (`0 sorry`) — Unconditional Closed Form of the 11th Left Sub-Diagonal (`∀ t : Nat`)**:
    Because the 9th left sub-diagonal is identically `true` (`cell_ninth_left_subdiag_true`), every cell
    `cell ((s + 1) + 11) (-(s + 1))` on the 11th left sub-diagonal has left parent `true` (`rule true q r = !(q || r)`):
    - when `(s + 1) % 4 ∈ {1, 2}`, its center parent on the 10th sub-diagonal is `true`, forcing `false`;
    - when `(s + 1) % 4 = 3` (`s % 4 = 2`), both its center parent on the 10th sub-diagonal and its right parent
      at `s` on the 11th sub-diagonal are `false`, forcing `true`;
    - when `(s + 1) % 4 = 0` (`s % 4 = 3`), its right parent at `s` on the 11th sub-diagonal is `true`, forcing `false`.
    Hence `cell (t + 11) (-t) = decide (t % 4 = 3)` for ALL `t : Nat`! -/
theorem cell_eleventh_left_subdiag_closed_form :
    ∀ (t : Nat), cell (t + 11) (-(t : Int)) = decide (t % 4 = 3)
  | 0 => by decide
  | s + 1 => by
      have ih := cell_eleventh_left_subdiag_closed_form s
      have hid : (s + 1) + 11 = (s + 11) + 1 := by omega
      rw [hid]
      have hidx_left : -((s + 1 : Nat) : Int) - 1 = -((s + 2 : Nat) : Int) := by omega
      have hidx_right : -((s + 1 : Nat) : Int) + 1 = -(s : Int) := by omega
      have hleft : cell (s + 11) (-((s + 1 : Nat) : Int) - 1) = true := by
        rw [hidx_left]
        have hs11 : s + 11 = (s + 2) + 9 := by omega
        rw [hs11]
        exact cell_ninth_left_subdiag_true (s + 2)
      have hmid : cell (s + 11) (-((s + 1 : Nat) : Int)) =
          decide ((s + 1) % 4 = 1 ∨ (s + 1) % 4 = 2) := by
        have hs11 : s + 11 = (s + 1) + 10 := by omega
        rw [hs11]
        exact cell_tenth_left_subdiag_closed_form (s + 1)
      change rule (cell (s + 11) (-((s + 1 : Nat) : Int) - 1))
        (cell (s + 11) (-((s + 1 : Nat) : Int)))
        (cell (s + 11) (-((s + 1 : Nat) : Int) + 1)) = decide ((s + 1) % 4 = 3)
      rw [hleft, hmid, hidx_right, ih]
      by_cases hm0 : s % 4 = 0
      · have h1 : (s + 1) % 4 = 1 := by omega
        simp [hm0, h1]
        rfl
      · by_cases hm1 : s % 4 = 1
        · have h1 : (s + 1) % 4 = 2 := by omega
          simp [hm1, h1]
          rfl
        · by_cases hm2 : s % 4 = 2
          · have h1 : (s + 1) % 4 = 3 := by omega
            simp [hm2, h1]
            rfl
          · have hm3 : s % 4 = 3 := by omega
            have h1 : (s + 1) % 4 = 0 := by omega
            simp [hm3, h1]
            rfl

/-- **Section 3 Proof-Mined Lemma 31z-a (`0 sorry`) — Synchronizing Reset Gate on the 12th Left Sub-Diagonal (`t % 4 = 3`)**:
    Whenever `s % 4 = 2` (so `(s + 1) % 4 = 3`), the 10th sub-diagonal left parent at `s + 2` is `false`
    and the 11th sub-diagonal center parent at `s + 1` is `true`. Because `rule false true r = true` is a
    synchronizing reset gate (independent of `r`), `cell ((s + 1) + 12) (-(s + 1)) = true` holds with
    ZERO induction and ZERO base-case evaluation! -/
theorem cell_twelfth_left_subdiag_mod_four_three (s : Nat) (hs : s % 4 = 2) :
    cell ((s + 1) + 12) (-((s + 1 : Nat) : Int)) = true := by
  have hid : (s + 1) + 12 = (s + 12) + 1 := by omega
  rw [hid]
  have hidx_left : -((s + 1 : Nat) : Int) - 1 = -((s + 2 : Nat) : Int) := by omega
  have hleft : cell (s + 12) (-((s + 1 : Nat) : Int) - 1) = false := by
    rw [hidx_left]
    have hs12 : s + 12 = (s + 2) + 10 := by omega
    rw [hs12, cell_tenth_left_subdiag_closed_form (s + 2)]
    have hmod : ¬ ((s + 2) % 4 = 1 ∨ (s + 2) % 4 = 2) := by omega
    simp [hmod]
  have hmid : cell (s + 12) (-((s + 1 : Nat) : Int)) = true := by
    have hs12 : s + 12 = (s + 1) + 11 := by omega
    rw [hs12, cell_eleventh_left_subdiag_closed_form (s + 1)]
    have hmod : (s + 1) % 4 = 3 := by omega
    simp [hmod]
  change rule (cell (s + 12) (-((s + 1 : Nat) : Int) - 1))
    (cell (s + 12) (-((s + 1 : Nat) : Int)))
    (cell (s + 12) (-((s + 1 : Nat) : Int) + 1)) = true
  rw [hleft, hmid]
  cases cell (s + 12) (-((s + 1 : Nat) : Int) + 1) <;> rfl

/-- **Section 3 Proof-Mined Theorem 31z (`0 sorry`, Induction-Free Synchronizing Proof) — Exact Closed Form of the 12th Left Sub-Diagonal (`3 ≤ t`)**:
    Propagating the synchronizing reset gate `cell_twelfth_left_subdiag_mod_four_three` across the
    four residue classes `t % 4 ∈ {3, 0, 1, 2}` proves `cell (t + 12) (-t) = decide (t % 4 ≠ 0)`
    for ALL `t ≥ 3` without induction! -/
theorem cell_twelfth_left_subdiag_closed_form_of_ge_three (t : Nat) (ht : 3 ≤ t) :
    cell (t + 12) (-(t : Int)) = decide (t % 4 ≠ 0) := by
  have hstep : ∀ (u : Nat), 0 < u →
      cell (u + 12) (-(u : Int)) =
        rule (decide ((u + 1) % 4 = 1 ∨ (u + 1) % 4 = 2))
             (decide (u % 4 = 3))
             (cell ((u - 1) + 12) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hid : u + 12 = ((u - 1) + 12) + 1 := by omega
    have hleft_eq : (u - 1) + 12 = (u + 1) + 10 := by omega
    have hmid_eq : (u - 1) + 12 = u + 11 := by omega
    have hidx_left : -(u : Int) - 1 = -((u + 1 : Nat) : Int) := by omega
    have hidx_right : -(u : Int) + 1 = -((u - 1 : Nat) : Int) := by omega
    rw [hid]
    change rule (cell ((u - 1) + 12) (-(u : Int) - 1))
      (cell ((u - 1) + 12) (-(u : Int)))
      (cell ((u - 1) + 12) (-(u : Int) + 1)) = _
    rw [hidx_left, hidx_right]
    have hL : cell ((u - 1) + 12) (-((u + 1 : Nat) : Int)) =
        decide ((u + 1) % 4 = 1 ∨ (u + 1) % 4 = 2) := by
      rw [hleft_eq]
      exact cell_tenth_left_subdiag_closed_form (u + 1)
    have hM : cell ((u - 1) + 12) (-(u : Int)) = decide (u % 4 = 3) := by
      rw [hmid_eq]
      exact cell_eleventh_left_subdiag_closed_form u
    rw [hL, hM]
  have hmod3 : ∀ (u : Nat), 0 < u → u % 4 = 3 → cell (u + 12) (-(u : Int)) = true := by
    intro u hu hm3
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 1 ∨ (u + 1) % 4 = 2) := by omega
    simp [hL, hm3]
    cases cell ((u - 1) + 12) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod0 : ∀ (u : Nat), 1 < u → u % 4 = 0 → cell (u + 12) (-(u : Int)) = false := by
    intro u hu hm0
    rw [hstep u (by omega)]
    have hR : cell ((u - 1) + 12) (-((u - 1 : Nat) : Int)) = true :=
      hmod3 (u - 1) (by omega) (by omega)
    have hL : (u + 1) % 4 = 1 := by omega
    have hM : ¬ (u % 4 = 3) := by omega
    rw [hR]
    simp [hL, hM]
    rfl
  have hmod1 : ∀ (u : Nat), 2 < u → u % 4 = 1 → cell (u + 12) (-(u : Int)) = true := by
    intro u hu hm1
    rw [hstep u (by omega)]
    have hR : cell ((u - 1) + 12) (-((u - 1 : Nat) : Int)) = false :=
      hmod0 (u - 1) (by omega) (by omega)
    have hL : (u + 1) % 4 = 2 := by omega
    have hM : ¬ (u % 4 = 3) := by omega
    rw [hR]
    simp [hL, hM]
    rfl
  by_cases hm3 : t % 4 = 3
  · rw [hmod3 t (by omega) hm3]
    simp [hm3]
  · by_cases hm0 : t % 4 = 0
    · rw [hmod0 t (by omega) hm0]
      simp [hm0]
    · by_cases hm1 : t % 4 = 1
      · rw [hmod1 t (by omega) hm1]
        simp [hm1]
      · have hm2 : t % 4 = 2 := by omega
        rw [hstep t (by omega)]
        have hR : cell ((t - 1) + 12) (-((t - 1 : Nat) : Int)) = true :=
          hmod1 (t - 1) (by omega) (by omega)
        have hL : ¬ ((t + 1) % 4 = 1 ∨ (t + 1) % 4 = 2) := by omega
        rw [hR]
        simp [hL, hm2]
        rfl

/-- **Section 3 Proof-Mined Theorem 31aa (`0 sorry`, Constructive) — Universal `(u - 9)` Subcone Non-Agreement for ALL `t < u` with `15 ≤ u`**:
    Combining the closed-form left sub-diagonal laws for `k = 2, 3, 5, 6, 7, 8, 9, 10, 11, 12` removes
    the gap `t + 9 < u` from `not_bandAgree_sub_nine_of_lt_sub_nine`: for **ANY** `t < u` with `15 ≤ u`
    (with zero restriction on the period gap `u - t`), `¬ BandAgree (u - 9) t u` holds unconditionally! -/
theorem not_bandAgree_sub_nine_of_lt_of_ge_fifteen {t u : Nat} (htu : t < u) (hu15 : 15 ≤ u) :
    ¬ BandAgree (u - 9) t u := by
  by_cases hgt9 : t + 9 < u
  · exact not_bandAgree_sub_nine_of_lt_sub_nine hgt9
  · intro hband
    by_cases hd9 : u - t = 9
    · by_cases hm12_2 : (u - 12) % 4 = 2
      · have hm11_3 : (u - 11) % 4 = 3 := by omega
        have heq := hband (u - 12) (by omega)
        have hidx : -((u - 12 + 1 : Nat) : Int) = -((u - 11 : Nat) : Int) := by omega
        rw [hidx] at heq
        have ht_val : cell t (-((u - 11 : Nat) : Int)) = false := by
          have ht_eq : t = (u - 11) + 2 := by omega
          rw [ht_eq]
          exact cell_second_left_subdiag (u - 11)
        have hu_val : cell u (-((u - 11 : Nat) : Int)) = true := by
          have hu_eq : u = (u - 11) + 11 := by omega
          have hsub := cell_eleventh_left_subdiag_closed_form (u - 11)
          rw [← hu_eq] at hsub
          rw [hsub]
          simp [hm11_3]
        rw [ht_val, hu_val] at heq
        contradiction
      · have heq := hband (u - 13) (by omega)
        have hidx : -((u - 13 + 1 : Nat) : Int) = -((u - 12 : Nat) : Int) := by omega
        rw [hidx] at heq
        have ht_eq : t = (u - 12) + 3 := by omega
        have hu_eq : u = (u - 12) + 12 := by omega
        have ht_sub := cell_third_left_subdiag_closed_form (u - 12)
        have hu_sub := cell_twelfth_left_subdiag_closed_form_of_ge_three (u - 12) (by omega)
        rw [← ht_eq] at ht_sub
        rw [← hu_eq] at hu_sub
        rw [ht_sub, hu_sub] at heq
        by_cases hm12_0 : (u - 12) % 4 = 0
        · have h0 : (u - 12) % 2 = 0 := by omega
          simp [hm12_0, h0] at heq
        · have hOdd : ¬ ((u - 12) % 2 = 0) := by omega
          simp [hm12_0, hOdd] at heq
    · by_cases hd8 : u - t = 8
      · by_cases hm11_1 : (u - 11) % 4 = 1
        · have hm10_2 : (u - 10) % 4 = 2 := by omega
          have heq := hband (u - 11) (by omega)
          have hidx : -((u - 11 + 1 : Nat) : Int) = -((u - 10 : Nat) : Int) := by omega
          rw [hidx] at heq
          have ht_val : cell t (-((u - 10 : Nat) : Int)) = false := by
            have ht_eq : t = (u - 10) + 2 := by omega
            rw [ht_eq]
            exact cell_second_left_subdiag (u - 10)
          have hu_val : cell u (-((u - 10 : Nat) : Int)) = true := by
            have hu_eq : u = (u - 10) + 10 := by omega
            have hsub := cell_tenth_left_subdiag_closed_form (u - 10)
            rw [← hu_eq] at hsub
            rw [hsub]
            simp [hm10_2]
          rw [ht_val, hu_val] at heq
          contradiction
        · have heq := hband (u - 12) (by omega)
          have hidx : -((u - 12 + 1 : Nat) : Int) = -((u - 11 : Nat) : Int) := by omega
          rw [hidx] at heq
          have ht_eq : t = (u - 11) + 3 := by omega
          have hu_eq : u = (u - 11) + 11 := by omega
          have ht_sub := cell_third_left_subdiag_closed_form (u - 11)
          have hu_sub := cell_eleventh_left_subdiag_closed_form (u - 11)
          rw [← ht_eq] at ht_sub
          rw [← hu_eq] at hu_sub
          rw [ht_sub, hu_sub] at heq
          by_cases hm11_3 : (u - 11) % 4 = 3
          · have hOdd : ¬ ((u - 11) % 2 = 0) := by omega
            simp [hm11_3, hOdd] at heq
          · have hEven : (u - 11) % 2 = 0 := by omega
            simp [hm11_3, hEven] at heq
      · by_cases hd7 : u - t = 7
        · have heq := hband (u - 10) (by omega)
          have hidx : -((u - 10 + 1 : Nat) : Int) = -((u - 9 : Nat) : Int) := by omega
          rw [hidx] at heq
          have ht_val : cell t (-((u - 9 : Nat) : Int)) = false := by
            have ht_eq : t = (u - 9) + 2 := by omega
            rw [ht_eq]
            exact cell_second_left_subdiag (u - 9)
          have hu_val : cell u (-((u - 9 : Nat) : Int)) = true := by
            have hu_eq : u = (u - 9) + 9 := by omega
            have hsub := cell_ninth_left_subdiag_true (u - 9)
            rw [← hu_eq] at hsub
            exact hsub
          rw [ht_val, hu_val] at heq
          contradiction
        · by_cases hd6 : u - t = 6
          · by_cases hm9_odd : (u - 9) % 2 = 1
            · have hNotEven : ¬ ((u - 9) % 2 = 0) := by omega
              have heq := hband (u - 10) (by omega)
              have hidx : -((u - 10 + 1 : Nat) : Int) = -((u - 9 : Nat) : Int) := by omega
              rw [hidx] at heq
              have ht_val : cell t (-((u - 9 : Nat) : Int)) = false := by
                have ht_eq : t = (u - 9) + 3 := by omega
                rw [ht_eq, cell_third_left_subdiag_closed_form (u - 9)]
                simp [hNotEven]
              have hu_val : cell u (-((u - 9 : Nat) : Int)) = true := by
                have hu_eq : u = (u - 9) + 9 := by omega
                have hsub := cell_ninth_left_subdiag_true (u - 9)
                rw [← hu_eq] at hsub
                exact hsub
              rw [ht_val, hu_val] at heq
              contradiction
            · have hm11_even : (u - 11) % 2 = 0 := by omega
              have hm11_not3 : ¬ ((u - 11) % 4 = 3) := by omega
              have heq := hband (u - 12) (by omega)
              have hidx : -((u - 12 + 1 : Nat) : Int) = -((u - 11 : Nat) : Int) := by omega
              rw [hidx] at heq
              have ht_val : cell t (-((u - 11 : Nat) : Int)) = true := by
                have ht_eq : t = (u - 11) + 5 := by omega
                rw [ht_eq, cell_fifth_left_subdiag_closed_form (u - 11)]
                simp [hm11_even]
              have hu_val : cell u (-((u - 11 : Nat) : Int)) = false := by
                have hu_eq : u = (u - 11) + 11 := by omega
                have hsub := cell_eleventh_left_subdiag_closed_form (u - 11)
                rw [← hu_eq] at hsub
                rw [hsub]
                simp [hm11_not3]
              rw [ht_val, hu_val] at heq
              contradiction
          · by_cases hd5 : u - t = 5
            · by_cases hm12_0 : (u - 12) % 4 = 0
              · have hm11_odd : (u - 11) % 2 = 1 := by omega
                have hm11_not3 : ¬ ((u - 11) % 4 = 3) := by omega
                have heq := hband (u - 12) (by omega)
                have hidx : -((u - 12 + 1 : Nat) : Int) = -((u - 11 : Nat) : Int) := by omega
                rw [hidx] at heq
                have ht_val : cell t (-((u - 11 : Nat) : Int)) = true := by
                  have ht_eq : t = (u - 11) + 6 := by omega
                  rw [ht_eq, cell_sixth_left_subdiag_closed_form (u - 11)]
                  simp [hm11_odd]
                have hu_val : cell u (-((u - 11 : Nat) : Int)) = false := by
                  have hu_eq : u = (u - 11) + 11 := by omega
                  have hsub := cell_eleventh_left_subdiag_closed_form (u - 11)
                  rw [← hu_eq] at hsub
                  rw [hsub]
                  simp [hm11_not3]
                rw [ht_val, hu_val] at heq
                contradiction
              · have heq := hband (u - 13) (by omega)
                have hidx : -((u - 13 + 1 : Nat) : Int) = -((u - 12 : Nat) : Int) := by omega
                rw [hidx] at heq
                have ht_val : cell t (-((u - 12 : Nat) : Int)) = false := by
                  have ht_eq : t = (u - 12) + 7 := by omega
                  rw [ht_eq]
                  exact cell_seventh_left_subdiag_false (u - 12)
                have hu_val : cell u (-((u - 12 : Nat) : Int)) = true := by
                  have hu_eq : u = (u - 12) + 12 := by omega
                  have hsub := cell_twelfth_left_subdiag_closed_form_of_ge_three (u - 12) (by omega)
                  rw [← hu_eq] at hsub
                  rw [hsub]
                  simp [hm12_0]
                rw [ht_val, hu_val] at heq
                contradiction
            · by_cases hd4 : u - t = 4
              · by_cases hm9_odd : (u - 9) % 2 = 1
                · have hNotEven : ¬ ((u - 9) % 2 = 0) := by omega
                  have heq := hband (u - 10) (by omega)
                  have hidx : -((u - 10 + 1 : Nat) : Int) = -((u - 9 : Nat) : Int) := by omega
                  rw [hidx] at heq
                  have ht_val : cell t (-((u - 9 : Nat) : Int)) = false := by
                    have ht_eq : t = (u - 9) + 5 := by omega
                    rw [ht_eq, cell_fifth_left_subdiag_closed_form (u - 9)]
                    simp [hNotEven]
                  have hu_val : cell u (-((u - 9 : Nat) : Int)) = true := by
                    have hu_eq : u = (u - 9) + 9 := by omega
                    have hsub := cell_ninth_left_subdiag_true (u - 9)
                    rw [← hu_eq] at hsub
                    exact hsub
                  rw [ht_val, hu_val] at heq
                  contradiction
                · by_cases hm12_3 : (u - 12) % 4 = 3
                  · have hm12_not0 : (u - 12) % 4 ≠ 0 := by omega
                    have hm12_not01 : ¬ ((u - 12) % 4 = 0 ∨ (u - 12) % 4 = 1) := by omega
                    have heq := hband (u - 13) (by omega)
                    have hidx : -((u - 13 + 1 : Nat) : Int) = -((u - 12 : Nat) : Int) := by omega
                    rw [hidx] at heq
                    have ht_val : cell t (-((u - 12 : Nat) : Int)) = false := by
                      have ht_eq : t = (u - 12) + 8 := by omega
                      rw [ht_eq, cell_eighth_left_subdiag_closed_form (u - 12)]
                      simp [hm12_not01]
                    have hu_val : cell u (-((u - 12 : Nat) : Int)) = true := by
                      have hu_eq : u = (u - 12) + 12 := by omega
                      have hsub := cell_twelfth_left_subdiag_closed_form_of_ge_three (u - 12) (by omega)
                      rw [← hu_eq] at hsub
                      rw [hsub]
                      simp [hm12_not0]
                    rw [ht_val, hu_val] at heq
                    contradiction
                  · have hm10_odd : (u - 10) % 2 = 1 := by omega
                    have hm10_not12 : ¬ ((u - 10) % 4 = 1 ∨ (u - 10) % 4 = 2) := by omega
                    have heq := hband (u - 11) (by omega)
                    have hidx : -((u - 11 + 1 : Nat) : Int) = -((u - 10 : Nat) : Int) := by omega
                    rw [hidx] at heq
                    have ht_val : cell t (-((u - 10 : Nat) : Int)) = true := by
                      have ht_eq : t = (u - 10) + 6 := by omega
                      rw [ht_eq, cell_sixth_left_subdiag_closed_form (u - 10)]
                      simp [hm10_odd]
                    have hu_val : cell u (-((u - 10 : Nat) : Int)) = false := by
                      have hu_eq : u = (u - 10) + 10 := by omega
                      have hsub := cell_tenth_left_subdiag_closed_form (u - 10)
                      rw [← hu_eq] at hsub
                      rw [hsub]
                      simp [hm10_not12]
                    rw [ht_val, hu_val] at heq
                    contradiction
              · by_cases hd3 : u - t = 3
                · by_cases hm9_even : (u - 9) % 2 = 0
                  · have hNotOdd : ¬ ((u - 9) % 2 = 1) := by omega
                    have heq := hband (u - 10) (by omega)
                    have hidx : -((u - 10 + 1 : Nat) : Int) = -((u - 9 : Nat) : Int) := by omega
                    rw [hidx] at heq
                    have ht_val : cell t (-((u - 9 : Nat) : Int)) = false := by
                      have ht_eq : t = (u - 9) + 6 := by omega
                      rw [ht_eq, cell_sixth_left_subdiag_closed_form (u - 9)]
                      simp [hNotOdd]
                    have hu_val : cell u (-((u - 9 : Nat) : Int)) = true := by
                      have hu_eq : u = (u - 9) + 9 := by omega
                      have hsub := cell_ninth_left_subdiag_true (u - 9)
                      rw [← hu_eq] at hsub
                      exact hsub
                    rw [ht_val, hu_val] at heq
                    contradiction
                  · have heq := hband (u - 12) (by omega)
                    have hidx : -((u - 12 + 1 : Nat) : Int) = -((u - 11 : Nat) : Int) := by omega
                    rw [hidx] at heq
                    have ht_eq : t = (u - 11) + 8 := by omega
                    have hu_eq : u = (u - 11) + 11 := by omega
                    have ht_sub := cell_eighth_left_subdiag_closed_form (u - 11)
                    have hu_sub := cell_eleventh_left_subdiag_closed_form (u - 11)
                    rw [← ht_eq] at ht_sub
                    rw [← hu_eq] at hu_sub
                    rw [ht_sub, hu_sub] at heq
                    by_cases hm11_3 : (u - 11) % 4 = 3
                    · simp [hm11_3] at heq
                    · have hm11_1 : (u - 11) % 4 = 1 := by omega
                      simp [hm11_1] at heq
                · by_cases hd2 : u - t = 2
                  · have heq := hband (u - 10) (by omega)
                    have hidx : -((u - 10 + 1 : Nat) : Int) = -((u - 9 : Nat) : Int) := by omega
                    rw [hidx] at heq
                    have ht_val : cell t (-((u - 9 : Nat) : Int)) = false := by
                      have ht_eq : t = (u - 9) + 7 := by omega
                      rw [ht_eq]
                      exact cell_seventh_left_subdiag_false (u - 9)
                    have hu_val : cell u (-((u - 9 : Nat) : Int)) = true := by
                      have hu_eq : u = (u - 9) + 9 := by omega
                      have hsub := cell_ninth_left_subdiag_true (u - 9)
                      rw [← hu_eq] at hsub
                      exact hsub
                    rw [ht_val, hu_val] at heq
                    contradiction
                  · have hd1 : u - t = 1 := by omega
                    by_cases hm9_01 : (u - 9) % 4 = 0 ∨ (u - 9) % 4 = 1
                    · have hm10_not12 : ¬ ((u - 10) % 4 = 1 ∨ (u - 10) % 4 = 2) := by omega
                      have heq := hband (u - 11) (by omega)
                      have hidx : -((u - 11 + 1 : Nat) : Int) = -((u - 10 : Nat) : Int) := by omega
                      rw [hidx] at heq
                      have ht_val : cell t (-((u - 10 : Nat) : Int)) = true := by
                        have ht_eq : t = (u - 10) + 9 := by omega
                        rw [ht_eq]
                        exact cell_ninth_left_subdiag_true (u - 10)
                      have hu_val : cell u (-((u - 10 : Nat) : Int)) = false := by
                        have hu_eq : u = (u - 10) + 10 := by omega
                        have hsub := cell_tenth_left_subdiag_closed_form (u - 10)
                        rw [← hu_eq] at hsub
                        rw [hsub]
                        simp [hm10_not12]
                      rw [ht_val, hu_val] at heq
                      contradiction
                    · have heq := hband (u - 10) (by omega)
                      have hidx : -((u - 10 + 1 : Nat) : Int) = -((u - 9 : Nat) : Int) := by omega
                      rw [hidx] at heq
                      have ht_val : cell t (-((u - 9 : Nat) : Int)) = false := by
                        have ht_eq : t = (u - 9) + 8 := by omega
                        rw [ht_eq, cell_eighth_left_subdiag_closed_form (u - 9)]
                        simp [hm9_01]
                      have hu_val : cell u (-((u - 9 : Nat) : Int)) = true := by
                        have hu_eq : u = (u - 9) + 9 := by omega
                        have hsub := cell_ninth_left_subdiag_true (u - 9)
                        rw [← hu_eq] at hsub
                        exact hsub
                      rw [ht_val, hu_val] at heq
                      contradiction

/-- **Section 3 Proof-Mined Corollary 31ab (`0 sorry`, Constructive) — Universal `(u - 9)` Subcone Collision Extraction for All `t < u` with `15 ≤ u`**:
    For ANY phase-aligned pair `T ≤ t < u` with `15 ≤ u`, `t % P = u % P`, and `BandAgree W t u`,
    there exists an exact `BandCollision T P d t u` at depth `W ≤ d < u - 9` (`d + 9 < u`) with
    zero restriction on the period gap `u - t`! -/
theorem universal_sharpened_subcone_bandCollision_of_ge_fifteen {T P W t u : Nat}
    (ht : T ≤ t) (htu : t < u) (hu15 : 15 ≤ u) (hphase : t % P = u % P)
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d + 9 < u ∧ BandCollision T P d t u := by
  have hu : T ≤ u := by omega
  have hnot : ¬ BandAgree (u - 9) t u := not_bandAgree_sub_nine_of_lt_of_ge_fifteen htu hu15
  obtain ⟨d, hd_lt, hband_d, hne_d⟩ := exists_minimal_discrepancy_of_not_bandAgree (u - 9) hnot
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  exact ⟨d, hWd, by omega, ⟨ht, hu, hphase, hband_d, hne_d⟩⟩

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1d. Universal Left-Cone 2-Adic Periodicity Theorem (`every_left_subdiag_eventually_two_pow_periodic`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Eventual periodicity of the `k`-th left sub-diagonal `t ↦ cell (t + k) (-t)` with period `M`
    starting at spatial depth `t0`. -/
def SubdiagPeriodic (k M t0 : Nat) : Prop :=
  ∀ t : Nat, t0 ≤ t →
    cell ((t + M) + k) (-((t + M : Nat) : Int)) = cell (t + k) (-(t : Int))

/-- **Section 3 Proof-Mined Lemma 32a (`0 sorry`) — Universal Sub-Diagonal Recurrence Equation**:
    For every sub-diagonal index `k : Nat` and depth `s : Nat`, the cell at depth `s + 1` on
    sub-diagonal `k + 2` is determined by its left parent at depth `s + 2` on sub-diagonal `k`,
    its center parent at depth `s + 1` on sub-diagonal `k + 1`, and its right parent at depth `s`
    on sub-diagonal `k + 2`. -/
theorem subdiag_step_eq_rule (k s : Nat) :
    cell ((s + 1) + (k + 2)) (-((s + 1 : Nat) : Int)) =
      rule (cell ((s + 2) + k) (-((s + 2 : Nat) : Int)))
           (cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)))
           (cell (s + (k + 2)) (-(s : Int))) := by
  have hid : (s + 1) + (k + 2) = (s + (k + 2)) + 1 := by omega
  have hleft : s + (k + 2) = (s + 2) + k := by omega
  have hmid : s + (k + 2) = (s + 1) + (k + 1) := by omega
  have hidx_left : -((s + 1 : Nat) : Int) - 1 = -((s + 2 : Nat) : Int) := by omega
  have hidx_right : -((s + 1 : Nat) : Int) + 1 = -(s : Int) := by omega
  rw [hid]
  change rule (cell (s + (k + 2)) (-((s + 1 : Nat) : Int) - 1))
    (cell (s + (k + 2)) (-((s + 1 : Nat) : Int)))
    (cell (s + (k + 2)) (-((s + 1 : Nat) : Int) + 1)) = _
  rw [hidx_left, hidx_right]
  have hL : cell (s + (k + 2)) (-((s + 2 : Nat) : Int)) =
      cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) := by rw [hleft]
  have hM : cell (s + (k + 2)) (-((s + 1 : Nat) : Int)) =
      cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) := by rw [hmid]
  rw [hL, hM]

/-- **Section 3 Proof-Mined Lemma 32b (`0 sorry`) — Onset Monotonicity and Period Doubling for `SubdiagPeriodic`**:
    If sub-diagonal `k` is `M`-periodic from `t0`, then it is `M`-periodic from any `t1 ≥ t0` and
    `(2 * M)`-periodic from `t0`. -/
theorem subdiagPeriodic_mono_and_double {k M t0 t1 : Nat}
    (hper : SubdiagPeriodic k M t0) (ht : t0 ≤ t1) :
    SubdiagPeriodic k M t1 ∧ SubdiagPeriodic k (2 * M) t1 := by
  refine ⟨fun t ht1 => hper t (by omega), fun t ht1 => ?_⟩
  have h1 := hper (t + M) (by omega)
  have h2 := hper t (by omega)
  have hid : t + 2 * M = (t + M) + M := by omega
  rw [hid, h1, h2]

/-- **Section 3 Proof-Mined Theorem 32c (`0 sorry`) — Synchronizing Period-Preservation Law for Left Sub-Diagonals**:
    If sub-diagonals `k` and `k + 1` are `M`-periodic from `t0`, and there exists a step `s0 ≥ t0`
    where sub-diagonal `k + 1` is `true` at `s0 + 1` (`cell ((s0 + 1) + (k + 1)) (-(s0 + 1)) = true`),
    then `rule p true r = !p` synchronizes sub-diagonal `k + 2` at `s0 + 1`, forcing sub-diagonal
    `k + 2` to be `M`-periodic for ALL `t ≥ s0 + 1`! -/
theorem synchronizing_subdiag_period_preservation {k M t0 s0 : Nat}
    (hk : SubdiagPeriodic k M t0)
    (hk1 : SubdiagPeriodic (k + 1) M t0)
    (hs0 : t0 ≤ s0)
    (hsync : cell ((s0 + 1) + (k + 1)) (-((s0 + 1 : Nat) : Int)) = true) :
    SubdiagPeriodic (k + 2) M (s0 + 1) := by
  have hstep : ∀ (j : Nat),
      cell (((s0 + 1 + j) + M) + (k + 2)) (-(((s0 + 1 + j) + M : Nat) : Int)) =
        cell ((s0 + 1 + j) + (k + 2)) (-((s0 + 1 + j : Nat) : Int)) := by
    intro j
    induction j with
    | zero =>
        have hid1 : (s0 + 1 + 0) + M = (s0 + M) + 1 := by omega
        have hid2 : s0 + 1 + 0 = s0 + 1 := by omega
        rw [hid1, hid2, subdiag_step_eq_rule k (s0 + M), subdiag_step_eq_rule k s0]
        have hL : cell ((s0 + M + 2) + k) (-((s0 + M + 2 : Nat) : Int)) =
            cell ((s0 + 2) + k) (-((s0 + 2 : Nat) : Int)) := by
          have hidL : s0 + M + 2 = (s0 + 2) + M := by omega
          rw [hidL]
          exact hk (s0 + 2) (by omega)
        have hM : cell ((s0 + M + 1) + (k + 1)) (-((s0 + M + 1 : Nat) : Int)) = true := by
          have hidM : s0 + M + 1 = (s0 + 1) + M := by omega
          rw [hidM, hk1 (s0 + 1) (by omega)]
          exact hsync
        rw [hL, hM, hsync]
        cases cell ((s0 + 2) + k) (-((s0 + 2 : Nat) : Int)) <;>
          cases cell ((s0 + M) + (k + 2)) (-((s0 + M : Nat) : Int)) <;>
          cases cell (s0 + (k + 2)) (-(s0 : Int)) <;> rfl
    | succ j ih =>
        have hid1 : (s0 + 1 + (j + 1)) + M = ((s0 + 1 + j) + M) + 1 := by omega
        have hid2 : s0 + 1 + (j + 1) = (s0 + 1 + j) + 1 := by omega
        rw [hid1, hid2, subdiag_step_eq_rule k ((s0 + 1 + j) + M), subdiag_step_eq_rule k (s0 + 1 + j)]
        have hL : cell (((s0 + 1 + j) + M + 2) + k) (-(((s0 + 1 + j) + M + 2 : Nat) : Int)) =
            cell (((s0 + 1 + j) + 2) + k) (-(((s0 + 1 + j) + 2 : Nat) : Int)) := by
          have hidL : (s0 + 1 + j) + M + 2 = ((s0 + 1 + j) + 2) + M := by omega
          rw [hidL]
          exact hk ((s0 + 1 + j) + 2) (by omega)
        have hM : cell (((s0 + 1 + j) + M + 1) + (k + 1)) (-(((s0 + 1 + j) + M + 1 : Nat) : Int)) =
            cell (((s0 + 1 + j) + 1) + (k + 1)) (-(((s0 + 1 + j) + 1 : Nat) : Int)) := by
          have hidM : (s0 + 1 + j) + M + 1 = ((s0 + 1 + j) + 1) + M := by omega
          rw [hidM]
          exact hk1 ((s0 + 1 + j) + 1) (by omega)
        rw [hL, hM, ih]
  intro t ht
  have hdecomp : s0 + 1 + (t - (s0 + 1)) = t := by omega
  simpa only [hdecomp] using hstep (t - (s0 + 1))

/-- **Section 3 Proof-Mined Theorem 32d (`0 sorry`) — All-Zero Sub-Diagonal $\mathbb{F}_2$-Integrator Period Doubling Law**:
    If sub-diagonal `k` is `M`-periodic from `t0` and sub-diagonal `k + 1` is identically `false`
    for all `s + 1` (`s ≥ t0`), then `rule p false r = xor p r` makes the `M`-shift discrepancy
    `xor (cell ((t + M) + (k + 2)) (-(t + M))) (cell (t + (k + 2)) (-t))` invariant under `t ↦ t + 1`,
    forcing sub-diagonal `k + 2` to be `(2 * M)`-periodic for ALL `t ≥ t0`! -/
theorem all_zero_subdiag_period_doubling {k M t0 : Nat}
    (hk : SubdiagPeriodic k M t0)
    (hzero : ∀ s : Nat, t0 ≤ s →
      cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false) :
    SubdiagPeriodic (k + 2) (2 * M) t0 := by
  have hdelta_step : ∀ s : Nat, t0 ≤ s →
      xor (cell (((s + 1) + M) + (k + 2)) (-(((s + 1) + M : Nat) : Int)))
          (cell ((s + 1) + (k + 2)) (-((s + 1 : Nat) : Int))) =
      xor (cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)))
          (cell (s + (k + 2)) (-(s : Int))) := by
    intro s hs
    have hid1 : (s + 1) + M = (s + M) + 1 := by omega
    rw [hid1, subdiag_step_eq_rule k (s + M), subdiag_step_eq_rule k s]
    have hL : cell ((s + M + 2) + k) (-((s + M + 2 : Nat) : Int)) =
        cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) := by
      have hidL : s + M + 2 = (s + 2) + M := by omega
      rw [hidL]
      exact hk (s + 2) (by omega)
    have hM1 : cell ((s + M + 1) + (k + 1)) (-((s + M + 1 : Nat) : Int)) = false :=
      hzero (s + M) (by omega)
    have hM2 : cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false :=
      hzero s hs
    rw [hL, hM1, hM2]
    cases cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) <;>
      cases cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)) <;>
      cases cell (s + (k + 2)) (-(s : Int)) <;> rfl
  have hdelta_shift : ∀ (j t : Nat), t0 ≤ t →
      xor (cell (((t + j) + M) + (k + 2)) (-(((t + j) + M : Nat) : Int)))
          (cell ((t + j) + (k + 2)) (-((t + j : Nat) : Int))) =
      xor (cell ((t + M) + (k + 2)) (-((t + M : Nat) : Int)))
          (cell (t + (k + 2)) (-(t : Int))) := by
    intro j
    induction j with
    | zero =>
        intro t _ht
        simp
    | succ j ih =>
        intro t ht
        have hid : t + (j + 1) = (t + j) + 1 := by omega
        rw [hid, hdelta_step (t + j) (by omega), ih t ht]
  intro t ht
  have hM := hdelta_shift M t ht
  have hid2M : t + 2 * M = (t + M) + M := by omega
  rw [hid2M]
  revert hM
  cases cell (((t + M) + M) + (k + 2)) (-(((t + M) + M : Nat) : Int)) <;>
    cases cell ((t + M) + (k + 2)) (-((t + M : Nat) : Int)) <;>
    cases cell (t + (k + 2)) (-(t : Int)) <;> decide

/-- **Section 3 Proof-Mined Theorem 32e (`0 sorry`) — Universal Two-Step Sub-Diagonal Period-Doubling Step**:
    For ANY `k, M, t0 : Nat`, if sub-diagonals `k` and `k + 1` are `M`-periodic from `t0`, then
    there exists an onset `t1 ≥ t0` from which BOTH sub-diagonals `k + 1` and `k + 2` are
    `(2 * M)`-periodic! -/
theorem subdiag_step_two_period_doubling {k M t0 : Nat}
    (hk : SubdiagPeriodic k M t0)
    (hk1 : SubdiagPeriodic (k + 1) M t0) :
    ∃ t1 : Nat, t0 ≤ t1 ∧
      SubdiagPeriodic (k + 1) (2 * M) t1 ∧
      SubdiagPeriodic (k + 2) (2 * M) t1 := by
  by_cases hsync : ∃ s0 : Nat, t0 ≤ s0 ∧
      cell ((s0 + 1) + (k + 1)) (-((s0 + 1 : Nat) : Int)) = true
  · rcases hsync with ⟨s0, hs0, htrue⟩
    have hperM : SubdiagPeriodic (k + 2) M (s0 + 1) :=
      synchronizing_subdiag_period_preservation hk hk1 hs0 htrue
    refine ⟨s0 + 1, by omega, ?_, ?_⟩
    · exact (subdiagPeriodic_mono_and_double hk1 (by omega)).2
    · exact (subdiagPeriodic_mono_and_double hperM (Nat.le_refl _)).2
  · have hzero : ∀ s : Nat, t0 ≤ s →
        cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false := by
      intro s hs
      cases hval : cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) with
      | false => rfl
      | true => exfalso; exact hsync ⟨s, hs, hval⟩
    refine ⟨t0, Nat.le_refl _, ?_, ?_⟩
    · exact (subdiagPeriodic_mono_and_double hk1 (Nat.le_refl _)).2
    · exact all_zero_subdiag_period_doubling hk hzero

/-- **Section 3 Proof-Mined Theorem 32f (`0 sorry`) — Wolfram's Universal Left-Cone 2-Adic Periodicity Theorem**:
    Every left sub-diagonal `k : Nat` of single-seed Rule 30 (`t ↦ cell (t + k) (-t)`) is eventually
    periodic with power-of-two period `2 ^ k` (`SubdiagPeriodic k (2 ^ k) t0`)! -/
theorem every_left_subdiag_eventually_two_pow_periodic (k : Nat) :
    ∃ t0 : Nat,
      SubdiagPeriodic k (2 ^ k) t0 ∧
      SubdiagPeriodic (k + 1) (2 ^ k) t0 := by
  induction k with
  | zero =>
      refine ⟨0, ?_, ?_⟩
      · intro t _ht
        change cell (t + 1) (-((t + 1 : Nat) : Int)) = cell t (-(t : Int))
        rw [cell_left_edge (t + 1), cell_left_edge t]
      · intro t _ht
        change cell ((t + 1) + 1) (-((t + 1 : Nat) : Int)) = cell (t + 1) (-(t : Int))
        rw [cell_first_left_subdiag (t + 1), cell_first_left_subdiag t]
  | succ k ih =>
      rcases ih with ⟨t0, hk, hk1⟩
      obtain ⟨t1, _ht1, hk1_double, hk2_double⟩ := subdiag_step_two_period_doubling hk hk1
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      exact ⟨t1, hk1_double, hk2_double⟩

/-- **Section 3 Proof-Mined Theorem 32g (`0 sorry`) — Exact Dichotomy: Period Preservation (`M`) vs. Half-Period Anti-Periodicity (`2 * M`)**:
    Whenever sub-diagonals `k` and `k + 1` are `M`-periodic from `t0`, there exists `t1 ≥ t0` such that
    EITHER:
    1. Sub-diagonal `k + 2` preserves period `M` (`SubdiagPeriodic (k + 2) M t1`), OR
    2. Sub-diagonal `k + 2` is `(2 * M)`-periodic (`SubdiagPeriodic (k + 2) (2 * M) t1`) and satisfies
       exact half-period negation `cell ((t + M) + (k + 2)) (-(t + M)) = !(cell (t + (k + 2)) (-t))`
       for all `t ≥ t1`! -/
theorem subdiag_period_preserved_or_half_period_antiperiodic {k M t0 : Nat}
    (hk : SubdiagPeriodic k M t0)
    (hk1 : SubdiagPeriodic (k + 1) M t0) :
    ∃ t1 : Nat, t0 ≤ t1 ∧
      (SubdiagPeriodic (k + 2) M t1 ∨
       (SubdiagPeriodic (k + 2) (2 * M) t1 ∧
        ∀ t : Nat, t1 ≤ t →
          cell ((t + M) + (k + 2)) (-((t + M : Nat) : Int)) =
            !(cell (t + (k + 2)) (-(t : Int))))) := by
  by_cases hsync : ∃ s0 : Nat, t0 ≤ s0 ∧
      cell ((s0 + 1) + (k + 1)) (-((s0 + 1 : Nat) : Int)) = true
  · rcases hsync with ⟨s0, hs0, htrue⟩
    exact ⟨s0 + 1, by omega, Or.inl (synchronizing_subdiag_period_preservation hk hk1 hs0 htrue)⟩
  · have hzero : ∀ s : Nat, t0 ≤ s →
        cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false := by
      intro s hs
      cases hval : cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) with
      | false => rfl
      | true => exfalso; exact hsync ⟨s, hs, hval⟩
    have hdelta_step : ∀ s : Nat, t0 ≤ s →
        xor (cell (((s + 1) + M) + (k + 2)) (-(((s + 1) + M : Nat) : Int)))
            (cell ((s + 1) + (k + 2)) (-((s + 1 : Nat) : Int))) =
        xor (cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)))
            (cell (s + (k + 2)) (-(s : Int))) := by
      intro s hs
      have hid1 : (s + 1) + M = (s + M) + 1 := by omega
      rw [hid1, subdiag_step_eq_rule k (s + M), subdiag_step_eq_rule k s]
      have hL : cell ((s + M + 2) + k) (-((s + M + 2 : Nat) : Int)) =
          cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) := by
        have hidL : s + M + 2 = (s + 2) + M := by omega
        rw [hidL]
        exact hk (s + 2) (by omega)
      have hM1 : cell ((s + M + 1) + (k + 1)) (-((s + M + 1 : Nat) : Int)) = false :=
        hzero (s + M) (by omega)
      have hM2 : cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false :=
        hzero s hs
      rw [hL, hM1, hM2]
      cases cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) <;>
        cases cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)) <;>
        cases cell (s + (k + 2)) (-(s : Int)) <;> rfl
    have hdelta_const : ∀ j : Nat,
        xor (cell (((t0 + j) + M) + (k + 2)) (-(((t0 + j) + M : Nat) : Int)))
            (cell ((t0 + j) + (k + 2)) (-((t0 + j : Nat) : Int))) =
        xor (cell ((t0 + M) + (k + 2)) (-((t0 + M : Nat) : Int)))
            (cell (t0 + (k + 2)) (-(t0 : Int))) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          have hid : t0 + (j + 1) = (t0 + j) + 1 := by omega
          rw [hid, hdelta_step (t0 + j) (by omega), ih]
    refine ⟨t0, Nat.le_refl _, ?_⟩
    cases hval : xor (cell ((t0 + M) + (k + 2)) (-((t0 + M : Nat) : Int)))
                     (cell (t0 + (k + 2)) (-(t0 : Int))) with
    | false =>
        left
        intro t ht
        have hdecomp : t0 + (t - t0) = t := by omega
        have hj := hdelta_const (t - t0)
        rw [hdecomp, hval] at hj
        revert hj
        cases cell ((t + M) + (k + 2)) (-((t + M : Nat) : Int)) <;>
          cases cell (t + (k + 2)) (-(t : Int)) <;> decide
    | true =>
        right
        refine ⟨all_zero_subdiag_period_doubling hk hzero, ?_⟩
        intro t ht
        have hdecomp : t0 + (t - t0) = t := by omega
        have hj := hdelta_const (t - t0)
        rw [hdecomp, hval] at hj
        revert hj
        cases cell ((t + M) + (k + 2)) (-((t + M : Nat) : Int)) <;>
          cases cell (t + (k + 2)) (-(t : Int)) <;> decide

/-- **Section 3 Proof-Mined Theorem 32h (`0 sorry`) — No Consecutive Sub-Diagonal Period Doubling**:
    Whenever sub-diagonals `k` and `k + 1` are `M`-periodic from `t0`, period doubling can NEVER
    occur at both `k + 2` and `k + 3`: there exists `t2 ≥ t0` from which ALL THREE sub-diagonals
    `k + 1`, `k + 2`, and `k + 3` are `(2 * M)`-periodic! -/
theorem no_consecutive_subdiag_period_doubling {k M t0 : Nat}
    (hk : SubdiagPeriodic k M t0)
    (hk1 : SubdiagPeriodic (k + 1) M t0) :
    ∃ t2 : Nat, t0 ≤ t2 ∧
      SubdiagPeriodic (k + 1) (2 * M) t2 ∧
      SubdiagPeriodic (k + 2) (2 * M) t2 ∧
      SubdiagPeriodic (k + 3) (2 * M) t2 := by
  obtain ⟨t1, ht1, hdich⟩ := subdiag_period_preserved_or_half_period_antiperiodic hk hk1
  rcases hdich with hpres | ⟨hper2M, hanti⟩
  · have hk1_t1 : SubdiagPeriodic (k + 1) M t1 := (subdiagPeriodic_mono_and_double hk1 ht1).1
    obtain ⟨t2, ht2, hk2_2M, hk3_2M⟩ := subdiag_step_two_period_doubling hk1_t1 hpres
    refine ⟨t2, by omega, ?_, hk2_2M, hk3_2M⟩
    exact (subdiagPeriodic_mono_and_double hk1 (by omega)).2
  · have hk1_2M : SubdiagPeriodic (k + 1) (2 * M) t1 := (subdiagPeriodic_mono_and_double hk1 ht1).2
    cases hval : cell ((t1 + 1) + (k + 2)) (-((t1 + 1 : Nat) : Int)) with
    | true =>
        have hsync3 : SubdiagPeriodic (k + 3) (2 * M) (t1 + 1) :=
          synchronizing_subdiag_period_preservation hk1_2M hper2M (Nat.le_refl t1) hval
        refine ⟨t1 + 1, by omega, ?_, ?_, hsync3⟩
        · exact (subdiagPeriodic_mono_and_double hk1_2M (by omega)).1
        · exact (subdiagPeriodic_mono_and_double hper2M (by omega)).1
    | false =>
        have htrueM : cell (((t1 + M) + 1) + (k + 2)) (-(((t1 + M) + 1 : Nat) : Int)) = true := by
          have hid : (t1 + M) + 1 = (t1 + 1) + M := by omega
          rw [hid, hanti (t1 + 1) (by omega), hval]
          rfl
        have hsync3 : SubdiagPeriodic (k + 3) (2 * M) ((t1 + M) + 1) :=
          synchronizing_subdiag_period_preservation hk1_2M hper2M (by omega) htrueM
        refine ⟨(t1 + M) + 1, by omega, ?_, ?_, hsync3⟩
        · exact (subdiagPeriodic_mono_and_double hk1_2M (by omega)).1
        · exact (subdiagPeriodic_mono_and_double hper2M (by omega)).1

/-- **Section 3 Proof-Mined Corollary 32i (`0 sorry`) — Universal Half-Exponent $2^n$ Periodicity for Sub-Diagonals `2 * n` and `2 * n + 1`**:
    Because period doubling cannot occur on two consecutive sub-diagonals (`no_consecutive_subdiag_period_doubling`),
    for every `n : Nat` there exists an onset `t0 : Nat` such that both sub-diagonals `2 * n` and `2 * n + 1`
    are eventually periodic with period `2 ^ n` (sharpening `2 ^ (2 * n)` to `2 ^ n`)! -/
theorem every_left_subdiag_eventually_two_pow_half_periodic (n : Nat) :
    ∃ t0 : Nat,
      SubdiagPeriodic (2 * n) (2 ^ n) t0 ∧
      SubdiagPeriodic (2 * n + 1) (2 ^ n) t0 := by
  induction n with
  | zero =>
      refine ⟨0, ?_, ?_⟩
      · intro t _ht
        change cell (t + 1) (-((t + 1 : Nat) : Int)) = cell t (-(t : Int))
        rw [cell_left_edge (t + 1), cell_left_edge t]
      · intro t _ht
        change cell ((t + 1) + 1) (-((t + 1 : Nat) : Int)) = cell (t + 1) (-(t : Int))
        rw [cell_first_left_subdiag (t + 1), cell_first_left_subdiag t]
  | succ n ih =>
      rcases ih with ⟨t0, h2n, h2n1⟩
      obtain ⟨t2, _ht2, _h1, h2n2, h2n3⟩ := no_consecutive_subdiag_period_doubling h2n h2n1
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hid2 : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [hpow, hid2]
      exact ⟨t2, h2n2, h2n3⟩

/-- **Section 3 Proof-Mined Theorem 32j (`0 sorry`) — Universal $2^{\lfloor k / 2 \rfloor}$ Left-Cone Periodicity Bound**:
    For EVERY sub-diagonal index `k : Nat`, there exists an onset `t0 : Nat` such that the `k`-th
    left sub-diagonal `t ↦ cell (t + k) (-t)` is eventually periodic with period `2 ^ (k / 2)`
    (`SubdiagPeriodic k (2 ^ (k / 2)) t0`)! -/
theorem every_left_subdiag_eventually_two_pow_div_two_periodic (k : Nat) :
    ∃ t0 : Nat, SubdiagPeriodic k (2 ^ (k / 2)) t0 := by
  obtain ⟨t0, hEven, hOdd⟩ := every_left_subdiag_eventually_two_pow_half_periodic (k / 2)
  by_cases hmod : k % 2 = 0
  · have hk : 2 * (k / 2) = k := by omega
    rw [hk] at hEven
    exact ⟨t0, hEven⟩
  · have hk : 2 * (k / 2) + 1 = k := by omega
    rw [hk] at hOdd
    exact ⟨t0, hOdd⟩

/-- **Section 3 Proof-Mined Lemma 32k (`0 sorry`, Constructive) — Bounded Finite-Window Search Dichotomy**:
    For any boolean predicate `f : Nat → Bool` and bound `M : Nat`, either there exists `r < M` with
    `f r = true`, or `f r = false` for all `r < M` (proved constructively without `Classical.choice`). -/
theorem exists_lt_true_or_all_false (f : Nat → Bool) :
    ∀ (M : Nat), (∃ r : Nat, r < M ∧ f r = true) ∨ (∀ r : Nat, r < M → f r = false)
  | 0 => Or.inr (fun _ hr => by omega)
  | M + 1 => by
      rcases exists_lt_true_or_all_false f M with ⟨r, hr, htrue⟩ | hall
      · exact Or.inl ⟨r, by omega, htrue⟩
      · cases hM : f M with
        | true => exact Or.inl ⟨M, by omega, hM⟩
        | false =>
            right
            intro r hr
            by_cases hlt : r < M
            · exact hall r hlt
            · have heq : r = M := by omega
              rw [heq]
              exact hM

/-- **Section 3 Proof-Mined Lemma 32l (`0 sorry`, Constructive) — Multi-Period Shift Invariance for `SubdiagPeriodic`**:
    If `SubdiagPeriodic k M t0` holds, then shifting by any multiple `q * M` preserves the sub-diagonal
    value for all `t ≥ t0`. -/
theorem subdiagPeriodic_shift_mul {k M t0 : Nat}
    (hper : SubdiagPeriodic k M t0) :
    ∀ (q t : Nat), t0 ≤ t →
      cell ((t + q * M) + k) (-((t + q * M : Nat) : Int)) = cell (t + k) (-(t : Int))
  | 0, t, _ht => by simp
  | q + 1, t, ht => by
      have hid : t + (q + 1) * M = (t + q * M) + M := by
        rw [Nat.succ_mul, ← Nat.add_assoc]
      rw [hid, hper (t + q * M) (by omega), subdiagPeriodic_shift_mul hper q t ht]

/-- **Section 3 Proof-Mined Theorem 32m (`0 sorry`, Constructive, `0 Classical.choice`) — Explicit-Onset Period Doubling Step (`t0 ↦ t0 + M`)**:
    For any `M > 0`, if sub-diagonals `k` and `k + 1` are `M`-periodic from `t0`, then BOTH
    sub-diagonals `k + 1` and `k + 2` are `(2 * M)`-periodic from the **explicit deterministic onset**
    `t0 + M` (eliminating existential onset search and `Classical.choice`)! -/
theorem subdiag_step_two_explicit_onset {k M t0 : Nat} (hM : 0 < M)
    (hk : SubdiagPeriodic k M t0)
    (hk1 : SubdiagPeriodic (k + 1) M t0) :
    SubdiagPeriodic (k + 1) (2 * M) (t0 + M) ∧
    SubdiagPeriodic (k + 2) (2 * M) (t0 + M) := by
  refine ⟨(subdiagPeriodic_mono_and_double hk1 (by omega)).2, ?_⟩
  rcases exists_lt_true_or_all_false
      (fun r => cell (((t0 + r) + 1) + (k + 1)) (-(((t0 + r) + 1 : Nat) : Int))) M with
    ⟨r, hr, htrue⟩ | hall
  · have hsync : SubdiagPeriodic (k + 2) M ((t0 + r) + 1) :=
      synchronizing_subdiag_period_preservation hk hk1 (by omega) htrue
    exact (subdiagPeriodic_mono_and_double hsync (by omega)).2
  · have hzero : ∀ s : Nat, t0 ≤ s →
        cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false := by
      intro s hs
      have hr : (s - t0) % M < M := Nat.mod_lt (s - t0) hM
      have hdiv : ((s - t0) / M) * M + (s - t0) % M = s - t0 := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hs_eq : s + 1 = ((t0 + (s - t0) % M) + 1) + ((s - t0) / M) * M := by omega
      rw [hs_eq, subdiagPeriodic_shift_mul hk1 ((s - t0) / M) ((t0 + (s - t0) % M) + 1) (by omega)]
      exact hall ((s - t0) % M) hr
    have hper2M : SubdiagPeriodic (k + 2) (2 * M) t0 :=
      all_zero_subdiag_period_doubling hk hzero
    exact (subdiagPeriodic_mono_and_double hper2M (by omega)).1

/-- **Section 3 Proof-Mined Theorem 32n (`0 sorry`, Constructive, `0 Classical.choice`) — Explicit-Onset Universal Left-Cone 2-Adic Periodicity (`t0 = 2 ^ k - 1`)**:
    For EVERY `k : Nat`, sub-diagonals `k` and `k + 1` are periodic with period `2 ^ k` starting at
    the explicit closed-form depth `t0 = 2 ^ k - 1` (`[propext, Quot.sound]`, zero `Classical.choice`)! -/
theorem subdiagPeriodic_explicit_onset_two_pow (k : Nat) :
    SubdiagPeriodic k (2 ^ k) (2 ^ k - 1) ∧
    SubdiagPeriodic (k + 1) (2 ^ k) (2 ^ k - 1) := by
  induction k with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro t _ht
        change cell (t + 1) (-((t + 1 : Nat) : Int)) = cell t (-(t : Int))
        rw [cell_left_edge (t + 1), cell_left_edge t]
      · intro t _ht
        change cell ((t + 1) + 1) (-((t + 1 : Nat) : Int)) = cell (t + 1) (-(t : Int))
        rw [cell_first_left_subdiag (t + 1), cell_first_left_subdiag t]
  | succ k ih =>
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hstep := subdiag_step_two_explicit_onset hpos ih.1 ih.2
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have honset : (2 ^ k - 1) + 2 ^ k = 2 * 2 ^ k - 1 := by omega
      rw [hpow, ← honset]
      exact hstep

/-- **Section 3 Proof-Mined Theorem 32o (`0 sorry`, Constructive, `0 Classical.choice`) — Explicit-Onset No-Consecutive-Period-Doubling Step (`t0 ↦ t0 + 2 * M + 1`)**:
    For any `M > 0`, if sub-diagonals `k` and `k + 1` are `M`-periodic from `t0`, then sub-diagonals
    `k + 2` and `k + 3` are `(2 * M)`-periodic from the explicit onset `t0 + 2 * M + 1`! -/
theorem no_consecutive_subdiag_period_doubling_explicit_onset {k M t0 : Nat} (hM : 0 < M)
    (hk : SubdiagPeriodic k M t0)
    (hk1 : SubdiagPeriodic (k + 1) M t0) :
    SubdiagPeriodic (k + 2) (2 * M) (t0 + 2 * M + 1) ∧
    SubdiagPeriodic (k + 3) (2 * M) (t0 + 2 * M + 1) := by
  rcases exists_lt_true_or_all_false
      (fun r => cell (((t0 + r) + 1) + (k + 1)) (-(((t0 + r) + 1 : Nat) : Int))) M with
    ⟨r, hr, htrue⟩ | hall
  · have hsync2 : SubdiagPeriodic (k + 2) M ((t0 + r) + 1) :=
      synchronizing_subdiag_period_preservation hk hk1 (by omega) htrue
    have hk1_M : SubdiagPeriodic (k + 1) M (t0 + M) :=
      (subdiagPeriodic_mono_and_double hk1 (by omega)).1
    have hk2_M : SubdiagPeriodic (k + 2) M (t0 + M) :=
      (subdiagPeriodic_mono_and_double hsync2 (by omega)).1
    have hstep := subdiag_step_two_explicit_onset hM hk1_M hk2_M
    refine ⟨?_, ?_⟩
    · exact (subdiagPeriodic_mono_and_double hstep.1 (by omega)).1
    · exact (subdiagPeriodic_mono_and_double hstep.2 (by omega)).1
  · have hzero : ∀ s : Nat, t0 ≤ s →
        cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false := by
      intro s hs
      have hr : (s - t0) % M < M := Nat.mod_lt (s - t0) hM
      have hdiv : ((s - t0) / M) * M + (s - t0) % M = s - t0 := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hs_eq : s + 1 = ((t0 + (s - t0) % M) + 1) + ((s - t0) / M) * M := by omega
      rw [hs_eq, subdiagPeriodic_shift_mul hk1 ((s - t0) / M) ((t0 + (s - t0) % M) + 1) (by omega)]
      exact hall ((s - t0) % M) hr
    have hdelta_step : ∀ s : Nat, t0 ≤ s →
        xor (cell (((s + 1) + M) + (k + 2)) (-(((s + 1) + M : Nat) : Int)))
            (cell ((s + 1) + (k + 2)) (-((s + 1 : Nat) : Int))) =
        xor (cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)))
            (cell (s + (k + 2)) (-(s : Int))) := by
      intro s hs
      have hid1 : (s + 1) + M = (s + M) + 1 := by omega
      rw [hid1, subdiag_step_eq_rule k (s + M), subdiag_step_eq_rule k s]
      have hL : cell ((s + M + 2) + k) (-((s + M + 2 : Nat) : Int)) =
          cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) := by
        have hidL : s + M + 2 = (s + 2) + M := by omega
        rw [hidL]
        exact hk (s + 2) (by omega)
      have hM1 : cell ((s + M + 1) + (k + 1)) (-((s + M + 1 : Nat) : Int)) = false :=
        hzero (s + M) (by omega)
      have hM2 : cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false :=
        hzero s hs
      rw [hL, hM1, hM2]
      cases cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) <;>
        cases cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)) <;>
        cases cell (s + (k + 2)) (-(s : Int)) <;> rfl
    have hdelta_const : ∀ j : Nat,
        xor (cell (((t0 + j) + M) + (k + 2)) (-(((t0 + j) + M : Nat) : Int)))
            (cell ((t0 + j) + (k + 2)) (-((t0 + j : Nat) : Int))) =
        xor (cell ((t0 + M) + (k + 2)) (-((t0 + M : Nat) : Int)))
            (cell (t0 + (k + 2)) (-(t0 : Int))) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          have hid : t0 + (j + 1) = (t0 + j) + 1 := by omega
          rw [hid, hdelta_step (t0 + j) (by omega), ih]
    cases hval : xor (cell ((t0 + M) + (k + 2)) (-((t0 + M : Nat) : Int)))
                     (cell (t0 + (k + 2)) (-(t0 : Int))) with
    | false =>
        have hk2_M : SubdiagPeriodic (k + 2) M t0 := by
          intro t ht
          have hdecomp : t0 + (t - t0) = t := by omega
          have hj := hdelta_const (t - t0)
          rw [hdecomp, hval] at hj
          revert hj
          cases cell ((t + M) + (k + 2)) (-((t + M : Nat) : Int)) <;>
            cases cell (t + (k + 2)) (-(t : Int)) <;> decide
        have hstep := subdiag_step_two_explicit_onset hM hk1 hk2_M
        refine ⟨?_, ?_⟩
        · exact (subdiagPeriodic_mono_and_double hstep.1 (by omega)).1
        · exact (subdiagPeriodic_mono_and_double hstep.2 (by omega)).1
    | true =>
        have hk2_2M : SubdiagPeriodic (k + 2) (2 * M) t0 :=
          all_zero_subdiag_period_doubling hk hzero
        have hk1_2M : SubdiagPeriodic (k + 1) (2 * M) t0 :=
          (subdiagPeriodic_mono_and_double hk1 (Nat.le_refl _)).2
        refine ⟨(subdiagPeriodic_mono_and_double hk2_2M (by omega)).1, ?_⟩
        cases hcell1 : cell ((t0 + 1) + (k + 2)) (-((t0 + 1 : Nat) : Int)) with
        | true =>
            have hsync3 : SubdiagPeriodic (k + 3) (2 * M) (t0 + 1) :=
              synchronizing_subdiag_period_preservation hk1_2M hk2_2M (Nat.le_refl _) hcell1
            exact (subdiagPeriodic_mono_and_double hsync3 (by omega)).1
        | false =>
            have htrueM : cell (((t0 + M) + 1) + (k + 2)) (-(((t0 + M) + 1 : Nat) : Int)) = true := by
              have hj := hdelta_const 1
              have hid : (t0 + M) + 1 = (t0 + 1) + M := by omega
              rw [hid]
              rw [hcell1, hval] at hj
              revert hj
              cases cell (((t0 + 1) + M) + (k + 2)) (-(((t0 + 1) + M : Nat) : Int)) <;> decide
            have hsync3 : SubdiagPeriodic (k + 3) (2 * M) ((t0 + M) + 1) :=
              synchronizing_subdiag_period_preservation hk1_2M hk2_2M (by omega) htrueM
            exact (subdiagPeriodic_mono_and_double hsync3 (by omega)).1

/-- **Section 3 Proof-Mined Theorem 32p (`0 sorry`, Constructive, `0 Classical.choice`) — Explicit-Onset $2^{\lfloor k / 2 \rfloor}$ Left-Cone Periodicity Theorem**:
    For EVERY `k : Nat`, the `k`-th left sub-diagonal `t ↦ cell (t + k) (-t)` is periodic with
    period `2 ^ (k / 2)` starting at the explicit closed-form depth `3 * (2 ^ (k / 2) - 1)`
    (pure `[propext, Quot.sound]`, zero `Classical.choice`)! -/
theorem subdiagPeriodic_explicit_onset_two_pow_div_two (k : Nat) :
    SubdiagPeriodic k (2 ^ (k / 2)) (3 * (2 ^ (k / 2) - 1)) := by
  have hpair : ∀ n : Nat,
      SubdiagPeriodic (2 * n) (2 ^ n) (3 * (2 ^ n - 1)) ∧
      SubdiagPeriodic (2 * n + 1) (2 ^ n) (3 * (2 ^ n - 1)) := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_⟩
        · intro t _ht
          change cell (t + 1) (-((t + 1 : Nat) : Int)) = cell t (-(t : Int))
          rw [cell_left_edge (t + 1), cell_left_edge t]
        · intro t _ht
          change cell ((t + 1) + 1) (-((t + 1 : Nat) : Int)) = cell (t + 1) (-(t : Int))
          rw [cell_first_left_subdiag (t + 1), cell_first_left_subdiag t]
    | succ n ih =>
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        have hstep := no_consecutive_subdiag_period_doubling_explicit_onset hpos ih.1 ih.2
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hid2 : 2 * (n + 1) = 2 * n + 2 := by omega
        have honset : 3 * (2 ^ n - 1) + 2 * 2 ^ n + 1 ≤ 3 * (2 * 2 ^ n - 1) := by omega
        rw [hpow, hid2]
        exact ⟨(subdiagPeriodic_mono_and_double hstep.1 honset).1,
               (subdiagPeriodic_mono_and_double hstep.2 honset).1⟩
  have h := hpair (k / 2)
  by_cases hmod : k % 2 = 0
  · have hk : 2 * (k / 2) = k := by omega
    rw [hk] at h
    exact h.1
  · have hk : 2 * (k / 2) + 1 = k := by omega
    rw [hk] at h
    exact h.2

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1e. Phase-Aligned Cone-Shrink Sub-Diagonal Trajectory Synchronization (`0 sorryAx`, `0 Classical.choice`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Section 3 Proof-Mined Lemma 33a (`0 sorry`, Constructive, `0 Classical.choice`) — Window Agreement Forces Infinite Sub-Diagonal Synchronization**:
    If sub-diagonals `k` and `k'` both satisfy `SubdiagPeriodic` with period `M > 0` from `t0`,
    and agree on a single `M`-step window starting at `s0 ≥ t0`, then they agree for **ALL** `s ≥ s0`. -/
theorem subdiagPeriodic_all_ge_of_window_eq {k k' M t0 s0 : Nat} (hM : 0 < M)
    (hk : SubdiagPeriodic k M t0)
    (hk' : SubdiagPeriodic k' M t0)
    (hs0 : t0 ≤ s0)
    (hwin : ∀ j : Nat, j < M →
      cell ((s0 + j) + k) (-((s0 + j : Nat) : Int)) =
      cell ((s0 + j) + k') (-((s0 + j : Nat) : Int))) :
    ∀ s : Nat, s0 ≤ s →
      cell (s + k) (-(s : Int)) = cell (s + k') (-(s : Int)) := by
  intro s hs
  have hr : (s - s0) % M < M := Nat.mod_lt (s - s0) hM
  have hdiv : ((s - s0) / M) * M + (s - s0) % M = s - s0 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hs_eq : s = (s0 + (s - s0) % M) + ((s - s0) / M) * M := by omega
  rw [hs_eq,
      subdiagPeriodic_shift_mul hk ((s - s0) / M) (s0 + (s - s0) % M) (by omega),
      subdiagPeriodic_shift_mul hk' ((s - s0) / M) (s0 + (s - s0) % M) (by omega)]
  exact hwin ((s - s0) % M) hr

/-- **Section 3 Proof-Mined Lemma 33b (`0 sorry`, Constructive, `0 Classical.choice`) — Every Period Window Contains a `true` Cell**:
    If `SubdiagPeriodic K M t0` holds (`M > 0`) and `cell (s1 + K) (-s1) = true` for some `s1 ≥ t0`,
    then EVERY window `[s0, s0 + M - 1]` with `s0 ≥ t0` contains an offset `j < M` where
    `cell ((s0 + j) + K) (-(s0 + j)) = true`. -/
theorem subdiagPeriodic_exists_true_in_window {K M t0 s1 s0 : Nat} (hM : 0 < M)
    (hper : SubdiagPeriodic K M t0)
    (hs1 : t0 ≤ s1)
    (htrue : cell (s1 + K) (-(s1 : Int)) = true)
    (hs0 : t0 ≤ s0) :
    ∃ j : Nat, j < M ∧ cell ((s0 + j) + K) (-((s0 + j : Nat) : Int)) = true := by
  rcases exists_lt_true_or_all_false
      (fun j => cell ((s0 + j) + K) (-((s0 + j : Nat) : Int))) M with
    ⟨j, hj, htrue_j⟩ | hall
  · exact ⟨j, hj, htrue_j⟩
  · exfalso
    have hall_ge : ∀ s : Nat, s0 ≤ s → cell (s + K) (-(s : Int)) = false := by
      intro s hs
      have hr : (s - s0) % M < M := Nat.mod_lt (s - s0) hM
      have hdiv : ((s - s0) / M) * M + (s - s0) % M = s - s0 := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hs_eq : s = (s0 + (s - s0) % M) + ((s - s0) / M) * M := by omega
      rw [hs_eq, subdiagPeriodic_shift_mul hper ((s - s0) / M) (s0 + (s - s0) % M) (by omega)]
      exact hall ((s - s0) % M) hr
    have hmul_ge : s0 ≤ s1 + s0 * M := by
      have h1 : s0 * 1 ≤ s0 * M := Nat.mul_le_mul_left s0 hM
      omega
    have hfalse := hall_ge (s1 + s0 * M) hmul_ge
    rw [subdiagPeriodic_shift_mul hper s0 s1 hs1, htrue] at hfalse
    contradiction

/-- **Section 3 Proof-Mined Theorem 33c (`0 sorry`, Constructive, `0 Classical.choice`) — Multi-Step Sub-Diagonal Trajectory Matching Under `BandAgree`**:
    Under a `P`-periodic center at phase-aligned times `T ≤ t ≤ u` (`t % P = u % P`),
    `BandAgree W t u` combined with `bandAgree_cone_shrink_phase_aligned` forces sub-diagonal `k`
    and sub-diagonal `k + (u - t)` to agree at every step `s = (t - k) + j` satisfying
    `1 ≤ (t - k) + j` and `(t - k) + 2 * j ≤ W`! -/
theorem bandAgree_forces_subdiag_eq_on_segment {T P W t u k j : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t ≤ u) (hphase : t % P = u % P)
    (hband : BandAgree W t u)
    (hkt : k ≤ t)
    (hpos : 1 ≤ (t - k) + j)
    (hjW : (t - k) + 2 * j ≤ W) :
    cell (((t - k) + j) + k) (-(((t - k) + j : Nat) : Int)) =
      cell (((t - k) + j) + (k + (u - t))) (-(((t - k) + j : Nat) : Int)) := by
  have hu : T ≤ u := by omega
  have hshrink : BandAgree ((t - k) + j) (t + j) (u + j) :=
    bandAgree_cone_shrink_phase_aligned hcenter ht hu hphase j ((t - k) + j)
      (fun d hd => hband d (by omega))
  have heq := hshrink ((t - k) + j - 1) (by omega)
  have hidx : -(((t - k) + j - 1 + 1 : Nat) : Int) = -(((t - k) + j : Nat) : Int) := by omega
  have ht_eq : t + j = ((t - k) + j) + k := by omega
  have hu_eq : u + j = ((t - k) + j) + (k + (u - t)) := by omega
  rw [hidx, ht_eq, hu_eq] at heq
  exact heq

/-- **Section 3 Proof-Mined Theorem 33d (`0 sorry`, Constructive, `0 Classical.choice`) — Exterior Cone Annulus Forces Sub-Diagonal `K < u - t` to `false` on Segment**:
    Under a `P`-periodic center at phase-aligned times `T ≤ t, u` (`t % P = u % P`),
    `BandAgree W t u` forces every sub-diagonal `K < u - t` to equal `false` at every step
    `s = (u - K) + j` satisfying `(u - K) + 2 * j ≤ W`! -/
theorem bandAgree_forces_exterior_subdiag_false_on_segment {T P W t u K j : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P)
    (hband : BandAgree W t u)
    (hK : K < u - t)
    (hjW : (u - K) + 2 * j ≤ W) :
    cell (((u - K) + j) + K) (-(((u - K) + j : Nat) : Int)) = false := by
  have hshrink : BandAgree ((u - K) + j) (t + j) (u + j) :=
    bandAgree_cone_shrink_phase_aligned hcenter ht hu hphase j ((u - K) + j)
      (fun d hd => hband d (by omega))
  have heq := hshrink ((u - K) + j - 1) (by omega)
  have hidx : -(((u - K) + j - 1 + 1 : Nat) : Int) = -(((u - K) + j : Nat) : Int) := by omega
  have hu_eq : u + j = ((u - K) + j) + K := by omega
  rw [hidx, hu_eq] at heq
  have hfalse : cell (t + j) (-(((u - K) + j : Nat) : Int)) = false :=
    cell_eq_false_of_lt (t + j) (-(((u - K) + j : Nat) : Int)) (by omega)
  exact heq.symm.trans hfalse

/-- **Section 3 Proof-Mined Theorem 33e (`0 sorry`, Constructive, `0 Classical.choice`) — Universal Exterior Sub-Diagonal Obstruction to `BandAgree`**:
    For ANY `M`-periodic sub-diagonal `K < u - t` (`M > 0`) that has at least one `true` witness
    `cell (s1 + K) (-s1) = true` at `s1 ≥ t0`, if `t0 ≤ u - K` and `(u - K) + 2 * (M - 1) ≤ W`,
    then `¬ BandAgree W t u`! -/
theorem not_bandAgree_of_periodic_subdiag_true_witness {T P W t u K M t0 s1 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P)
    (hK : K < u - t) (hM : 0 < M)
    (hper : SubdiagPeriodic K M t0)
    (hs1 : t0 ≤ s1)
    (htrue : cell (s1 + K) (-(s1 : Int)) = true)
    (hOnset : t0 ≤ u - K)
    (hW : (u - K) + 2 * (M - 1) ≤ W) :
    ¬ BandAgree W t u := by
  intro hband
  obtain ⟨j, hj, htrue_j⟩ :=
    subdiagPeriodic_exists_true_in_window hM hper hs1 htrue hOnset
  have hfalse_j : cell (((u - K) + j) + K) (-(((u - K) + j : Nat) : Int)) = false :=
    bandAgree_forces_exterior_subdiag_false_on_segment (j := j)
      hcenter ht hu hphase hband hK (by omega)
  rw [htrue_j] at hfalse_j
  contradiction

/-- **Section 3 Proof-Mined Lemma 33f (`0 sorry`, Constructive, `0 Classical.choice`) — Power-of-2 Period Multiple & Common Period for Any Pair `k ≤ k'`**:
    Scaling the period `M` by any power of two `2 ^ d` preserves `SubdiagPeriodic`, so any pair of
    sub-diagonals `k ≤ k'` shares the common period `2 ^ (k' / 2)` and common onset `3 * (2 ^ (k' / 2) - 1)`. -/
theorem subdiagPeriodic_two_pow_mul {k M t0 : Nat}
    (hper : SubdiagPeriodic k M t0) :
    ∀ d : Nat, SubdiagPeriodic k (2 ^ d * M) t0
  | 0 => by simpa using hper
  | d + 1 => by
      have ih := subdiagPeriodic_two_pow_mul hper d
      have hdouble := (subdiagPeriodic_mono_and_double ih (Nat.le_refl _)).2
      have hpow : 2 ^ (d + 1) * M = 2 * (2 ^ d * M) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
      rw [hpow]
      exact hdouble

theorem subdiagPeriodic_common_period_of_le {k k' : Nat} (hle : k ≤ k') :
    SubdiagPeriodic k (2 ^ (k' / 2)) (3 * (2 ^ (k' / 2) - 1)) ∧
    SubdiagPeriodic k' (2 ^ (k' / 2)) (3 * (2 ^ (k' / 2) - 1)) := by
  refine ⟨?_, subdiagPeriodic_explicit_onset_two_pow_div_two k'⟩
  have hk := subdiagPeriodic_explicit_onset_two_pow_div_two k
  have hdiv_le : k / 2 ≤ k' / 2 := Nat.div_le_div_right hle
  have hm := subdiagPeriodic_two_pow_mul hk (k' / 2 - k / 2)
  have hpow : 2 ^ (k' / 2 - k / 2) * 2 ^ (k / 2) = 2 ^ (k' / 2) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hpow] at hm
  have hpow_le : 2 ^ (k / 2) ≤ 2 ^ (k' / 2) := Nat.pow_le_pow_right (by omega) hdiv_le
  exact (subdiagPeriodic_mono_and_double hm (by omega)).1

/-- **Section 3 Proof-Mined Theorem 33g (`0 sorry`, Constructive, `0 Classical.choice`) — Finite `BandAgree` Window Forces Infinite Sub-Diagonal Synchronization**:
    Under a `P`-periodic center at phase-aligned times `T ≤ t ≤ u` (`t % P = u % P`),
    for any `k < t`, if `3 * (2 ^ ((k + (u - t)) / 2) - 1) ≤ t - k` and
    `(t - k) + 2 * (2 ^ ((k + (u - t)) / 2) - 1) ≤ W`, then `BandAgree W t u` forces sub-diagonal `k`
    and sub-diagonal `k + (u - t)` to be **identical for ALL** `s ≥ t - k`! -/
theorem bandAgree_synchronizes_subdiag_pair_forever {T P W t u k : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t ≤ u) (hphase : t % P = u % P)
    (hband : BandAgree W t u)
    (hkt : k < t)
    (hOnset : 3 * (2 ^ ((k + (u - t)) / 2) - 1) ≤ t - k)
    (hW : (t - k) + 2 * (2 ^ ((k + (u - t)) / 2) - 1) ≤ W) :
    ∀ s : Nat, t - k ≤ s →
      cell (s + k) (-(s : Int)) = cell (s + (k + (u - t))) (-(s : Int)) := by
  have hle : k ≤ k + (u - t) := by omega
  have hcomm := subdiagPeriodic_common_period_of_le hle
  have hM : 0 < 2 ^ ((k + (u - t)) / 2) := Nat.two_pow_pos _
  apply subdiagPeriodic_all_ge_of_window_eq hM hcomm.1 hcomm.2 hOnset
  intro j hj
  exact bandAgree_forces_subdiag_eq_on_segment (k := k) (j := j)
    hcenter ht htu hphase hband (by omega) (by omega) (by omega)

/-- **Section 3 Proof-Mined Corollary 33h (`0 sorry`, Constructive, `0 Classical.choice`) — Any Future Sub-Diagonal Discrepancy Refutes `BandAgree`**:
    If sub-diagonal `k` and sub-diagonal `k + (u - t)` disagree at **any single step** `s1 ≥ t - k`
    (where `t - k ≥ 3 * (2 ^ ((k + (u - t)) / 2) - 1)`), then `¬ BandAgree W t u` whenever
    `(t - k) + 2 * (2 ^ ((k + (u - t)) / 2) - 1) ≤ W`! -/
theorem not_bandAgree_of_subdiag_pair_discrepancy {T P W t u k s1 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t ≤ u) (hphase : t % P = u % P)
    (hkt : k < t)
    (hOnset : 3 * (2 ^ ((k + (u - t)) / 2) - 1) ≤ t - k)
    (hW : (t - k) + 2 * (2 ^ ((k + (u - t)) / 2) - 1) ≤ W)
    (hs1 : t - k ≤ s1)
    (hdisc : cell (s1 + k) (-(s1 : Int)) ≠ cell (s1 + (k + (u - t))) (-(s1 : Int))) :
    ¬ BandAgree W t u := by
  intro hband
  exact hdisc (bandAgree_synchronizes_subdiag_pair_forever
    hcenter ht htu hphase hband hkt hOnset hW s1 hs1)

/-- **Section 3 Proof-Mined Theorem 33i (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 13th Left Sub-Diagonal Period-4 Law (`t ≥ 3`)**:
    For all `t ≥ 3`, `cell (t + 13) (-t) = decide (t % 4 ≠ 2)` (`true, true, false, true` mod 4). -/
theorem cell_thirteenth_left_subdiag_closed_form_of_ge_three (t : Nat) (ht : 3 ≤ t) :
    cell (t + 13) (-(t : Int)) = decide (t % 4 ≠ 2) := by
  have hstep : ∀ (u : Nat), 3 ≤ u →
      cell (u + 13) (-(u : Int)) =
        rule (decide ((u + 1) % 4 = 3))
             (decide (u % 4 ≠ 0))
             (cell ((u - 1) + 13) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 13 : Nat) = ((u - 1) + 1) + (11 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 11 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_eleventh_left_subdiag_closed_form (u + 1),
        cell_twelfth_left_subdiag_closed_form_of_ge_three u hu]
  have hmod3 : ∀ (u : Nat), 3 ≤ u → u % 4 = 3 → cell (u + 13) (-(u : Int)) = true := by
    intro u hu hm3
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 3) := by omega
    have hM : u % 4 ≠ 0 := by omega
    simp [hL, hM]
    cases cell ((u - 1) + 13) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod1 : ∀ (u : Nat), 3 ≤ u → u % 4 = 1 → cell (u + 13) (-(u : Int)) = true := by
    intro u hu hm1
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 3) := by omega
    have hM : u % 4 ≠ 0 := by omega
    simp [hL, hM]
    cases cell ((u - 1) + 13) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod2 : ∀ (u : Nat), 3 ≤ u → u % 4 = 2 → cell (u + 13) (-(u : Int)) = false := by
    intro u hu hm2
    rw [hstep u hu]
    have hL : (u + 1) % 4 = 3 := by omega
    have hM : u % 4 ≠ 0 := by omega
    simp [hL, hM]
    cases cell ((u - 1) + 13) (-((u - 1 : Nat) : Int)) <;> rfl
  by_cases hm3 : t % 4 = 3
  · rw [hmod3 t ht hm3]
    simp [hm3]
  · by_cases hm1 : t % 4 = 1
    · rw [hmod1 t ht hm1]
      simp [hm1]
    · by_cases hm2 : t % 4 = 2
      · rw [hmod2 t ht hm2]
        simp [hm2]
      · have hm0 : t % 4 = 0 := by omega
        have hR : cell ((t - 1) + 13) (-((t - 1 : Nat) : Int)) = true :=
          hmod3 (t - 1) (by omega) (by omega)
        rw [hstep t ht, hR]
        have hL : ¬ ((t + 1) % 4 = 3) := by omega
        simp [hL, hm0]
        rfl

/-- **Section 3 Proof-Mined Theorem 33j (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 14th Left Sub-Diagonal Period-4 Law (`t ≥ 6`)**:
    For all `t ≥ 6`, `cell (t + 14) (-t) = decide (t % 4 = 2 ∨ t % 4 = 3)` (`false, false, true, true` mod 4). -/
theorem cell_fourteenth_left_subdiag_closed_form_of_ge_six (t : Nat) (ht : 6 ≤ t) :
    cell (t + 14) (-(t : Int)) = decide (t % 4 = 2 ∨ t % 4 = 3) := by
  have hstep : ∀ (u : Nat), 3 ≤ u →
      cell (u + 14) (-(u : Int)) =
        rule (decide ((u + 1) % 4 ≠ 0))
             (decide (u % 4 ≠ 2))
             (cell ((u - 1) + 14) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 14 : Nat) = ((u - 1) + 1) + (12 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 12 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_twelfth_left_subdiag_closed_form_of_ge_three (u + 1) (by omega),
        cell_thirteenth_left_subdiag_closed_form_of_ge_three u hu]
  have hmod0 : ∀ (u : Nat), 3 ≤ u → u % 4 = 0 → cell (u + 14) (-(u : Int)) = false := by
    intro u hu hm0
    rw [hstep u hu]
    have hL : (u + 1) % 4 ≠ 0 := by omega
    have hM : u % 4 ≠ 2 := by omega
    simp [hL, hM]
    cases cell ((u - 1) + 14) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod1 : ∀ (u : Nat), 3 ≤ u → u % 4 = 1 → cell (u + 14) (-(u : Int)) = false := by
    intro u hu hm1
    rw [hstep u hu]
    have hL : (u + 1) % 4 ≠ 0 := by omega
    have hM : u % 4 ≠ 2 := by omega
    simp [hL, hM]
    cases cell ((u - 1) + 14) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod3 : ∀ (u : Nat), 3 ≤ u → u % 4 = 3 → cell (u + 14) (-(u : Int)) = true := by
    intro u hu hm3
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 ≠ 0) := by omega
    have hM : u % 4 ≠ 2 := by omega
    simp [hL, hM]
    cases cell ((u - 1) + 14) (-((u - 1 : Nat) : Int)) <;> rfl
  by_cases hm0 : t % 4 = 0
  · rw [hmod0 t (by omega) hm0]
    simp [hm0]
  · by_cases hm1 : t % 4 = 1
    · rw [hmod1 t (by omega) hm1]
      simp [hm1]
    · by_cases hm3 : t % 4 = 3
      · rw [hmod3 t (by omega) hm3]
        simp [hm3]
      · have hm2 : t % 4 = 2 := by omega
        have hR : cell ((t - 1) + 14) (-((t - 1 : Nat) : Int)) = false :=
          hmod1 (t - 1) (by omega) (by omega)
        rw [hstep t (by omega), hR]
        have hL : (t + 1) % 4 ≠ 0 := by omega
        simp [hL, hm2]
        rfl

/-- **Section 3 Proof-Mined Theorem 33k (`0 sorry`, Constructive, `0 Classical.choice`) — Disjoint-Zero Pair Law for 12th and 13th Sub-Diagonals (`16 ≤ u`)**:
    Because the 12th left sub-diagonal is only `false` at `(u - 12) % 4 = 0` (`u % 4 = 0`) and the
    13th left sub-diagonal is only `false` at `(u - 13) % 4 = 2` (`u % 4 = 3`), at least one of
    `cell u (-(u - 12))` and `cell u (-(u - 13))` is guaranteed to be `true` for EVERY `u ≥ 16`! -/
theorem cell_twelfth_or_thirteenth_left_subdiag_true_of_ge_sixteen {u : Nat} (hu16 : 16 ≤ u) :
    cell u (-((u - 12 : Nat) : Int)) = true ∨
    cell u (-((u - 13 : Nat) : Int)) = true := by
  by_cases hm0 : (u - 12) % 4 = 0
  · right
    have hu_eq : u = (u - 13) + 13 := by omega
    have hsub := cell_thirteenth_left_subdiag_closed_form_of_ge_three (u - 13) (by omega)
    rw [← hu_eq] at hsub
    rw [hsub]
    have hne2 : (u - 13) % 4 ≠ 2 := by omega
    simp [hne2]
  · left
    have hu_eq : u = (u - 12) + 12 := by omega
    have hsub := cell_twelfth_left_subdiag_closed_form_of_ge_three (u - 12) (by omega)
    rw [← hu_eq] at hsub
    rw [hsub]
    simp [hm0]

/-- **Section 3 Proof-Mined Theorem 33l (`0 sorry`, Constructive, `0 Classical.choice`) — `(u - 12)` Subcone Non-Agreement via 12th/13th Disjoint-Zero Pair (`t + 13 < u`)**:
    For ANY `t, u : Nat` with `t + 13 < u` and `16 ≤ u`, `BandAgree (u - 12) t u` is impossible! -/
theorem not_bandAgree_sub_twelve_of_lt_sub_thirteen {t u : Nat}
    (hgt13 : t + 13 < u) (hu16 : 16 ≤ u) :
    ¬ BandAgree (u - 12) t u := by
  intro hband
  rcases cell_twelfth_or_thirteenth_left_subdiag_true_of_ge_sixteen hu16 with h12 | h13
  · have heq := hband (u - 13) (by omega)
    have hidx : -((u - 13 + 1 : Nat) : Int) = -((u - 12 : Nat) : Int) := by omega
    rw [hidx, h12] at heq
    have hfalse := cell_eq_false_of_lt t (-((u - 12 : Nat) : Int)) (by omega)
    rw [hfalse] at heq
    contradiction
  · have heq := hband (u - 14) (by omega)
    have hidx : -((u - 14 + 1 : Nat) : Int) = -((u - 13 : Nat) : Int) := by omega
    rw [hidx, h13] at heq
    have hfalse := cell_eq_false_of_lt t (-((u - 13 : Nat) : Int)) (by omega)
    rw [hfalse] at heq
    contradiction

/-- **Section 3 Proof-Mined Corollary 33m (`0 sorry`, Constructive) — Subcone `BandCollision` Extraction from Exterior Periodic Sub-Diagonal Witness**:
    For any `M`-periodic sub-diagonal `K < u - t` (`M > 0`) with a `true` witness at `s1 ≥ t0`
    and `t0 ≤ u - K`, any `BandAgree W t u` produces an exact `BandCollision T P d t u` at depth
    `W ≤ d < (u - K) + 2 * (M - 1)`. -/
theorem bandCollision_of_periodic_subdiag_true_witness {T P W t u K M t0 s1 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P)
    (hK : K < u - t) (hM : 0 < M)
    (hper : SubdiagPeriodic K M t0)
    (hs1 : t0 ≤ s1)
    (htrue : cell (s1 + K) (-(s1 : Int)) = true)
    (hOnset : t0 ≤ u - K)
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d < (u - K) + 2 * (M - 1) ∧ BandCollision T P d t u := by
  have hnot : ¬ BandAgree ((u - K) + 2 * (M - 1)) t u :=
    not_bandAgree_of_periodic_subdiag_true_witness
      hcenter ht hu hphase hK hM hper hs1 htrue hOnset (Nat.le_refl _)
  obtain ⟨d, hd_lt, hband_d, hne_d⟩ :=
    exists_minimal_discrepancy_of_not_bandAgree ((u - K) + 2 * (M - 1)) hnot
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  exact ⟨d, hWd, hd_lt, ⟨ht, hu, hphase, hband_d, hne_d⟩⟩

/-- **Section 3 Proof-Mined Corollary 33n (`0 sorry`, Constructive) — Subcone `BandCollision` Extraction from Any Future Sub-Diagonal Pair Discrepancy**:
    Whenever sub-diagonal `k < t` and sub-diagonal `k + (u - t)` disagree at any future step
    `s1 ≥ t - k ≥ 3 * (2 ^ ((k + (u - t)) / 2) - 1)`, any `BandAgree W t u` produces an exact
    `BandCollision T P d t u` at depth `W ≤ d < (t - k) + 2 * (2 ^ ((k + (u - t)) / 2) - 1)`. -/
theorem bandCollision_of_subdiag_pair_discrepancy {T P W t u k s1 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t ≤ u) (hphase : t % P = u % P)
    (hkt : k < t)
    (hOnset : 3 * (2 ^ ((k + (u - t)) / 2) - 1) ≤ t - k)
    (hs1 : t - k ≤ s1)
    (hdisc : cell (s1 + k) (-(s1 : Int)) ≠ cell (s1 + (k + (u - t))) (-(s1 : Int)))
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d < (t - k) + 2 * (2 ^ ((k + (u - t)) / 2) - 1) ∧ BandCollision T P d t u := by
  have hu : T ≤ u := by omega
  have hnot : ¬ BandAgree ((t - k) + 2 * (2 ^ ((k + (u - t)) / 2) - 1)) t u :=
    not_bandAgree_of_subdiag_pair_discrepancy
      hcenter ht htu hphase hkt hOnset (Nat.le_refl _) hs1 hdisc
  obtain ⟨d, hd_lt, hband_d, hne_d⟩ :=
    exists_minimal_discrepancy_of_not_bandAgree ((t - k) + 2 * (2 ^ ((k + (u - t)) / 2) - 1)) hnot
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  exact ⟨d, hWd, hd_lt, ⟨ht, hu, hphase, hband_d, hne_d⟩⟩

/-- **Section 3 Proof-Mined Theorem 33o (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 15th Left Sub-Diagonal Period-4 Law (`t ≥ 6`)**:
    For all `t ≥ 6`, `cell (t + 15) (-t) = decide (t % 4 = 0 ∨ t % 4 = 1)` (`true, true, false, false` mod 4),
    matching the 8th left sub-diagonal and the bitwise negation of the 14th left sub-diagonal! -/
theorem cell_fifteenth_left_subdiag_closed_form_of_ge_six (t : Nat) (ht : 6 ≤ t) :
    cell (t + 15) (-(t : Int)) = decide (t % 4 = 0 ∨ t % 4 = 1) := by
  have hstep : ∀ (u : Nat), 6 ≤ u →
      cell (u + 15) (-(u : Int)) =
        rule (decide ((u + 1) % 4 ≠ 2))
             (decide (u % 4 = 2 ∨ u % 4 = 3))
             (cell ((u - 1) + 15) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 15 : Nat) = ((u - 1) + 1) + (13 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 13 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_thirteenth_left_subdiag_closed_form_of_ge_three (u + 1) (by omega),
        cell_fourteenth_left_subdiag_closed_form_of_ge_six u hu]
  have hmod2 : ∀ (u : Nat), 6 ≤ u → u % 4 = 2 → cell (u + 15) (-(u : Int)) = false := by
    intro u hu hm2
    rw [hstep u hu]
    have hL : (u + 1) % 4 ≠ 2 := by omega
    simp [hL, hm2]
    cases cell ((u - 1) + 15) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod3 : ∀ (u : Nat), 6 ≤ u → u % 4 = 3 → cell (u + 15) (-(u : Int)) = false := by
    intro u hu hm3
    rw [hstep u hu]
    have hL : (u + 1) % 4 ≠ 2 := by omega
    simp [hL, hm3]
    cases cell ((u - 1) + 15) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod0 : ∀ (u : Nat), 6 ≤ u → u % 4 = 0 → cell (u + 15) (-(u : Int)) = true := by
    intro u hu hm0
    have hR : cell ((u - 1) + 15) (-((u - 1 : Nat) : Int)) = false :=
      hmod3 (u - 1) (by omega) (by omega)
    rw [hstep u hu, hR]
    have hL : (u + 1) % 4 ≠ 2 := by omega
    have hM : ¬ (u % 4 = 2 ∨ u % 4 = 3) := by omega
    simp [hL, hM]
    rfl
  by_cases hm2 : t % 4 = 2
  · rw [hmod2 t ht hm2]
    simp [hm2]
  · by_cases hm3 : t % 4 = 3
    · rw [hmod3 t ht hm3]
      simp [hm3]
    · by_cases hm0 : t % 4 = 0
      · rw [hmod0 t ht hm0]
        simp [hm0]
      · have hm1 : t % 4 = 1 := by omega
        have hR : cell ((t - 1) + 15) (-((t - 1 : Nat) : Int)) = true :=
          hmod0 (t - 1) (by omega) (by omega)
        rw [hstep t ht, hR]
        have hL : ¬ ((t + 1) % 4 ≠ 2) := by omega
        simp [hL, hm1]
        rfl

/-- **Section 3 Proof-Mined Corollary 33p (`0 sorry`, Constructive, `0 Classical.choice`) — 15th Sub-Diagonal Equals 8th Sub-Diagonal and Negated 14th Sub-Diagonal (`t ≥ 6`)**:
    For all `t ≥ 6`:
    1. `cell (t + 15) (-t) = cell (t + 8) (-t)` (exact 7-sub-diagonal recurrence), and
    2. `cell (t + 15) (-t) = !(cell (t + 14) (-t))` (exact bitwise complementation). -/
theorem cell_fifteenth_eq_eighth_and_neg_fourteenth_of_ge_six (t : Nat) (ht : 6 ≤ t) :
    cell (t + 15) (-(t : Int)) = cell (t + 8) (-(t : Int)) ∧
    cell (t + 15) (-(t : Int)) = !(cell (t + 14) (-(t : Int))) := by
  rw [cell_fifteenth_left_subdiag_closed_form_of_ge_six t ht,
      cell_eighth_left_subdiag_closed_form t,
      cell_fourteenth_left_subdiag_closed_form_of_ge_six t ht]
  refine ⟨rfl, ?_⟩
  by_cases hm0 : t % 4 = 0
  · simp [hm0]
  · by_cases hm1 : t % 4 = 1
    · simp [hm1]
    · by_cases hm2 : t % 4 = 2
      · simp [hm2]
      · have hm3 : t % 4 = 3 := by omega
        simp [hm3]

/-- **Section 3 Proof-Mined Theorem 33q (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 16th Left Sub-Diagonal Period-4 Law (`t ≥ 8`)**:
    For all `t ≥ 8`, `cell (t + 16) (-t) = decide (t % 4 ≠ 1)` (`true, false, true, true` mod 4). -/
theorem cell_sixteenth_left_subdiag_closed_form_of_ge_eight (t : Nat) (ht : 8 ≤ t) :
    cell (t + 16) (-(t : Int)) = decide (t % 4 ≠ 1) := by
  have hstep : ∀ (u : Nat), 6 ≤ u →
      cell (u + 16) (-(u : Int)) =
        rule (decide ((u + 1) % 4 = 2 ∨ (u + 1) % 4 = 3))
             (decide (u % 4 = 0 ∨ u % 4 = 1))
             (cell ((u - 1) + 16) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 16 : Nat) = ((u - 1) + 1) + (14 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 14 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_fourteenth_left_subdiag_closed_form_of_ge_six (u + 1) (by omega),
        cell_fifteenth_left_subdiag_closed_form_of_ge_six u hu]
  have hmod0 : ∀ (u : Nat), 6 ≤ u → u % 4 = 0 → cell (u + 16) (-(u : Int)) = true := by
    intro u hu hm0
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 2 ∨ (u + 1) % 4 = 3) := by omega
    simp [hL, hm0]
    cases cell ((u - 1) + 16) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod1 : ∀ (u : Nat), 6 ≤ u → u % 4 = 1 → cell (u + 16) (-(u : Int)) = false := by
    intro u hu hm1
    rw [hstep u hu]
    have hL : (u + 1) % 4 = 2 := by omega
    simp [hL, hm1]
    cases cell ((u - 1) + 16) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod2 : ∀ (u : Nat), 7 ≤ u → u % 4 = 2 → cell (u + 16) (-(u : Int)) = true := by
    intro u hu hm2
    have hR : cell ((u - 1) + 16) (-((u - 1 : Nat) : Int)) = false :=
      hmod1 (u - 1) (by omega) (by omega)
    rw [hstep u (by omega), hR]
    have hL : (u + 1) % 4 = 3 := by omega
    have hM : ¬ (u % 4 = 0 ∨ u % 4 = 1) := by omega
    simp [hL, hM]
    rfl
  by_cases hm0 : t % 4 = 0
  · rw [hmod0 t (by omega) hm0]
    simp [hm0]
  · by_cases hm1 : t % 4 = 1
    · rw [hmod1 t (by omega) hm1]
      simp [hm1]
    · by_cases hm2 : t % 4 = 2
      · rw [hmod2 t (by omega) hm2]
        simp [hm2]
      · have hm3 : t % 4 = 3 := by omega
        have hR : cell ((t - 1) + 16) (-((t - 1 : Nat) : Int)) = true :=
          hmod2 (t - 1) (by omega) (by omega)
        rw [hstep t (by omega), hR]
        have hL : ¬ ((t + 1) % 4 = 2 ∨ (t + 1) % 4 = 3) := by omega
        simp [hL, hm3]
        rfl

/-- **Section 3 Proof-Mined Theorem 33r (`0 sorry`, Constructive, `0 Classical.choice`) — Disjoint-Zero Pair Law for 14th and 16th Sub-Diagonals (`24 ≤ u`)**:
    For EVERY `u ≥ 24`, at least one of `cell u (-(u - 14))` and `cell u (-(u - 16))` is `true`! -/
theorem cell_fourteenth_or_sixteenth_left_subdiag_true_of_ge_twenty_four {u : Nat} (hu24 : 24 ≤ u) :
    cell u (-((u - 14 : Nat) : Int)) = true ∨
    cell u (-((u - 16 : Nat) : Int)) = true := by
  by_cases hm1 : (u - 16) % 4 = 1
  · left
    have hu_eq : u = (u - 14) + 14 := by omega
    have hsub := cell_fourteenth_left_subdiag_closed_form_of_ge_six (u - 14) (by omega)
    rw [← hu_eq] at hsub
    rw [hsub]
    have hm3 : (u - 14) % 4 = 3 := by omega
    simp [hm3]
  · right
    have hu_eq : u = (u - 16) + 16 := by omega
    have hsub := cell_sixteenth_left_subdiag_closed_form_of_ge_eight (u - 16) (by omega)
    rw [← hu_eq] at hsub
    rw [hsub]
    simp [hm1]

/-- **Section 3 Proof-Mined Theorem 33s (`0 sorry`, Constructive, `0 Classical.choice`) — `(u - 14)` Subcone Non-Agreement via 14th/16th Disjoint-Zero Pair (`t + 16 < u`)**:
    For ANY `t, u : Nat` with `t + 16 < u` and `24 ≤ u`, `BandAgree (u - 14) t u` is impossible! -/
theorem not_bandAgree_sub_fourteen_of_lt_sub_sixteen {t u : Nat}
    (hgt16 : t + 16 < u) (hu24 : 24 ≤ u) :
    ¬ BandAgree (u - 14) t u := by
  intro hband
  rcases cell_fourteenth_or_sixteenth_left_subdiag_true_of_ge_twenty_four hu24 with h14 | h16
  · have heq := hband (u - 15) (by omega)
    have hidx : -((u - 15 + 1 : Nat) : Int) = -((u - 14 : Nat) : Int) := by omega
    rw [hidx, h14] at heq
    have hfalse := cell_eq_false_of_lt t (-((u - 14 : Nat) : Int)) (by omega)
    rw [hfalse] at heq
    contradiction
  · have heq := hband (u - 17) (by omega)
    have hidx : -((u - 17 + 1 : Nat) : Int) = -((u - 16 : Nat) : Int) := by omega
    rw [hidx, h16] at heq
    have hfalse := cell_eq_false_of_lt t (-((u - 16 : Nat) : Int)) (by omega)
    rw [hfalse] at heq
    contradiction

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1f. Universal Zero-Wall Characterization & One-Shield OR-Latch Law (`0 sorryAx`, `0 Classical.choice`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Section 3 Proof-Mined Theorem 34a (`0 sorry`, Constructive, `0 Classical.choice`) — All-Zero Sub-Diagonal Forces Parent Shift Equality**:
    If sub-diagonal `K + 2` is identically `false` for all `u ≥ t0`, then for all `s ≥ t0` its
    left and middle parents are equal (`cell ((s + 2) + K) (-(s + 2)) = cell ((s + 1) + (K + 1)) (-(s + 1))`). -/
theorem all_zero_subdiag_forces_parent_shift_eq {K t0 : Nat}
    (hzero : ∀ u : Nat, t0 ≤ u → cell (u + (K + 2)) (-(u : Int)) = false) :
    ∀ s : Nat, t0 ≤ s →
      cell ((s + 2) + K) (-((s + 2 : Nat) : Int)) =
      cell ((s + 1) + (K + 1)) (-((s + 1 : Nat) : Int)) := by
  intro s hs
  have hrule := subdiag_step_eq_rule K s
  rw [hzero (s + 1) (by omega), hzero s hs] at hrule
  revert hrule
  cases cell ((s + 2) + K) (-((s + 2 : Nat) : Int)) <;>
    cases cell ((s + 1) + (K + 1)) (-((s + 1 : Nat) : Int)) <;> decide

/-- **Section 3 Proof-Mined Theorem 34b (`0 sorry`, Constructive, `0 Classical.choice`) — Parent Shift Equality Annihilates Sub-Diagonal `K + 2` to `false`**:
    Conversely, if `cell ((s + 2) + K) (-(s + 2)) = cell ((s + 1) + (K + 1)) (-(s + 1))` holds for
    all `s ≥ t0` and either `cell (t0 + (K + 2)) (-t0) = false` or `cell ((t0 + 1) + (K + 1)) (-(t0 + 1)) = true`,
    then `rule p p r` annihilates sub-diagonal `K + 2` to `false` for ALL `u ≥ t0 + 1`! -/
theorem parent_shift_eq_annihilates_subdiag_to_false {K t0 : Nat}
    (hshift : ∀ s : Nat, t0 ≤ s →
      cell ((s + 2) + K) (-((s + 2 : Nat) : Int)) =
      cell ((s + 1) + (K + 1)) (-((s + 1 : Nat) : Int)))
    (hinit : cell (t0 + (K + 2)) (-(t0 : Int)) = false ∨
             cell ((t0 + 1) + (K + 1)) (-((t0 + 1 : Nat) : Int)) = true) :
    ∀ u : Nat, t0 + 1 ≤ u → cell (u + (K + 2)) (-(u : Int)) = false := by
  have hbase : cell ((t0 + 1) + (K + 2)) (-((t0 + 1 : Nat) : Int)) = false := by
    rw [subdiag_step_eq_rule K t0, hshift t0 (Nat.le_refl _)]
    rcases hinit with h0 | h1
    · rw [h0]
      cases cell ((t0 + 1) + (K + 1)) (-((t0 + 1 : Nat) : Int)) <;> rfl
    · rw [h1]
      cases cell (t0 + (K + 2)) (-(t0 : Int)) <;> rfl
  have hind : ∀ j : Nat,
      cell (((t0 + 1) + j) + (K + 2)) (-(((t0 + 1) + j : Nat) : Int)) = false := by
    intro j
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
        have hid : (t0 + 1) + (j + 1) = ((t0 + 1) + j) + 1 := by omega
        rw [hid, subdiag_step_eq_rule K ((t0 + 1) + j),
            hshift ((t0 + 1) + j) (by omega), ih]
        cases cell ((((t0 + 1) + j) + 1) + (K + 1)) (-((((t0 + 1) + j) + 1 : Nat) : Int)) <;> rfl
  intro u hu
  have hdecomp : (t0 + 1) + (u - (t0 + 1)) = u := by omega
  simpa only [hdecomp] using hind (u - (t0 + 1))

/-- **Section 3 Proof-Mined Theorem 34c (`0 sorry`, Constructive, `0 Classical.choice`) — Universal Zero-Wall to One-Shield Monotone OR-Latch**:
    Whenever sub-diagonal `K` is `false` for `s + 2` (`s ≥ t0`), `rule false q r = q || r` turns
    sub-diagonal `K + 2` into a monotone OR-latch: once either `K + 1` at `s0 + 1` or `K + 2` at `s0`
    is `true` (`s0 ≥ t0`), sub-diagonal `K + 2` latches to `true` for ALL `u ≥ s0 + 1`! -/
theorem all_zero_subdiag_latches_plus_two_to_true {K t0 s0 : Nat}
    (hzero : ∀ s : Nat, t0 ≤ s → cell ((s + 2) + K) (-((s + 2 : Nat) : Int)) = false)
    (hs0 : t0 ≤ s0)
    (hinit : cell ((s0 + 1) + (K + 1)) (-((s0 + 1 : Nat) : Int)) = true ∨
             cell (s0 + (K + 2)) (-(s0 : Int)) = true) :
    ∀ u : Nat, s0 + 1 ≤ u → cell (u + (K + 2)) (-(u : Int)) = true := by
  have hbase : cell ((s0 + 1) + (K + 2)) (-((s0 + 1 : Nat) : Int)) = true := by
    rw [subdiag_step_eq_rule K s0, hzero s0 hs0]
    rcases hinit with h1 | h2
    · rw [h1]
      cases cell (s0 + (K + 2)) (-(s0 : Int)) <;> rfl
    · rw [h2]
      cases cell ((s0 + 1) + (K + 1)) (-((s0 + 1 : Nat) : Int)) <;> rfl
  have hind : ∀ j : Nat,
      cell (((s0 + 1) + j) + (K + 2)) (-(((s0 + 1) + j : Nat) : Int)) = true := by
    intro j
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
        have hid : (s0 + 1) + (j + 1) = ((s0 + 1) + j) + 1 := by omega
        rw [hid, subdiag_step_eq_rule K ((s0 + 1) + j),
            hzero ((s0 + 1) + j) (by omega), ih]
        cases cell ((((s0 + 1) + j) + 1) + (K + 1)) (-((((s0 + 1) + j) + 1 : Nat) : Int)) <;> rfl
  intro u hu
  have hdecomp : (s0 + 1) + (u - (s0 + 1)) = u := by omega
  simpa only [hdecomp] using hind (u - (s0 + 1))

/-- **Section 3 Proof-Mined Theorem 34d (`0 sorry`, Constructive, `0 Classical.choice`) — Strict Period Doubling Automatically Generates an All-`true` Shielding Wall at `k + 3` and Negated Shift at `k + 4`**:
    Whenever sub-diagonal `k` is `M`-periodic from `t0`, sub-diagonal `k + 1` is `false` for `s + 1` (`s ≥ t0`),
    and sub-diagonal `k + 2` undergoes strict period doubling (`xor (cell ((t0 + M) + (k + 2)) ...) (cell (t0 + (k + 2)) ...) = true`),
    then for ALL `u ≥ t0 + M + 1`:
    1. Sub-diagonal `k + 3` is **identically `true`** (`cell (u + (k + 3)) (-u) = true`, forming a permanent period-1 `1`-shielding wall, unifying `k = 4` and `k = 9`!), and
    2. Sub-diagonal `k + 4` is the exact negated `+1`-shift of sub-diagonal `k + 2`
       (`cell ((u + 1) + (k + 4)) (-(u + 1)) = !(cell ((u + 2) + (k + 2)) (-(u + 2)))`)! -/
theorem strict_period_doubling_forces_all_true_and_neg_shift {k M t0 : Nat}
    (hk : SubdiagPeriodic k M t0)
    (hzero : ∀ s : Nat, t0 ≤ s →
      cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false)
    (hstrict : xor (cell ((t0 + M) + (k + 2)) (-((t0 + M : Nat) : Int)))
                   (cell (t0 + (k + 2)) (-(t0 : Int))) = true) :
    (∀ u : Nat, t0 + M + 1 ≤ u → cell (u + (k + 3)) (-(u : Int)) = true) ∧
    (∀ u : Nat, t0 + M ≤ u →
      cell ((u + 1) + (k + 4)) (-((u + 1 : Nat) : Int)) =
        !(cell ((u + 2) + (k + 2)) (-((u + 2 : Nat) : Int)))) := by
  have hdelta_step : ∀ s : Nat, t0 ≤ s →
      xor (cell (((s + 1) + M) + (k + 2)) (-(((s + 1) + M : Nat) : Int)))
          (cell ((s + 1) + (k + 2)) (-((s + 1 : Nat) : Int))) =
      xor (cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)))
          (cell (s + (k + 2)) (-(s : Int))) := by
    intro s hs
    have hid1 : (s + 1) + M = (s + M) + 1 := by omega
    rw [hid1, subdiag_step_eq_rule k (s + M), subdiag_step_eq_rule k s]
    have hL : cell ((s + M + 2) + k) (-((s + M + 2 : Nat) : Int)) =
        cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) := by
      have hidL : s + M + 2 = (s + 2) + M := by omega
      rw [hidL]
      exact hk (s + 2) (by omega)
    rw [hL, hzero (s + M) (by omega), hzero s hs]
    cases cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) <;>
      cases cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)) <;>
      cases cell (s + (k + 2)) (-(s : Int)) <;> rfl
  have hzero2 : ∀ s : Nat, t0 ≤ s →
      cell ((s + 2) + (k + 1)) (-((s + 2 : Nat) : Int)) = false := by
    intro s hs
    have hid : s + 2 = (s + 1) + 1 := by omega
    rw [hid]
    exact hzero (s + 1) (by omega)
  have htrue3 : ∀ u : Nat, t0 + M + 1 ≤ u → cell (u + (k + 3)) (-(u : Int)) = true := by
    intro u hu
    cases hval : cell ((t0 + 1) + (k + 2)) (-((t0 + 1 : Nat) : Int)) with
    | true =>
        exact all_zero_subdiag_latches_plus_two_to_true (K := k + 1)
          hzero2 (Nat.le_refl t0) (Or.inl hval) u (by omega)
    | false =>
        have htrueM : cell (((t0 + M) + 1) + (k + 2)) (-(((t0 + M) + 1 : Nat) : Int)) = true := by
          have hj := hdelta_step t0 (Nat.le_refl t0)
          have hid : (t0 + M) + 1 = (t0 + 1) + M := by omega
          rw [hid]
          rw [hval, hstrict] at hj
          revert hj
          cases cell (((t0 + 1) + M) + (k + 2)) (-(((t0 + 1) + M : Nat) : Int)) <;> decide
        exact all_zero_subdiag_latches_plus_two_to_true (K := k + 1)
          hzero2 (by omega) (Or.inl htrueM) u (by omega)
  refine ⟨htrue3, ?_⟩
  intro u hu
  have hrule := subdiag_step_eq_rule (k + 2) u
  have hmid : cell ((u + 1) + (k + 3)) (-((u + 1 : Nat) : Int)) = true :=
    htrue3 (u + 1) (by omega)
  have hid4 : (k + 2) + 2 = k + 4 := by omega
  have hid3 : (k + 2) + 1 = k + 3 := by omega
  rw [hid4, hid3, hmid] at hrule
  rw [hrule]
  cases cell ((u + 2) + (k + 2)) (-((u + 2 : Nat) : Int)) <;>
    cases cell (u + (k + 4)) (-(u : Int)) <;> rfl

/-- **Section 3 Proof-Mined Lemma 34e (`0 sorry`, Constructive, `0 Classical.choice`) — Unconditional 2nd Left Sub-Diagonal Zero Wall (`∀ t : Nat`)**:
    Extending `cell_second_left_subdiag` to `t = 0` (`cell 2 0 = false`): for ALL `t : Nat`,
    `cell (t + 2) (-t) = false`. -/
theorem cell_second_left_subdiag_all (t : Nat) :
    cell (t + 2) (-(t : Int)) = false := by
  cases t with
  | zero => decide
  | succ t => exact cell_second_left_subdiag (t + 1)

/-- **Section 3 Proof-Mined Theorem 34f (`0 sorry`, Constructive, `0 Classical.choice`) — Three-Step Sub-Diagonal Period-Doubling Bound (`(k, k+1) ↦ (k+2, k+3, k+4)`)**:
    For any `M > 0`, if sub-diagonals `k` and `k + 1` are `M`-periodic from `t0`, then ALL THREE
    sub-diagonals `k + 2`, `k + 3`, and `k + 4` are `(2 * M)`-periodic from the explicit onset
    `t0 + 3 * M + 1`! -/
theorem no_three_step_subdiag_period_doubling_explicit_onset {k M t0 : Nat} (hM : 0 < M)
    (hk : SubdiagPeriodic k M t0)
    (hk1 : SubdiagPeriodic (k + 1) M t0) :
    SubdiagPeriodic (k + 2) (2 * M) (t0 + 3 * M + 1) ∧
    SubdiagPeriodic (k + 3) (2 * M) (t0 + 3 * M + 1) ∧
    SubdiagPeriodic (k + 4) (2 * M) (t0 + 3 * M + 1) := by
  rcases exists_lt_true_or_all_false
      (fun r => cell (((t0 + r) + 1) + (k + 1)) (-(((t0 + r) + 1 : Nat) : Int))) M with
    ⟨r, hr, htrue⟩ | hall
  · have hsync2 : SubdiagPeriodic (k + 2) M ((t0 + r) + 1) :=
      synchronizing_subdiag_period_preservation hk hk1 (by omega) htrue
    have hk1_M : SubdiagPeriodic (k + 1) M (t0 + M) :=
      (subdiagPeriodic_mono_and_double hk1 (by omega)).1
    have hk2_M : SubdiagPeriodic (k + 2) M (t0 + M) :=
      (subdiagPeriodic_mono_and_double hsync2 (by omega)).1
    have hstep := no_consecutive_subdiag_period_doubling_explicit_onset hM hk1_M hk2_M
    refine ⟨?_, ?_, ?_⟩
    · exact (subdiagPeriodic_mono_and_double hk2_M (by omega)).2
    · exact (subdiagPeriodic_mono_and_double hstep.1 (by omega)).1
    · exact (subdiagPeriodic_mono_and_double hstep.2 (by omega)).1
  · have hzero : ∀ s : Nat, t0 ≤ s →
        cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false := by
      intro s hs
      have hr : (s - t0) % M < M := Nat.mod_lt (s - t0) hM
      have hdiv : ((s - t0) / M) * M + (s - t0) % M = s - t0 := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hs_eq : s + 1 = ((t0 + (s - t0) % M) + 1) + ((s - t0) / M) * M := by omega
      rw [hs_eq, subdiagPeriodic_shift_mul hk1 ((s - t0) / M) ((t0 + (s - t0) % M) + 1) (by omega)]
      exact hall ((s - t0) % M) hr
    have hdelta_step : ∀ s : Nat, t0 ≤ s →
        xor (cell (((s + 1) + M) + (k + 2)) (-(((s + 1) + M : Nat) : Int)))
            (cell ((s + 1) + (k + 2)) (-((s + 1 : Nat) : Int))) =
        xor (cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)))
            (cell (s + (k + 2)) (-(s : Int))) := by
      intro s hs
      have hid1 : (s + 1) + M = (s + M) + 1 := by omega
      rw [hid1, subdiag_step_eq_rule k (s + M), subdiag_step_eq_rule k s]
      have hL : cell ((s + M + 2) + k) (-((s + M + 2 : Nat) : Int)) =
          cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) := by
        have hidL : s + M + 2 = (s + 2) + M := by omega
        rw [hidL]
        exact hk (s + 2) (by omega)
      rw [hL, hzero (s + M) (by omega), hzero s hs]
      cases cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) <;>
        cases cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)) <;>
        cases cell (s + (k + 2)) (-(s : Int)) <;> rfl
    have hdelta_const : ∀ j : Nat,
        xor (cell (((t0 + j) + M) + (k + 2)) (-(((t0 + j) + M : Nat) : Int)))
            (cell ((t0 + j) + (k + 2)) (-((t0 + j : Nat) : Int))) =
        xor (cell ((t0 + M) + (k + 2)) (-((t0 + M : Nat) : Int)))
            (cell (t0 + (k + 2)) (-(t0 : Int))) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          have hid : t0 + (j + 1) = (t0 + j) + 1 := by omega
          rw [hid, hdelta_step (t0 + j) (by omega), ih]
    cases hstrict : xor (cell ((t0 + M) + (k + 2)) (-((t0 + M : Nat) : Int)))
                        (cell (t0 + (k + 2)) (-(t0 : Int))) with
    | false =>
        have hk2_M : SubdiagPeriodic (k + 2) M t0 := by
          intro t ht
          have hdecomp : t0 + (t - t0) = t := by omega
          have hj := hdelta_const (t - t0)
          rw [hdecomp, hstrict] at hj
          revert hj
          cases cell ((t + M) + (k + 2)) (-((t + M : Nat) : Int)) <;>
            cases cell (t + (k + 2)) (-(t : Int)) <;> decide
        have hstep := no_consecutive_subdiag_period_doubling_explicit_onset hM hk1 hk2_M
        refine ⟨?_, ?_, ?_⟩
        · exact (subdiagPeriodic_mono_and_double hk2_M (by omega)).2
        · exact (subdiagPeriodic_mono_and_double hstep.1 (by omega)).1
        · exact (subdiagPeriodic_mono_and_double hstep.2 (by omega)).1
    | true =>
        have hk2_2M : SubdiagPeriodic (k + 2) (2 * M) t0 :=
          all_zero_subdiag_period_doubling hk hzero
        obtain ⟨htrue3, hneg4⟩ :=
          strict_period_doubling_forces_all_true_and_neg_shift hk hzero hstrict
        refine ⟨(subdiagPeriodic_mono_and_double hk2_2M (by omega)).1, ?_, ?_⟩
        · intro t ht
          rw [htrue3 (t + 2 * M) (by omega), htrue3 t (by omega)]
        · intro t ht
          have ht1 : (t + 2 * M) = ((t - 1) + 2 * M) + 1 := by omega
          have ht2 : t = (t - 1) + 1 := by omega
          have h1 := hneg4 ((t - 1) + 2 * M) (by omega)
          have h2 := hneg4 (t - 1) (by omega)
          rw [← ht1] at h1
          rw [← ht2] at h2
          rw [h1, h2]
          have hid1 : ((t - 1) + 2 * M) + 2 = (t + 1) + 2 * M := by omega
          have hid2 : (t - 1) + 2 = t + 1 := by omega
          rw [hid1, hid2, hk2_2M (t + 1) (by omega)]

/-- **Section 3 Proof-Mined Theorem 34g (`0 sorry`, Constructive, `0 Classical.choice`) — Globally Sharp $2^{\lfloor k / 3 \rfloor}$ Left-Cone Periodicity Theorem**:
    For EVERY `k : Nat`, the `k`-th left sub-diagonal `t ↦ cell (t + k) (-t)` is periodic with
    period `2 ^ (k / 3)` starting at the explicit closed-form depth `4 * (2 ^ (k / 3) - 1)`
    (pure `[propext, Quot.sound]`, zero `Classical.choice`; globally sharp at `k = 0, 1, 2, 3`)! -/
theorem subdiagPeriodic_explicit_onset_two_pow_div_three (k : Nat) :
    SubdiagPeriodic k (2 ^ (k / 3)) (4 * (2 ^ (k / 3) - 1)) := by
  have htriple : ∀ n : Nat,
      SubdiagPeriodic (3 * n) (2 ^ n) (4 * (2 ^ n - 1)) ∧
      SubdiagPeriodic (3 * n + 1) (2 ^ n) (4 * (2 ^ n - 1)) ∧
      SubdiagPeriodic (3 * n + 2) (2 ^ n) (4 * (2 ^ n - 1)) := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · intro t _ht
          change cell (t + 1) (-((t + 1 : Nat) : Int)) = cell t (-(t : Int))
          rw [cell_left_edge (t + 1), cell_left_edge t]
        · intro t _ht
          change cell ((t + 1) + 1) (-((t + 1 : Nat) : Int)) = cell (t + 1) (-(t : Int))
          rw [cell_first_left_subdiag (t + 1), cell_first_left_subdiag t]
        · intro t _ht
          change cell ((t + 1) + 2) (-((t + 1 : Nat) : Int)) = cell (t + 2) (-(t : Int))
          rw [cell_second_left_subdiag_all (t + 1), cell_second_left_subdiag_all t]
    | succ n ih =>
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        have hstep := no_three_step_subdiag_period_doubling_explicit_onset hpos ih.2.1 ih.2.2
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hid0 : 3 * (n + 1) = (3 * n + 1) + 2 := by omega
        have hid1 : 3 * (n + 1) + 1 = (3 * n + 1) + 3 := by omega
        have hid2 : 3 * (n + 1) + 2 = (3 * n + 1) + 4 := by omega
        have honset : 4 * (2 ^ n - 1) + 3 * 2 ^ n + 1 ≤ 4 * (2 * 2 ^ n - 1) := by omega
        rw [hpow, hid2, hid1, hid0]
        exact ⟨(subdiagPeriodic_mono_and_double hstep.1 honset).1,
               (subdiagPeriodic_mono_and_double hstep.2.1 honset).1,
               (subdiagPeriodic_mono_and_double hstep.2.2 honset).1⟩
  have h := htriple (k / 3)
  by_cases hm0 : k % 3 = 0
  · have hk : 3 * (k / 3) = k := by omega
    rw [hk] at h
    exact h.1
  · by_cases hm1 : k % 3 = 1
    · have hk : 3 * (k / 3) + 1 = k := by omega
      rw [hk] at h
      exact h.2.1
    · have hk : 3 * (k / 3) + 2 = k := by omega
      rw [hk] at h
      exact h.2.2

/-- **Section 3 Proof-Mined Lemma 34h (`0 sorry`, Constructive, `0 Classical.choice`) — Sharpened $2^{\lfloor k' / 3 \rfloor}$ Common Period for Any Pair `k ≤ k'`**:
    Any pair of sub-diagonals `k ≤ k'` shares the sharpened common period `2 ^ (k' / 3)` and
    explicit common onset `4 * (2 ^ (k' / 3) - 1)`. -/
theorem subdiagPeriodic_common_period_of_le_div_three {k k' : Nat} (hle : k ≤ k') :
    SubdiagPeriodic k (2 ^ (k' / 3)) (4 * (2 ^ (k' / 3) - 1)) ∧
    SubdiagPeriodic k' (2 ^ (k' / 3)) (4 * (2 ^ (k' / 3) - 1)) := by
  refine ⟨?_, subdiagPeriodic_explicit_onset_two_pow_div_three k'⟩
  have hk := subdiagPeriodic_explicit_onset_two_pow_div_three k
  have hdiv_le : k / 3 ≤ k' / 3 := Nat.div_le_div_right hle
  have hm := subdiagPeriodic_two_pow_mul hk (k' / 3 - k / 3)
  have hpow : 2 ^ (k' / 3 - k / 3) * 2 ^ (k / 3) = 2 ^ (k' / 3) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hpow] at hm
  have hpow_le : 2 ^ (k / 3) ≤ 2 ^ (k' / 3) := Nat.pow_le_pow_right (by omega) hdiv_le
  exact (subdiagPeriodic_mono_and_double hm (by omega)).1

/-- **Section 3 Proof-Mined Theorem 34i (`0 sorry`, Constructive, `0 Classical.choice`) — Sharpened $2^{\lfloor (k + (u - t)) / 3 \rfloor}$ Sub-Diagonal Pair Synchronization**:
    Under a `P`-periodic center at phase-aligned times `T ≤ t ≤ u` (`t % P = u % P`),
    for any `k < t`, if `4 * (2 ^ ((k + (u - t)) / 3) - 1) ≤ t - k` and
    `(t - k) + 2 * (2 ^ ((k + (u - t)) / 3) - 1) ≤ W`, then `BandAgree W t u` forces sub-diagonal `k`
    and sub-diagonal `k + (u - t)` to be **identical for ALL** `s ≥ t - k`! -/
theorem bandAgree_synchronizes_subdiag_pair_forever_div_three {T P W t u k : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t ≤ u) (hphase : t % P = u % P)
    (hband : BandAgree W t u)
    (hkt : k < t)
    (hOnset : 4 * (2 ^ ((k + (u - t)) / 3) - 1) ≤ t - k)
    (hW : (t - k) + 2 * (2 ^ ((k + (u - t)) / 3) - 1) ≤ W) :
    ∀ s : Nat, t - k ≤ s →
      cell (s + k) (-(s : Int)) = cell (s + (k + (u - t))) (-(s : Int)) := by
  have hle : k ≤ k + (u - t) := by omega
  have hcomm := subdiagPeriodic_common_period_of_le_div_three hle
  have hM : 0 < 2 ^ ((k + (u - t)) / 3) := Nat.two_pow_pos _
  apply subdiagPeriodic_all_ge_of_window_eq hM hcomm.1 hcomm.2 hOnset
  intro j hj
  exact bandAgree_forces_subdiag_eq_on_segment (k := k) (j := j)
    hcenter ht htu hphase hband (by omega) (by omega) (by omega)

/-- **Section 3 Proof-Mined Corollary 34j (`0 sorry`, Constructive, `0 Classical.choice`) — Sharpened $2^{\lfloor (k + (u - t)) / 3 \rfloor}$ Sub-Diagonal Discrepancy Refutation**:
    If sub-diagonal `k` and sub-diagonal `k + (u - t)` disagree at **any single step** `s1 ≥ t - k`
    (where `t - k ≥ 4 * (2 ^ ((k + (u - t)) / 3) - 1)`), then `¬ BandAgree W t u` whenever
    `(t - k) + 2 * (2 ^ ((k + (u - t)) / 3) - 1) ≤ W`! -/
theorem not_bandAgree_of_subdiag_pair_discrepancy_div_three {T P W t u k s1 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t ≤ u) (hphase : t % P = u % P)
    (hkt : k < t)
    (hOnset : 4 * (2 ^ ((k + (u - t)) / 3) - 1) ≤ t - k)
    (hW : (t - k) + 2 * (2 ^ ((k + (u - t)) / 3) - 1) ≤ W)
    (hs1 : t - k ≤ s1)
    (hdisc : cell (s1 + k) (-(s1 : Int)) ≠ cell (s1 + (k + (u - t))) (-(s1 : Int))) :
    ¬ BandAgree W t u := by
  intro hband
  exact hdisc (bandAgree_synchronizes_subdiag_pair_forever_div_three
    hcenter ht htu hphase hband hkt hOnset hW s1 hs1)

/-- **Section 3 Proof-Mined Corollary 34k (`0 sorry`, Constructive, `0 Classical.choice`) — Sharpened $2^{\lfloor (k + (u - t)) / 3 \rfloor}$ Subcone `BandCollision` Extraction**:
    Whenever sub-diagonal `k < t` and sub-diagonal `k + (u - t)` disagree at any future step
    `s1 ≥ t - k ≥ 4 * (2 ^ ((k + (u - t)) / 3) - 1)`, any `BandAgree W t u` produces an exact
    `BandCollision T P d t u` at depth `W ≤ d < (t - k) + 2 * (2 ^ ((k + (u - t)) / 3) - 1)`. -/
theorem bandCollision_of_subdiag_pair_discrepancy_div_three {T P W t u k s1 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t ≤ u) (hphase : t % P = u % P)
    (hkt : k < t)
    (hOnset : 4 * (2 ^ ((k + (u - t)) / 3) - 1) ≤ t - k)
    (hs1 : t - k ≤ s1)
    (hdisc : cell (s1 + k) (-(s1 : Int)) ≠ cell (s1 + (k + (u - t))) (-(s1 : Int)))
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d < (t - k) + 2 * (2 ^ ((k + (u - t)) / 3) - 1) ∧ BandCollision T P d t u := by
  have hu : T ≤ u := by omega
  have hnot : ¬ BandAgree ((t - k) + 2 * (2 ^ ((k + (u - t)) / 3) - 1)) t u :=
    not_bandAgree_of_subdiag_pair_discrepancy_div_three
      hcenter ht htu hphase hkt hOnset (Nat.le_refl _) hs1 hdisc
  obtain ⟨d, hd_lt, hband_d, hne_d⟩ :=
    exists_minimal_discrepancy_of_not_bandAgree ((t - k) + 2 * (2 ^ ((k + (u - t)) / 3) - 1)) hnot
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  exact ⟨d, hWd, hd_lt, ⟨ht, hu, hphase, hband_d, hne_d⟩⟩

/-- **Section 3 Proof-Mined Lemma 34l (`0 sorry`, Constructive, `0 Classical.choice`) — Half-Period Anti-Periodicity at Strict Period Doubling**:
    Whenever sub-diagonal `k` is `M`-periodic from `t0`, sub-diagonal `k + 1` is all-`false` for `s + 1` (`s ≥ t0`),
    and `xor (cell ((t0 + M) + (k + 2)) (-(t0 + M))) (cell (t0 + (k + 2)) (-t0)) = true`, sub-diagonal `k + 2`
    is half-period anti-periodic (`cell ((u + M) + (k + 2)) (-(u + M)) = !(cell (u + (k + 2)) (-u))`) for all `u ≥ t0`. -/
theorem strict_period_doubling_half_period_antiperiodic {k M t0 : Nat}
    (hk : SubdiagPeriodic k M t0)
    (hzero : ∀ s : Nat, t0 ≤ s → cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false)
    (hstrict : xor (cell ((t0 + M) + (k + 2)) (-((t0 + M : Nat) : Int)))
                   (cell (t0 + (k + 2)) (-(t0 : Int))) = true) :
    ∀ u : Nat, t0 ≤ u →
      cell ((u + M) + (k + 2)) (-((u + M : Nat) : Int)) = !(cell (u + (k + 2)) (-(u : Int))) := by
  have hdelta_step : ∀ s : Nat, t0 ≤ s →
      xor (cell (((s + 1) + M) + (k + 2)) (-(((s + 1) + M : Nat) : Int)))
          (cell ((s + 1) + (k + 2)) (-((s + 1 : Nat) : Int))) =
      xor (cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)))
          (cell (s + (k + 2)) (-(s : Int))) := by
    intro s hs
    have hid1 : (s + 1) + M = (s + M) + 1 := by omega
    rw [hid1, subdiag_step_eq_rule k (s + M), subdiag_step_eq_rule k s]
    have hL : cell ((s + M + 2) + k) (-((s + M + 2 : Nat) : Int)) =
        cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) := by
      have hidL : s + M + 2 = (s + 2) + M := by omega
      rw [hidL]
      exact hk (s + 2) (by omega)
    rw [hL, hzero (s + M) (by omega), hzero s hs]
    cases cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) <;>
      cases cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)) <;>
      cases cell (s + (k + 2)) (-(s : Int)) <;> rfl
  have hdelta_const : ∀ j : Nat,
      xor (cell (((t0 + j) + M) + (k + 2)) (-(((t0 + j) + M : Nat) : Int)))
          (cell ((t0 + j) + (k + 2)) (-((t0 + j : Nat) : Int))) =
      xor (cell ((t0 + M) + (k + 2)) (-((t0 + M : Nat) : Int)))
          (cell (t0 + (k + 2)) (-(t0 : Int))) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hid : t0 + (j + 1) = (t0 + j) + 1 := by omega
        rw [hid, hdelta_step (t0 + j) (by omega), ih]
  intro u hu
  have hdecomp : t0 + (u - t0) = u := by omega
  have hj := hdelta_const (u - t0)
  rw [hdecomp, hstrict] at hj
  revert hj
  cases cell ((u + M) + (k + 2)) (-((u + M : Nat) : Int)) <;>
    cases cell (u + (k + 2)) (-(u : Int)) <;> decide

/-- **Section 3 Proof-Mined Theorem 34m (`0 sorry`, Constructive, `0 Classical.choice`) — Five-Sub-Diagonal Lock at Every Strict Period Doubling (`k + 5` Reset Gate & `k + 6` Synchronization)**:
    Whenever sub-diagonal `k + 2` undergoes a strict period doubling `M → 2 * M`:
    1. Sub-diagonal `k + 5` obeys the exact reset-gate recurrence
       `cell ((u + 1) + (k + 5)) (-(u + 1)) = (cell ((u + 2) + (k + 2)) (-(u + 2)) && !(cell (u + (k + 5)) (-u)))`
       for all `u ≥ t0 + M`,
    2. Because `k + 2` is half-period anti-periodic, it resets `k + 5` to `false` by `t0 + 2 * M + 1`,
       locking `k + 5` into period `2 * M`, and
    3. Because `k + 2` also hits `true`, `k + 5` cannot remain `false` for two consecutive steps, so `k + 5`
       hits `true` by `t0 + 3 * M + 3`, synchronizing sub-diagonal `k + 6` into period `2 * M` as well! -/
theorem strict_period_doubling_plus_five_and_six_periodic {k M t0 : Nat} (hM : 0 < M)
    (hk : SubdiagPeriodic k M t0)
    (hzero : ∀ s : Nat, t0 ≤ s → cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false)
    (hstrict : xor (cell ((t0 + M) + (k + 2)) (-((t0 + M : Nat) : Int)))
                   (cell (t0 + (k + 2)) (-(t0 : Int))) = true) :
    (∀ u : Nat, t0 + M ≤ u →
      cell ((u + 1) + (k + 5)) (-((u + 1 : Nat) : Int)) =
        (cell ((u + 2) + (k + 2)) (-((u + 2 : Nat) : Int)) && !(cell (u + (k + 5)) (-(u : Int))))) ∧
    SubdiagPeriodic (k + 5) (2 * M) (t0 + 2 * M + 1) ∧
    SubdiagPeriodic (k + 6) (2 * M) (t0 + 3 * M + 3) := by
  have hanti := strict_period_doubling_half_period_antiperiodic hk hzero hstrict
  have hk2_2M : SubdiagPeriodic (k + 2) (2 * M) t0 :=
    all_zero_subdiag_period_doubling hk hzero
  obtain ⟨htrue3, hneg4⟩ :=
    strict_period_doubling_forces_all_true_and_neg_shift hk hzero hstrict
  have hstep5 : ∀ u : Nat, t0 + M ≤ u →
      cell ((u + 1) + (k + 5)) (-((u + 1 : Nat) : Int)) =
        (cell ((u + 2) + (k + 2)) (-((u + 2 : Nat) : Int)) && !(cell (u + (k + 5)) (-(u : Int)))) := by
    intro u hu
    have hrule := subdiag_step_eq_rule (k + 3) u
    have hmid3 : cell ((u + 2) + (k + 3)) (-((u + 2 : Nat) : Int)) = true :=
      htrue3 (u + 2) (by omega)
    have hmid4 : cell ((u + 1) + (k + 4)) (-((u + 1 : Nat) : Int)) =
        !(cell ((u + 2) + (k + 2)) (-((u + 2 : Nat) : Int))) :=
      hneg4 u hu
    have hid5 : (k + 3) + 2 = k + 5 := by omega
    have hid4 : (k + 3) + 1 = k + 4 := by omega
    rw [hid5, hid4, hmid3, hmid4] at hrule
    rw [hrule]
    cases cell ((u + 2) + (k + 2)) (-((u + 2 : Nat) : Int)) <;>
      cases cell (u + (k + 5)) (-(u : Int)) <;> rfl
  have hreset_per : ∀ u0 : Nat, t0 + M ≤ u0 →
      cell ((u0 + 2) + (k + 2)) (-((u0 + 2 : Nat) : Int)) = false →
      SubdiagPeriodic (k + 5) (2 * M) (u0 + 1) := by
    intro u0 hu0 hA0
    have hj_per : ∀ j : Nat,
        cell (((u0 + 1 + j) + 2 * M) + (k + 5)) (-(((u0 + 1 + j) + 2 * M : Nat) : Int)) =
        cell ((u0 + 1 + j) + (k + 5)) (-((u0 + 1 + j : Nat) : Int)) := by
      intro j
      induction j with
      | zero =>
          have hidL : (u0 + 1 + 0) + 2 * M = (u0 + 2 * M) + 1 := by omega
          have hidR : u0 + 1 + 0 = u0 + 1 := by omega
          rw [hidL, hidR, hstep5 (u0 + 2 * M) (by omega), hstep5 u0 hu0]
          have hid2 : (u0 + 2 * M) + 2 = (u0 + 2) + 2 * M := by omega
          rw [hid2, hk2_2M (u0 + 2) (by omega), hA0]
          rfl
      | succ j ih =>
          have hidL : (u0 + 1 + (j + 1)) + 2 * M = ((u0 + 1 + j) + 2 * M) + 1 := by omega
          have hidR : u0 + 1 + (j + 1) = (u0 + 1 + j) + 1 := by omega
          rw [hidL, hidR, hstep5 ((u0 + 1 + j) + 2 * M) (by omega), hstep5 (u0 + 1 + j) (by omega)]
          have hid2 : ((u0 + 1 + j) + 2 * M) + 2 = ((u0 + 1 + j) + 2) + 2 * M := by omega
          rw [hid2, hk2_2M ((u0 + 1 + j) + 2) (by omega), ih]
    intro t ht
    have hdecomp : u0 + 1 + (t - (u0 + 1)) = t := by omega
    have hj := hj_per (t - (u0 + 1))
    rw [hdecomp] at hj
    exact hj
  have hk5_2M : SubdiagPeriodic (k + 5) (2 * M) (t0 + 2 * M + 1) := by
    cases hA : cell (((t0 + M) + 2) + (k + 2)) (-(((t0 + M) + 2 : Nat) : Int)) with
    | false =>
        exact (subdiagPeriodic_mono_and_double (hreset_per (t0 + M) (by omega) hA) (by omega)).1
    | true =>
        have hA2 : cell (((t0 + 2 * M) + 2) + (k + 2)) (-(((t0 + 2 * M) + 2 : Nat) : Int)) = false := by
          have hid : (t0 + 2 * M) + 2 = ((t0 + M) + 2) + M := by omega
          rw [hid, hanti ((t0 + M) + 2) (by omega), hA]
          rfl
        exact hreset_per (t0 + 2 * M) (by omega) hA2
  have hk4_2M : SubdiagPeriodic (k + 4) (2 * M) (t0 + 2 * M + 1) := by
    intro t ht
    have ht1 : (t + 2 * M) = ((t - 1) + 2 * M) + 1 := by omega
    have ht2 : t = (t - 1) + 1 := by omega
    have h1 := hneg4 ((t - 1) + 2 * M) (by omega)
    have h2 := hneg4 (t - 1) (by omega)
    rw [← ht1] at h1
    rw [← ht2] at h2
    rw [h1, h2]
    have hid1 : ((t - 1) + 2 * M) + 2 = (t + 1) + 2 * M := by omega
    have hid2 : (t - 1) + 2 = t + 1 := by omega
    rw [hid1, hid2, hk2_2M (t + 1) (by omega)]
  have hsync6_of_true : ∀ v : Nat, t0 + 2 * M + 2 ≤ v → v ≤ t0 + 3 * M + 2 →
      cell ((v + 2) + (k + 2)) (-((v + 2 : Nat) : Int)) = true →
      SubdiagPeriodic (k + 6) (2 * M) (t0 + 3 * M + 3) := by
    intro v hv1 hv2 hAv
    have hid6 : (k + 4) + 2 = k + 6 := by omega
    have hid5 : (k + 4) + 1 = k + 5 := by omega
    cases hcv : cell (v + (k + 5)) (-(v : Int)) with
    | false =>
        have hnext : cell ((v + 1) + (k + 5)) (-((v + 1 : Nat) : Int)) = true := by
          rw [hstep5 v (by omega), hAv, hcv]
          rfl
        rw [← hid5] at hk5_2M hnext
        have hsync := synchronizing_subdiag_period_preservation hk4_2M hk5_2M (by omega) hnext
        rw [hid6] at hsync
        exact (subdiagPeriodic_mono_and_double hsync (by omega)).1
    | true =>
        have hv_eq : v = (v - 1) + 1 := by omega
        have hprev : cell (((v - 1) + 1) + (k + 5)) (-(((v - 1) + 1 : Nat) : Int)) = true := by
          rw [← hv_eq]
          exact hcv
        rw [← hid5] at hk5_2M hprev
        have hsync := synchronizing_subdiag_period_preservation hk4_2M hk5_2M (by omega) hprev
        rw [hid6] at hsync
        exact (subdiagPeriodic_mono_and_double hsync (by omega)).1
  have hk6_2M : SubdiagPeriodic (k + 6) (2 * M) (t0 + 3 * M + 3) := by
    cases hA : cell (((t0 + 2 * M + 2) + 2) + (k + 2)) (-(((t0 + 2 * M + 2) + 2 : Nat) : Int)) with
    | true =>
        exact hsync6_of_true (t0 + 2 * M + 2) (by omega) (by omega) hA
    | false =>
        have hA2 : cell (((t0 + 3 * M + 2) + 2) + (k + 2)) (-(((t0 + 3 * M + 2) + 2 : Nat) : Int)) = true := by
          have hid : (t0 + 3 * M + 2) + 2 = ((t0 + 2 * M + 2) + 2) + M := by omega
          rw [hid, hanti ((t0 + 2 * M + 2) + 2) (by omega), hA]
          rfl
        exact hsync6_of_true (t0 + 3 * M + 2) (by omega) (by omega) hA2
  exact ⟨hstep5, hk5_2M, hk6_2M⟩

/-- **Section 3 Proof-Mined Theorem 34n (`0 sorry`, Constructive, `0 Classical.choice`) — Single-Step Period Preservation or Five-Sub-Diagonal Lock Dichotomy**:
    For any `M > 0`, if sub-diagonals `k` and `k + 1` are `M`-periodic from `t0`, then EITHER:
    - sub-diagonal `k + 2` preserves period `M` from `t0 + M`, OR
    - sub-diagonals `k + 2, k + 3, k + 4, k + 5, k + 6` ALL FIVE lock to period `2 * M` from `t0 + 3 * M + 3`! -/
theorem subdiag_step_one_keep_or_five_lock {k M t0 : Nat} (hM : 0 < M)
    (hk : SubdiagPeriodic k M t0)
    (hk1 : SubdiagPeriodic (k + 1) M t0) :
    SubdiagPeriodic (k + 2) M (t0 + M) ∨
    (SubdiagPeriodic (k + 2) (2 * M) (t0 + 3 * M + 3) ∧
     SubdiagPeriodic (k + 3) (2 * M) (t0 + 3 * M + 3) ∧
     SubdiagPeriodic (k + 4) (2 * M) (t0 + 3 * M + 3) ∧
     SubdiagPeriodic (k + 5) (2 * M) (t0 + 3 * M + 3) ∧
     SubdiagPeriodic (k + 6) (2 * M) (t0 + 3 * M + 3)) := by
  rcases exists_lt_true_or_all_false
      (fun r => cell (((t0 + r) + 1) + (k + 1)) (-(((t0 + r) + 1 : Nat) : Int))) M with
    ⟨r, hr, htrue⟩ | hall
  · left
    have hsync2 : SubdiagPeriodic (k + 2) M ((t0 + r) + 1) :=
      synchronizing_subdiag_period_preservation hk hk1 (by omega) htrue
    exact (subdiagPeriodic_mono_and_double hsync2 (by omega)).1
  · have hzero : ∀ s : Nat, t0 ≤ s →
        cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false := by
      intro s hs
      have hr : (s - t0) % M < M := Nat.mod_lt (s - t0) hM
      have hdiv : ((s - t0) / M) * M + (s - t0) % M = s - t0 := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hs_eq : s + 1 = ((t0 + (s - t0) % M) + 1) + ((s - t0) / M) * M := by omega
      rw [hs_eq, subdiagPeriodic_shift_mul hk1 ((s - t0) / M) ((t0 + (s - t0) % M) + 1) (by omega)]
      exact hall ((s - t0) % M) hr
    have hdelta_step : ∀ s : Nat, t0 ≤ s →
        xor (cell (((s + 1) + M) + (k + 2)) (-(((s + 1) + M : Nat) : Int)))
            (cell ((s + 1) + (k + 2)) (-((s + 1 : Nat) : Int))) =
        xor (cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)))
            (cell (s + (k + 2)) (-(s : Int))) := by
      intro s hs
      have hid1 : (s + 1) + M = (s + M) + 1 := by omega
      rw [hid1, subdiag_step_eq_rule k (s + M), subdiag_step_eq_rule k s]
      have hL : cell ((s + M + 2) + k) (-((s + M + 2 : Nat) : Int)) =
          cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) := by
        have hidL : s + M + 2 = (s + 2) + M := by omega
        rw [hidL]
        exact hk (s + 2) (by omega)
      rw [hL, hzero (s + M) (by omega), hzero s hs]
      cases cell ((s + 2) + k) (-((s + 2 : Nat) : Int)) <;>
        cases cell ((s + M) + (k + 2)) (-((s + M : Nat) : Int)) <;>
        cases cell (s + (k + 2)) (-(s : Int)) <;> rfl
    have hdelta_const : ∀ j : Nat,
        xor (cell (((t0 + j) + M) + (k + 2)) (-(((t0 + j) + M : Nat) : Int)))
            (cell ((t0 + j) + (k + 2)) (-((t0 + j : Nat) : Int))) =
        xor (cell ((t0 + M) + (k + 2)) (-((t0 + M : Nat) : Int)))
            (cell (t0 + (k + 2)) (-(t0 : Int))) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          have hid : t0 + (j + 1) = (t0 + j) + 1 := by omega
          rw [hid, hdelta_step (t0 + j) (by omega), ih]
    cases hstrict : xor (cell ((t0 + M) + (k + 2)) (-((t0 + M : Nat) : Int)))
                        (cell (t0 + (k + 2)) (-(t0 : Int))) with
    | false =>
        left
        have hk2_M : SubdiagPeriodic (k + 2) M t0 := by
          intro t ht
          have hdecomp : t0 + (t - t0) = t := by omega
          have hj := hdelta_const (t - t0)
          rw [hdecomp, hstrict] at hj
          revert hj
          cases cell ((t + M) + (k + 2)) (-((t + M : Nat) : Int)) <;>
            cases cell (t + (k + 2)) (-(t : Int)) <;> decide
        exact (subdiagPeriodic_mono_and_double hk2_M (by omega)).1
    | true =>
        right
        have h3 := no_three_step_subdiag_period_doubling_explicit_onset hM hk hk1
        have h56 := strict_period_doubling_plus_five_and_six_periodic hM hk hzero hstrict
        exact ⟨(subdiagPeriodic_mono_and_double h3.1 (by omega)).1,
               (subdiagPeriodic_mono_and_double h3.2.1 (by omega)).1,
               (subdiagPeriodic_mono_and_double h3.2.2 (by omega)).1,
               (subdiagPeriodic_mono_and_double h56.2.1 (by omega)).1,
               h56.2.2⟩

/-- **Section 3 Proof-Mined Theorem 34o (`0 sorry`, Constructive, `0 Classical.choice`) — Five-Step Sub-Diagonal Period-Doubling Bound (`(k, k+1) ↦ (k+2, k+3, k+4, k+5, k+6)`)**:
    For any `M > 0`, if sub-diagonals `k` and `k + 1` are `M`-periodic from `t0`, then ALL FIVE
    sub-diagonals `k + 2, k + 3, k + 4, k + 5, k + 6` are `(2 * M)`-periodic from the explicit onset
    `t0 + 7 * M + 3`! -/
theorem no_five_step_subdiag_period_doubling_explicit_onset {k M t0 : Nat} (hM : 0 < M)
    (hk : SubdiagPeriodic k M t0)
    (hk1 : SubdiagPeriodic (k + 1) M t0) :
    SubdiagPeriodic (k + 2) (2 * M) (t0 + 7 * M + 3) ∧
    SubdiagPeriodic (k + 3) (2 * M) (t0 + 7 * M + 3) ∧
    SubdiagPeriodic (k + 4) (2 * M) (t0 + 7 * M + 3) ∧
    SubdiagPeriodic (k + 5) (2 * M) (t0 + 7 * M + 3) ∧
    SubdiagPeriodic (k + 6) (2 * M) (t0 + 7 * M + 3) := by
  rcases subdiag_step_one_keep_or_five_lock hM hk hk1 with hk2_M | h5_0
  · have hk1_M : SubdiagPeriodic (k + 1) M (t0 + M) :=
      (subdiagPeriodic_mono_and_double hk1 (by omega)).1
    rcases subdiag_step_one_keep_or_five_lock hM hk1_M hk2_M with hk3_M | h5_1
    · have hk2_M2 : SubdiagPeriodic (k + 2) M (t0 + 2 * M) :=
        (subdiagPeriodic_mono_and_double hk2_M (by omega)).1
      have hk3_M2 : SubdiagPeriodic (k + 3) M (t0 + 2 * M) :=
        (subdiagPeriodic_mono_and_double hk3_M (by omega)).1
      rcases subdiag_step_one_keep_or_five_lock hM hk2_M2 hk3_M2 with hk4_M | h5_2
      · have hk3_M3 : SubdiagPeriodic (k + 3) M (t0 + 3 * M) :=
          (subdiagPeriodic_mono_and_double hk3_M2 (by omega)).1
        have hk4_M3 : SubdiagPeriodic (k + 4) M (t0 + 3 * M) :=
          (subdiagPeriodic_mono_and_double hk4_M (by omega)).1
        rcases subdiag_step_one_keep_or_five_lock hM hk3_M3 hk4_M3 with hk5_M | h5_3
        · have hk4_M4 : SubdiagPeriodic (k + 4) M (t0 + 4 * M) :=
            (subdiagPeriodic_mono_and_double hk4_M3 (by omega)).1
          have hk5_M4 : SubdiagPeriodic (k + 5) M (t0 + 4 * M) :=
            (subdiagPeriodic_mono_and_double hk5_M (by omega)).1
          rcases subdiag_step_one_keep_or_five_lock hM hk4_M4 hk5_M4 with hk6_M | h5_4
          · refine ⟨(subdiagPeriodic_mono_and_double hk2_M (by omega)).2,
                    (subdiagPeriodic_mono_and_double hk3_M2 (by omega)).2,
                    (subdiagPeriodic_mono_and_double hk4_M3 (by omega)).2,
                    (subdiagPeriodic_mono_and_double hk5_M4 (by omega)).2,
                    (subdiagPeriodic_mono_and_double hk6_M (by omega)).2⟩
          · refine ⟨(subdiagPeriodic_mono_and_double hk2_M (by omega)).2,
                    (subdiagPeriodic_mono_and_double hk3_M2 (by omega)).2,
                    (subdiagPeriodic_mono_and_double hk4_M3 (by omega)).2,
                    (subdiagPeriodic_mono_and_double hk5_M4 (by omega)).2,
                    (subdiagPeriodic_mono_and_double h5_4.1 (by omega)).1⟩
        · refine ⟨(subdiagPeriodic_mono_and_double hk2_M (by omega)).2,
                  (subdiagPeriodic_mono_and_double hk3_M2 (by omega)).2,
                  (subdiagPeriodic_mono_and_double hk4_M3 (by omega)).2,
                  (subdiagPeriodic_mono_and_double h5_3.1 (by omega)).1,
                  (subdiagPeriodic_mono_and_double h5_3.2.1 (by omega)).1⟩
      · refine ⟨(subdiagPeriodic_mono_and_double hk2_M (by omega)).2,
                (subdiagPeriodic_mono_and_double hk3_M2 (by omega)).2,
                (subdiagPeriodic_mono_and_double h5_2.1 (by omega)).1,
                (subdiagPeriodic_mono_and_double h5_2.2.1 (by omega)).1,
                (subdiagPeriodic_mono_and_double h5_2.2.2.1 (by omega)).1⟩
    · refine ⟨(subdiagPeriodic_mono_and_double hk2_M (by omega)).2,
              (subdiagPeriodic_mono_and_double h5_1.1 (by omega)).1,
              (subdiagPeriodic_mono_and_double h5_1.2.1 (by omega)).1,
              (subdiagPeriodic_mono_and_double h5_1.2.2.1 (by omega)).1,
              (subdiagPeriodic_mono_and_double h5_1.2.2.2.1 (by omega)).1⟩
  · exact ⟨(subdiagPeriodic_mono_and_double h5_0.1 (by omega)).1,
           (subdiagPeriodic_mono_and_double h5_0.2.1 (by omega)).1,
           (subdiagPeriodic_mono_and_double h5_0.2.2.1 (by omega)).1,
           (subdiagPeriodic_mono_and_double h5_0.2.2.2.1 (by omega)).1,
           (subdiagPeriodic_mono_and_double h5_0.2.2.2.2 (by omega)).1⟩

/-- **Section 3 Proof-Mined Theorem 34p (`0 sorry`, Constructive, `0 Classical.choice`) — Globally Sharp $2^{\lfloor (k + 2) / 5 \rfloor}$ Left-Cone Periodicity Theorem**:
    For EVERY `k : Nat`, the `k`-th left sub-diagonal `t ↦ cell (t + k) (-t)` is periodic with
    period `2 ^ ((k + 2) / 5)` starting at the explicit closed-form depth `10 * (2 ^ ((k + 2) / 5) - 1)`
    (pure `[propext, Quot.sound]`, zero `Classical.choice`; exact at `k = 0..12`)! -/
theorem subdiagPeriodic_explicit_onset_two_pow_div_five (k : Nat) :
    SubdiagPeriodic k (2 ^ ((k + 2) / 5)) (10 * (2 ^ ((k + 2) / 5) - 1)) := by
  have h0 : SubdiagPeriodic 0 1 0 := by
    intro t _ht
    change cell (t + 1) (-((t + 1 : Nat) : Int)) = cell t (-(t : Int))
    rw [cell_left_edge (t + 1), cell_left_edge t]
  have h1 : SubdiagPeriodic 1 1 0 := by
    intro t _ht
    change cell ((t + 1) + 1) (-((t + 1 : Nat) : Int)) = cell (t + 1) (-(t : Int))
    rw [cell_first_left_subdiag (t + 1), cell_first_left_subdiag t]
  have h2 : SubdiagPeriodic 2 1 0 := by
    intro t _ht
    change cell ((t + 1) + 2) (-((t + 1 : Nat) : Int)) = cell (t + 2) (-(t : Int))
    rw [cell_second_left_subdiag_all (t + 1), cell_second_left_subdiag_all t]
  have hblock : ∀ m : Nat,
      SubdiagPeriodic (5 * m + 3) (2 ^ (m + 1)) (10 * (2 ^ (m + 1) - 1)) ∧
      SubdiagPeriodic (5 * m + 4) (2 ^ (m + 1)) (10 * (2 ^ (m + 1) - 1)) ∧
      SubdiagPeriodic (5 * m + 5) (2 ^ (m + 1)) (10 * (2 ^ (m + 1) - 1)) ∧
      SubdiagPeriodic (5 * m + 6) (2 ^ (m + 1)) (10 * (2 ^ (m + 1) - 1)) ∧
      SubdiagPeriodic (5 * m + 7) (2 ^ (m + 1)) (10 * (2 ^ (m + 1) - 1)) := by
    intro m
    induction m with
    | zero =>
        have hstep := no_five_step_subdiag_period_doubling_explicit_onset (by decide : 0 < 1) h1 h2
        exact ⟨(subdiagPeriodic_mono_and_double hstep.1 (by omega)).1,
               (subdiagPeriodic_mono_and_double hstep.2.1 (by omega)).1,
               (subdiagPeriodic_mono_and_double hstep.2.2.1 (by omega)).1,
               (subdiagPeriodic_mono_and_double hstep.2.2.2.1 (by omega)).1,
               (subdiagPeriodic_mono_and_double hstep.2.2.2.2 (by omega)).1⟩
    | succ m ih =>
        have hpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
        have hstep := no_five_step_subdiag_period_doubling_explicit_onset hpos ih.2.2.2.1 ih.2.2.2.2
        have hpow : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hid0 : 5 * (m + 1) + 3 = (5 * m + 6) + 2 := by omega
        have hid1 : 5 * (m + 1) + 4 = (5 * m + 6) + 3 := by omega
        have hid2 : 5 * (m + 1) + 5 = (5 * m + 6) + 4 := by omega
        have hid3 : 5 * (m + 1) + 6 = (5 * m + 6) + 5 := by omega
        have hid4 : 5 * (m + 1) + 7 = (5 * m + 6) + 6 := by omega
        have honset : 10 * (2 ^ (m + 1) - 1) + 7 * 2 ^ (m + 1) + 3 ≤ 10 * (2 * 2 ^ (m + 1) - 1) := by omega
        rw [hpow, hid4, hid3, hid2, hid1, hid0]
        exact ⟨(subdiagPeriodic_mono_and_double hstep.1 honset).1,
               (subdiagPeriodic_mono_and_double hstep.2.1 honset).1,
               (subdiagPeriodic_mono_and_double hstep.2.2.1 honset).1,
               (subdiagPeriodic_mono_and_double hstep.2.2.2.1 honset).1,
               (subdiagPeriodic_mono_and_double hstep.2.2.2.2 honset).1⟩
  by_cases hk0 : k = 0
  · subst hk0; exact h0
  · by_cases hk1 : k = 1
    · subst hk1; exact h1
    · by_cases hk2 : k = 2
      · subst hk2; exact h2
      · have hge3 : 3 ≤ k := by omega
        have hb := hblock ((k - 3) / 5)
        have hdiv : (k - 3) / 5 + 1 = (k + 2) / 5 := by omega
        rw [hdiv] at hb
        by_cases hr0 : (k - 3) % 5 = 0
        · have hk_eq : 5 * ((k - 3) / 5) + 3 = k := by omega
          rw [hk_eq] at hb; exact hb.1
        · by_cases hr1 : (k - 3) % 5 = 1
          · have hk_eq : 5 * ((k - 3) / 5) + 4 = k := by omega
            rw [hk_eq] at hb; exact hb.2.1
          · by_cases hr2 : (k - 3) % 5 = 2
            · have hk_eq : 5 * ((k - 3) / 5) + 5 = k := by omega
              rw [hk_eq] at hb; exact hb.2.2.1
            · by_cases hr3 : (k - 3) % 5 = 3
              · have hk_eq : 5 * ((k - 3) / 5) + 6 = k := by omega
                rw [hk_eq] at hb; exact hb.2.2.2.1
              · have hk_eq : 5 * ((k - 3) / 5) + 7 = k := by omega
                rw [hk_eq] at hb; exact hb.2.2.2.2

/-- **Section 3 Proof-Mined Lemma 34q (`0 sorry`, Constructive, `0 Classical.choice`) — Sharpened $2^{\lfloor (k' + 2) / 5 \rfloor}$ Common Period for Any Pair `k ≤ k'`**:
    Any pair of sub-diagonals `k ≤ k'` shares the sharpened common period `2 ^ ((k' + 2) / 5)` and
    explicit common onset `10 * (2 ^ ((k' + 2) / 5) - 1)`. -/
theorem subdiagPeriodic_common_period_of_le_div_five {k k' : Nat} (hle : k ≤ k') :
    SubdiagPeriodic k (2 ^ ((k' + 2) / 5)) (10 * (2 ^ ((k' + 2) / 5) - 1)) ∧
    SubdiagPeriodic k' (2 ^ ((k' + 2) / 5)) (10 * (2 ^ ((k' + 2) / 5) - 1)) := by
  refine ⟨?_, subdiagPeriodic_explicit_onset_two_pow_div_five k'⟩
  have hk := subdiagPeriodic_explicit_onset_two_pow_div_five k
  have hdiv_le : (k + 2) / 5 ≤ (k' + 2) / 5 := Nat.div_le_div_right (by omega)
  have hm := subdiagPeriodic_two_pow_mul hk ((k' + 2) / 5 - (k + 2) / 5)
  have hpow : 2 ^ ((k' + 2) / 5 - (k + 2) / 5) * 2 ^ ((k + 2) / 5) = 2 ^ ((k' + 2) / 5) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hpow] at hm
  have hpow_le : 2 ^ ((k + 2) / 5) ≤ 2 ^ ((k' + 2) / 5) := Nat.pow_le_pow_right (by omega) hdiv_le
  exact (subdiagPeriodic_mono_and_double hm (by omega)).1

/-- **Section 3 Proof-Mined Theorem 34r (`0 sorry`, Constructive, `0 Classical.choice`) — Sharpened $2^{\lfloor (k + (u - t) + 2) / 5 \rfloor}$ Sub-Diagonal Pair Synchronization**:
    Under a `P`-periodic center at phase-aligned times `T ≤ t ≤ u` (`t % P = u % P`),
    for any `k < t`, if `10 * (2 ^ ((k + (u - t) + 2) / 5) - 1) ≤ t - k` and
    `(t - k) + 2 * (2 ^ ((k + (u - t) + 2) / 5) - 1) ≤ W`, then `BandAgree W t u` forces sub-diagonal `k`
    and sub-diagonal `k + (u - t)` to be **identical for ALL** `s ≥ t - k`! -/
theorem bandAgree_synchronizes_subdiag_pair_forever_div_five {T P W t u k : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t ≤ u) (hphase : t % P = u % P)
    (hband : BandAgree W t u)
    (hkt : k < t)
    (hOnset : 10 * (2 ^ ((k + (u - t) + 2) / 5) - 1) ≤ t - k)
    (hW : (t - k) + 2 * (2 ^ ((k + (u - t) + 2) / 5) - 1) ≤ W) :
    ∀ s : Nat, t - k ≤ s →
      cell (s + k) (-(s : Int)) = cell (s + (k + (u - t))) (-(s : Int)) := by
  have hle : k ≤ k + (u - t) := by omega
  have hcomm := subdiagPeriodic_common_period_of_le_div_five hle
  have hM : 0 < 2 ^ ((k + (u - t) + 2) / 5) := Nat.two_pow_pos _
  apply subdiagPeriodic_all_ge_of_window_eq hM hcomm.1 hcomm.2 hOnset
  intro j hj
  exact bandAgree_forces_subdiag_eq_on_segment (k := k) (j := j)
    hcenter ht htu hphase hband (by omega) (by omega) (by omega)

/-- **Section 3 Proof-Mined Corollary 34s (`0 sorry`, Constructive, `0 Classical.choice`) — Sharpened $2^{\lfloor (k + (u - t) + 2) / 5 \rfloor}$ Sub-Diagonal Discrepancy Refutation**:
    If sub-diagonal `k` and sub-diagonal `k + (u - t)` disagree at **any single step** `s1 ≥ t - k`
    (where `t - k ≥ 10 * (2 ^ ((k + (u - t) + 2) / 5) - 1)`), then `¬ BandAgree W t u` whenever
    `(t - k) + 2 * (2 ^ ((k + (u - t) + 2) / 5) - 1) ≤ W`! -/
theorem not_bandAgree_of_subdiag_pair_discrepancy_div_five {T P W t u k s1 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t ≤ u) (hphase : t % P = u % P)
    (hkt : k < t)
    (hOnset : 10 * (2 ^ ((k + (u - t) + 2) / 5) - 1) ≤ t - k)
    (hW : (t - k) + 2 * (2 ^ ((k + (u - t) + 2) / 5) - 1) ≤ W)
    (hs1 : t - k ≤ s1)
    (hdisc : cell (s1 + k) (-(s1 : Int)) ≠ cell (s1 + (k + (u - t))) (-(s1 : Int))) :
    ¬ BandAgree W t u := by
  intro hband
  exact hdisc (bandAgree_synchronizes_subdiag_pair_forever_div_five
    hcenter ht htu hphase hband hkt hOnset hW s1 hs1)

/-- **Section 3 Proof-Mined Corollary 34t (`0 sorry`, Constructive, `0 Classical.choice`) — Sharpened $2^{\lfloor (k + (u - t) + 2) / 5 \rfloor}$ Subcone `BandCollision` Extraction**:
    Whenever sub-diagonal `k < t` and sub-diagonal `k + (u - t)` disagree at any future step
    `s1 ≥ t - k ≥ 10 * (2 ^ ((k + (u - t) + 2) / 5) - 1)`, any `BandAgree W t u` produces an exact
    `BandCollision T P d t u` at depth `W ≤ d < (t - k) + 2 * (2 ^ ((k + (u - t) + 2) / 5) - 1)`. -/
theorem bandCollision_of_subdiag_pair_discrepancy_div_five {T P W t u k s1 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t ≤ u) (hphase : t % P = u % P)
    (hkt : k < t)
    (hOnset : 10 * (2 ^ ((k + (u - t) + 2) / 5) - 1) ≤ t - k)
    (hs1 : t - k ≤ s1)
    (hdisc : cell (s1 + k) (-(s1 : Int)) ≠ cell (s1 + (k + (u - t))) (-(s1 : Int)))
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d < (t - k) + 2 * (2 ^ ((k + (u - t) + 2) / 5) - 1) ∧ BandCollision T P d t u := by
  have hu : T ≤ u := by omega
  have hnot : ¬ BandAgree ((t - k) + 2 * (2 ^ ((k + (u - t) + 2) / 5) - 1)) t u :=
    not_bandAgree_of_subdiag_pair_discrepancy_div_five
      hcenter ht htu hphase hkt hOnset (Nat.le_refl _) hs1 hdisc
  obtain ⟨d, hd_lt, hband_d, hne_d⟩ :=
    exists_minimal_discrepancy_of_not_bandAgree ((t - k) + 2 * (2 ^ ((k + (u - t) + 2) / 5) - 1)) hnot
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  exact ⟨d, hWd, hd_lt, ⟨ht, hu, hphase, hband_d, hne_d⟩⟩

/-- **Section 3 Proof-Mined Theorem 34u (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 17th Left Sub-Diagonal Period-4 Law (`t ≥ 8`)**:
    For all `t ≥ 8`, `cell (t + 17) (-t) = decide (t % 4 = 2)` (`false, false, true, false` mod 4),
    matching the 11th left sub-diagonal and the bitwise negation of the 13th left sub-diagonal! -/
theorem cell_seventeenth_left_subdiag_closed_form_of_ge_eight (t : Nat) (ht : 8 ≤ t) :
    cell (t + 17) (-(t : Int)) = decide (t % 4 = 2) := by
  have hstep : ∀ (u : Nat), 8 ≤ u →
      cell (u + 17) (-(u : Int)) =
        rule (decide ((u + 1) % 4 = 0 ∨ (u + 1) % 4 = 1))
             (decide (u % 4 ≠ 1))
             (cell ((u - 1) + 17) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 17 : Nat) = ((u - 1) + 1) + (15 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 15 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_fifteenth_left_subdiag_closed_form_of_ge_six (u + 1) (by omega),
        cell_sixteenth_left_subdiag_closed_form_of_ge_eight u hu]
  have hmod0 : ∀ (u : Nat), 8 ≤ u → u % 4 = 0 → cell (u + 17) (-(u : Int)) = false := by
    intro u hu hm0
    rw [hstep u hu]
    have hL : (u + 1) % 4 = 1 := by omega
    have hM : u % 4 ≠ 1 := by omega
    simp [hL, hM]
    cases cell ((u - 1) + 17) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod2 : ∀ (u : Nat), 8 ≤ u → u % 4 = 2 → cell (u + 17) (-(u : Int)) = true := by
    intro u hu hm2
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 0 ∨ (u + 1) % 4 = 1) := by omega
    have hM : u % 4 ≠ 1 := by omega
    simp [hL, hM]
    cases cell ((u - 1) + 17) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod3 : ∀ (u : Nat), 8 ≤ u → u % 4 = 3 → cell (u + 17) (-(u : Int)) = false := by
    intro u hu hm3
    rw [hstep u hu]
    have hL : (u + 1) % 4 = 0 := by omega
    have hM : u % 4 ≠ 1 := by omega
    simp [hL, hM]
    cases cell ((u - 1) + 17) (-((u - 1 : Nat) : Int)) <;> rfl
  by_cases hm0 : t % 4 = 0
  · rw [hmod0 t ht hm0]
    simp [hm0]
  · by_cases hm2 : t % 4 = 2
    · rw [hmod2 t ht hm2]
      simp [hm2]
    · by_cases hm3 : t % 4 = 3
      · rw [hmod3 t ht hm3]
        simp [hm3]
      · have hm1 : t % 4 = 1 := by omega
        have hR : cell ((t - 1) + 17) (-((t - 1 : Nat) : Int)) = false :=
          hmod0 (t - 1) (by omega) (by omega)
        rw [hstep t ht, hR]
        have hL : ¬ ((t + 1) % 4 = 0 ∨ (t + 1) % 4 = 1) := by omega
        simp [hL, hm1]
        rfl

/-- **Section 3 Proof-Mined Theorem 34v (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 18th Left Sub-Diagonal Period-4 Law (`t ≥ 10`)**:
    For all `t ≥ 10`, `cell (t + 18) (-t) = decide (t % 4 = 0 ∨ t % 4 = 3)` (`true, false, false, true` mod 4),
    matching the bitwise negation of the 10th left sub-diagonal! -/
theorem cell_eighteenth_left_subdiag_closed_form_of_ge_ten (t : Nat) (ht : 10 ≤ t) :
    cell (t + 18) (-(t : Int)) = decide (t % 4 = 0 ∨ t % 4 = 3) := by
  have hstep : ∀ (u : Nat), 8 ≤ u →
      cell (u + 18) (-(u : Int)) =
        rule (decide ((u + 1) % 4 ≠ 1))
             (decide (u % 4 = 2))
             (cell ((u - 1) + 18) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 18 : Nat) = ((u - 1) + 1) + (16 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 16 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_sixteenth_left_subdiag_closed_form_of_ge_eight (u + 1) (by omega),
        cell_seventeenth_left_subdiag_closed_form_of_ge_eight u hu]
  have hmod2 : ∀ (u : Nat), 8 ≤ u → u % 4 = 2 → cell (u + 18) (-(u : Int)) = false := by
    intro u hu hm2
    rw [hstep u hu]
    have hL : (u + 1) % 4 ≠ 1 := by omega
    simp [hL, hm2]
    cases cell ((u - 1) + 18) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod3 : ∀ (u : Nat), 9 ≤ u → u % 4 = 3 → cell (u + 18) (-(u : Int)) = true := by
    intro u hu hm3
    have hR : cell ((u - 1) + 18) (-((u - 1 : Nat) : Int)) = false :=
      hmod2 (u - 1) (by omega) (by omega)
    rw [hstep u (by omega), hR]
    have hL : (u + 1) % 4 ≠ 1 := by omega
    simp [hL, hm3]
    rfl
  have hmod0 : ∀ (u : Nat), 10 ≤ u → u % 4 = 0 → cell (u + 18) (-(u : Int)) = true := by
    intro u hu hm0
    have hR : cell ((u - 1) + 18) (-((u - 1 : Nat) : Int)) = true :=
      hmod3 (u - 1) (by omega) (by omega)
    rw [hstep u (by omega), hR]
    have hL : ¬ ((u + 1) % 4 ≠ 1) := by omega
    simp [hL, hm0]
    rfl
  by_cases hm2 : t % 4 = 2
  · rw [hmod2 t (by omega) hm2]
    simp [hm2]
  · by_cases hm3 : t % 4 = 3
    · rw [hmod3 t (by omega) hm3]
      simp [hm3]
    · by_cases hm0 : t % 4 = 0
      · rw [hmod0 t ht hm0]
        simp [hm0]
      · have hm1 : t % 4 = 1 := by omega
        have hR : cell ((t - 1) + 18) (-((t - 1 : Nat) : Int)) = true :=
          hmod0 (t - 1) (by omega) (by omega)
        rw [hstep t (by omega), hR]
        have hL : (t + 1) % 4 ≠ 1 := by omega
        simp [hL, hm1]
        rfl

/-- **Section 3 Proof-Mined Theorem 34w (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 19th Left Sub-Diagonal Period-4 Law (`t ≥ 11`)**:
    For all `t ≥ 11`, `cell (t + 19) (-t) = decide (t % 4 = 0 ∨ t % 4 = 3)` (`true, false, false, true` mod 4),
    identically matching the 18th left sub-diagonal! -/
theorem cell_nineteenth_left_subdiag_closed_form_of_ge_eleven (t : Nat) (ht : 11 ≤ t) :
    cell (t + 19) (-(t : Int)) = decide (t % 4 = 0 ∨ t % 4 = 3) := by
  have hstep : ∀ (u : Nat), 10 ≤ u →
      cell (u + 19) (-(u : Int)) =
        rule (decide ((u + 1) % 4 = 2))
             (decide (u % 4 = 0 ∨ u % 4 = 3))
             (cell ((u - 1) + 19) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 19 : Nat) = ((u - 1) + 1) + (17 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 17 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_seventeenth_left_subdiag_closed_form_of_ge_eight (u + 1) (by omega),
        cell_eighteenth_left_subdiag_closed_form_of_ge_ten u hu]
  have hmod0 : ∀ (u : Nat), 10 ≤ u → u % 4 = 0 → cell (u + 19) (-(u : Int)) = true := by
    intro u hu hm0
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 2) := by omega
    simp [hL, hm0]
    cases cell ((u - 1) + 19) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod3 : ∀ (u : Nat), 10 ≤ u → u % 4 = 3 → cell (u + 19) (-(u : Int)) = true := by
    intro u hu hm3
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 2) := by omega
    simp [hL, hm3]
    cases cell ((u - 1) + 19) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod1 : ∀ (u : Nat), 11 ≤ u → u % 4 = 1 → cell (u + 19) (-(u : Int)) = false := by
    intro u hu hm1
    have hR : cell ((u - 1) + 19) (-((u - 1 : Nat) : Int)) = true :=
      hmod0 (u - 1) (by omega) (by omega)
    rw [hstep u (by omega), hR]
    have hL : (u + 1) % 4 = 2 := by omega
    simp [hL, hm1]
    rfl
  by_cases hm0 : t % 4 = 0
  · rw [hmod0 t (by omega) hm0]
    simp [hm0]
  · by_cases hm3 : t % 4 = 3
    · rw [hmod3 t (by omega) hm3]
      simp [hm3]
    · by_cases hm1 : t % 4 = 1
      · rw [hmod1 t ht hm1]
        simp [hm1]
      · have hm2 : t % 4 = 2 := by omega
        have hR : cell ((t - 1) + 19) (-((t - 1 : Nat) : Int)) = false :=
          hmod1 (t - 1) (by omega) (by omega)
        rw [hstep t (by omega), hR]
        have hL : ¬ ((t + 1) % 4 = 2) := by omega
        simp [hL, hm2]
        rfl

/-- **Section 3 Proof-Mined Theorem 34x (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 20th Left Sub-Diagonal Period-4 Law (`t ≥ 11`)**:
    For all `t ≥ 11`, `cell (t + 20) (-t) = decide (t % 4 = 0 ∨ t % 4 = 1)` (`true, true, false, false` mod 4),
    matching the 15th and 8th left sub-diagonals! -/
theorem cell_twentieth_left_subdiag_closed_form_of_ge_eleven (t : Nat) (ht : 11 ≤ t) :
    cell (t + 20) (-(t : Int)) = decide (t % 4 = 0 ∨ t % 4 = 1) := by
  have hstep : ∀ (u : Nat), 11 ≤ u →
      cell (u + 20) (-(u : Int)) =
        rule (decide ((u + 1) % 4 = 0 ∨ (u + 1) % 4 = 3))
             (decide (u % 4 = 0 ∨ u % 4 = 3))
             (cell ((u - 1) + 20) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 20 : Nat) = ((u - 1) + 1) + (18 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 18 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_eighteenth_left_subdiag_closed_form_of_ge_ten (u + 1) (by omega),
        cell_nineteenth_left_subdiag_closed_form_of_ge_eleven u hu]
  have hmod3 : ∀ (u : Nat), 11 ≤ u → u % 4 = 3 → cell (u + 20) (-(u : Int)) = false := by
    intro u hu hm3
    rw [hstep u hu]
    have hL : (u + 1) % 4 = 0 := by omega
    simp [hL, hm3]
    cases cell ((u - 1) + 20) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod0 : ∀ (u : Nat), 11 ≤ u → u % 4 = 0 → cell (u + 20) (-(u : Int)) = true := by
    intro u hu hm0
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 0 ∨ (u + 1) % 4 = 3) := by omega
    simp [hL, hm0]
    cases cell ((u - 1) + 20) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod1 : ∀ (u : Nat), 12 ≤ u → u % 4 = 1 → cell (u + 20) (-(u : Int)) = true := by
    intro u hu hm1
    have hR : cell ((u - 1) + 20) (-((u - 1 : Nat) : Int)) = true :=
      hmod0 (u - 1) (by omega) (by omega)
    rw [hstep u (by omega), hR]
    have hL : ¬ ((u + 1) % 4 = 0 ∨ (u + 1) % 4 = 3) := by omega
    simp [hL, hm1]
    rfl
  by_cases hm3 : t % 4 = 3
  · rw [hmod3 t ht hm3]
    simp [hm3]
  · by_cases hm0 : t % 4 = 0
    · rw [hmod0 t ht hm0]
      simp [hm0]
    · by_cases hm1 : t % 4 = 1
      · rw [hmod1 t (by omega) hm1]
        simp [hm1]
      · have hm2 : t % 4 = 2 := by omega
        have hR : cell ((t - 1) + 20) (-((t - 1 : Nat) : Int)) = true :=
          hmod1 (t - 1) (by omega) (by omega)
        rw [hstep t ht, hR]
        have hL : (t + 1) % 4 = 3 := by omega
        simp [hL, hm2]
        rfl

/-- **Section 3 Proof-Mined Theorem 34y (`0 sorry`, Constructive, `0 Classical.choice`) — Complementary-Zero Pair Law for 19th and 20th Sub-Diagonals (`31 ≤ u`)**:
    For EVERY `u ≥ 31`, at least one of `cell u (-(u - 19))` and `cell u (-(u - 20))` is `true`! -/
theorem cell_nineteenth_or_twentieth_left_subdiag_true_of_ge_thirty_one {u : Nat} (hu31 : 31 ≤ u) :
    cell u (-((u - 19 : Nat) : Int)) = true ∨
    cell u (-((u - 20 : Nat) : Int)) = true := by
  by_cases hm01 : (u - 20) % 4 = 0 ∨ (u - 20) % 4 = 1
  · right
    have hu_eq : u = (u - 20) + 20 := by omega
    have hsub := cell_twentieth_left_subdiag_closed_form_of_ge_eleven (u - 20) (by omega)
    rw [← hu_eq] at hsub
    rw [hsub]
    simp [hm01]
  · left
    have hu_eq : u = (u - 19) + 19 := by omega
    have hsub := cell_nineteenth_left_subdiag_closed_form_of_ge_eleven (u - 19) (by omega)
    rw [← hu_eq] at hsub
    rw [hsub]
    have hm03 : (u - 19) % 4 = 0 ∨ (u - 19) % 4 = 3 := by omega
    simp [hm03]

/-- **Section 3 Proof-Mined Theorem 34z (`0 sorry`, Constructive, `0 Classical.choice`) — `(u - 19)` Subcone Non-Agreement via 19th/20th Complementary-Zero Pair (`t + 20 < u`)**:
    For ANY `t, u : Nat` with `t + 20 < u` and `31 ≤ u`, `BandAgree (u - 19) t u` is impossible! -/
theorem not_bandAgree_sub_nineteen_of_lt_sub_twenty {t u : Nat}
    (hgt20 : t + 20 < u) (hu31 : 31 ≤ u) :
    ¬ BandAgree (u - 19) t u := by
  intro hband
  rcases cell_nineteenth_or_twentieth_left_subdiag_true_of_ge_thirty_one hu31 with h19 | h20
  · have heq := hband (u - 20) (by omega)
    have hidx : -((u - 20 + 1 : Nat) : Int) = -((u - 19 : Nat) : Int) := by omega
    rw [hidx, h19] at heq
    have hfalse := cell_eq_false_of_lt t (-((u - 19 : Nat) : Int)) (by omega)
    rw [hfalse] at heq
    contradiction
  · have heq := hband (u - 21) (by omega)
    have hidx : -((u - 21 + 1 : Nat) : Int) = -((u - 20 : Nat) : Int) := by omega
    rw [hidx, h20] at heq
    have hfalse := cell_eq_false_of_lt t (-((u - 20 : Nat) : Int)) (by omega)
    rw [hfalse] at heq
    contradiction

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1g. Complete Period-4 Cascade (Sub-Diagonals 21..27), 28th Zero Wall, 29th Period-8 Doubling, & 30th All-True Wall (`0 sorryAx`, `0 Classical.choice`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Section 3 Proof-Mined Theorem 35a (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 21st Left Sub-Diagonal Period-4 Law (`t ≥ 12`)**:
    For all `t ≥ 12`, `cell (t + 21) (-t) = decide (t % 4 ≠ 2)` (`true, true, false, true` mod 4),
    matching the 13th left sub-diagonal! -/
theorem cell_twenty_first_left_subdiag_closed_form_of_ge_twelve (t : Nat) (ht : 12 ≤ t) :
    cell (t + 21) (-(t : Int)) = decide (t % 4 ≠ 2) := by
  have hstep : ∀ (u : Nat), 11 ≤ u →
      cell (u + 21) (-(u : Int)) =
        rule (decide ((u + 1) % 4 = 0 ∨ (u + 1) % 4 = 3))
             (decide (u % 4 = 0 ∨ u % 4 = 1))
             (cell ((u - 1) + 21) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 21 : Nat) = ((u - 1) + 1) + (19 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 19 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_nineteenth_left_subdiag_closed_form_of_ge_eleven (u + 1) (by omega),
        cell_twentieth_left_subdiag_closed_form_of_ge_eleven u hu]
  have hmod0 : ∀ (u : Nat), 11 ≤ u → u % 4 = 0 → cell (u + 21) (-(u : Int)) = true := by
    intro u hu hm0
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 0 ∨ (u + 1) % 4 = 3) := by omega
    simp [hL, hm0]
    cases cell ((u - 1) + 21) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod1 : ∀ (u : Nat), 11 ≤ u → u % 4 = 1 → cell (u + 21) (-(u : Int)) = true := by
    intro u hu hm1
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 0 ∨ (u + 1) % 4 = 3) := by omega
    simp [hL, hm1]
    cases cell ((u - 1) + 21) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod2 : ∀ (u : Nat), 12 ≤ u → u % 4 = 2 → cell (u + 21) (-(u : Int)) = false := by
    intro u hu hm2
    have hR : cell ((u - 1) + 21) (-((u - 1 : Nat) : Int)) = true :=
      hmod1 (u - 1) (by omega) (by omega)
    rw [hstep u (by omega), hR]
    have hL : (u + 1) % 4 = 3 := by omega
    simp [hL, hm2]
    rfl
  by_cases hm0 : t % 4 = 0
  · rw [hmod0 t (by omega) hm0]
    simp [hm0]
  · by_cases hm1 : t % 4 = 1
    · rw [hmod1 t (by omega) hm1]
      simp [hm1]
    · by_cases hm2 : t % 4 = 2
      · rw [hmod2 t ht hm2]
        simp [hm2]
      · have hm3 : t % 4 = 3 := by omega
        have hR : cell ((t - 1) + 21) (-((t - 1 : Nat) : Int)) = false :=
          hmod2 (t - 1) (by omega) (by omega)
        rw [hstep t (by omega), hR]
        have hL : (t + 1) % 4 = 0 := by omega
        simp [hL, hm3]
        rfl

/-- **Section 3 Proof-Mined Theorem 35b (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 22nd Left Sub-Diagonal Period-4 Law (`t ≥ 12`)**:
    For all `t ≥ 12`, `cell (t + 22) (-t) = decide (t % 4 = 1 ∨ t % 4 = 2)` (`false, true, true, false` mod 4),
    matching the 10th left sub-diagonal! -/
theorem cell_twenty_second_left_subdiag_closed_form_of_ge_twelve (t : Nat) (ht : 12 ≤ t) :
    cell (t + 22) (-(t : Int)) = decide (t % 4 = 1 ∨ t % 4 = 2) := by
  have hstep : ∀ (u : Nat), 12 ≤ u →
      cell (u + 22) (-(u : Int)) =
        rule (decide ((u + 1) % 4 = 0 ∨ (u + 1) % 4 = 1))
             (decide (u % 4 ≠ 2))
             (cell ((u - 1) + 22) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 22 : Nat) = ((u - 1) + 1) + (20 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 20 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_twentieth_left_subdiag_closed_form_of_ge_eleven (u + 1) (by omega),
        cell_twenty_first_left_subdiag_closed_form_of_ge_twelve u hu]
  have hmod0 : ∀ (u : Nat), 12 ≤ u → u % 4 = 0 → cell (u + 22) (-(u : Int)) = false := by
    intro u hu hm0
    rw [hstep u hu]
    have hL : (u + 1) % 4 = 1 := by omega
    simp [hL, hm0]
    cases cell ((u - 1) + 22) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod1 : ∀ (u : Nat), 12 ≤ u → u % 4 = 1 → cell (u + 22) (-(u : Int)) = true := by
    intro u hu hm1
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 0 ∨ (u + 1) % 4 = 1) := by omega
    simp [hL, hm1]
    cases cell ((u - 1) + 22) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod3 : ∀ (u : Nat), 12 ≤ u → u % 4 = 3 → cell (u + 22) (-(u : Int)) = false := by
    intro u hu hm3
    rw [hstep u hu]
    have hL : (u + 1) % 4 = 0 := by omega
    simp [hL, hm3]
    cases cell ((u - 1) + 22) (-((u - 1 : Nat) : Int)) <;> rfl
  by_cases hm0 : t % 4 = 0
  · rw [hmod0 t ht hm0]
    simp [hm0]
  · by_cases hm1 : t % 4 = 1
    · rw [hmod1 t ht hm1]
      simp [hm1]
    · by_cases hm3 : t % 4 = 3
      · rw [hmod3 t ht hm3]
        simp [hm3]
      · have hm2 : t % 4 = 2 := by omega
        have hR : cell ((t - 1) + 22) (-((t - 1 : Nat) : Int)) = true :=
          hmod1 (t - 1) (by omega) (by omega)
        rw [hstep t ht, hR]
        have hL : ¬ ((t + 1) % 4 = 0 ∨ (t + 1) % 4 = 1) := by omega
        simp [hL, hm2]
        rfl

/-- **Section 3 Proof-Mined Theorem 35c (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 23rd Left Sub-Diagonal Period-2 Law (`t ≥ 13`)**:
    For all `t ≥ 13`, `cell (t + 23) (-t) = decide (t % 4 = 1 ∨ t % 4 = 3)` (`false, true, false, true` mod 4),
    collapsing back to period 2 and matching the 6th left sub-diagonal! -/
theorem cell_twenty_third_left_subdiag_closed_form_of_ge_thirteen (t : Nat) (ht : 13 ≤ t) :
    cell (t + 23) (-(t : Int)) = decide (t % 4 = 1 ∨ t % 4 = 3) := by
  have hstep : ∀ (u : Nat), 12 ≤ u →
      cell (u + 23) (-(u : Int)) =
        rule (decide ((u + 1) % 4 ≠ 2))
             (decide (u % 4 = 1 ∨ u % 4 = 2))
             (cell ((u - 1) + 23) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 23 : Nat) = ((u - 1) + 1) + (21 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 21 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_twenty_first_left_subdiag_closed_form_of_ge_twelve (u + 1) (by omega),
        cell_twenty_second_left_subdiag_closed_form_of_ge_twelve u hu]
  have hmod1 : ∀ (u : Nat), 12 ≤ u → u % 4 = 1 → cell (u + 23) (-(u : Int)) = true := by
    intro u hu hm1
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 ≠ 2) := by omega
    simp [hL, hm1]
    cases cell ((u - 1) + 23) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod2 : ∀ (u : Nat), 12 ≤ u → u % 4 = 2 → cell (u + 23) (-(u : Int)) = false := by
    intro u hu hm2
    rw [hstep u hu]
    have hL : (u + 1) % 4 ≠ 2 := by omega
    simp [hL, hm2]
    cases cell ((u - 1) + 23) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod3 : ∀ (u : Nat), 13 ≤ u → u % 4 = 3 → cell (u + 23) (-(u : Int)) = true := by
    intro u hu hm3
    have hR : cell ((u - 1) + 23) (-((u - 1 : Nat) : Int)) = false :=
      hmod2 (u - 1) (by omega) (by omega)
    rw [hstep u (by omega), hR]
    have hL : (u + 1) % 4 ≠ 2 := by omega
    simp [hL, hm3]
    rfl
  by_cases hm1 : t % 4 = 1
  · rw [hmod1 t (by omega) hm1]
    simp [hm1]
  · by_cases hm2 : t % 4 = 2
    · rw [hmod2 t (by omega) hm2]
      simp [hm2]
    · by_cases hm3 : t % 4 = 3
      · rw [hmod3 t ht hm3]
        simp [hm3]
      · have hm0 : t % 4 = 0 := by omega
        have hR : cell ((t - 1) + 23) (-((t - 1 : Nat) : Int)) = true :=
          hmod3 (t - 1) (by omega) (by omega)
        rw [hstep t (by omega), hR]
        have hL : (t + 1) % 4 ≠ 2 := by omega
        simp [hL, hm0]
        rfl

/-- **Section 3 Proof-Mined Theorem 35d (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 24th Left Sub-Diagonal Period-4 Law (`t ≥ 14`)**:
    For all `t ≥ 14`, `cell (t + 24) (-t) = decide (t % 4 = 3)` (`false, false, false, true` mod 4),
    matching the `+1`-shift of the 11th and 17th left sub-diagonals! -/
theorem cell_twenty_fourth_left_subdiag_closed_form_of_ge_fourteen (t : Nat) (ht : 14 ≤ t) :
    cell (t + 24) (-(t : Int)) = decide (t % 4 = 3) := by
  have hstep : ∀ (u : Nat), 13 ≤ u →
      cell (u + 24) (-(u : Int)) =
        rule (decide ((u + 1) % 4 = 1 ∨ (u + 1) % 4 = 2))
             (decide (u % 4 = 1 ∨ u % 4 = 3))
             (cell ((u - 1) + 24) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 24 : Nat) = ((u - 1) + 1) + (22 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 22 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_twenty_second_left_subdiag_closed_form_of_ge_twelve (u + 1) (by omega),
        cell_twenty_third_left_subdiag_closed_form_of_ge_thirteen u hu]
  have hmod1 : ∀ (u : Nat), 13 ≤ u → u % 4 = 1 → cell (u + 24) (-(u : Int)) = false := by
    intro u hu hm1
    rw [hstep u hu]
    have hL : (u + 1) % 4 = 2 := by omega
    simp [hL, hm1]
    cases cell ((u - 1) + 24) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod3 : ∀ (u : Nat), 13 ≤ u → u % 4 = 3 → cell (u + 24) (-(u : Int)) = true := by
    intro u hu hm3
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 1 ∨ (u + 1) % 4 = 2) := by omega
    simp [hL, hm3]
    cases cell ((u - 1) + 24) (-((u - 1 : Nat) : Int)) <;> rfl
  by_cases hm1 : t % 4 = 1
  · rw [hmod1 t (by omega) hm1]
    simp [hm1]
  · by_cases hm3 : t % 4 = 3
    · rw [hmod3 t (by omega) hm3]
      simp [hm3]
    · by_cases hm2 : t % 4 = 2
      · have hR : cell ((t - 1) + 24) (-((t - 1 : Nat) : Int)) = false :=
          hmod1 (t - 1) (by omega) (by omega)
        rw [hstep t (by omega), hR]
        have hL : ¬ ((t + 1) % 4 = 1 ∨ (t + 1) % 4 = 2) := by omega
        simp [hL, hm2]
        rfl
      · have hm0 : t % 4 = 0 := by omega
        have hR : cell ((t - 1) + 24) (-((t - 1 : Nat) : Int)) = true :=
          hmod3 (t - 1) (by omega) (by omega)
        rw [hstep t (by omega), hR]
        have hL : (t + 1) % 4 = 1 := by omega
        simp [hL, hm0]
        rfl

/-- **Section 3 Proof-Mined Theorem 35e (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 25th Left Sub-Diagonal Period-4 Law (`t ≥ 15`)**:
    For all `t ≥ 15`, `cell (t + 25) (-t) = decide (t % 4 = 2 ∨ t % 4 = 3)` (`false, false, true, true` mod 4),
    matching the 14th left sub-diagonal! -/
theorem cell_twenty_fifth_left_subdiag_closed_form_of_ge_fifteen (t : Nat) (ht : 15 ≤ t) :
    cell (t + 25) (-(t : Int)) = decide (t % 4 = 2 ∨ t % 4 = 3) := by
  have hstep : ∀ (u : Nat), 14 ≤ u →
      cell (u + 25) (-(u : Int)) =
        rule (decide ((u + 1) % 4 = 1 ∨ (u + 1) % 4 = 3))
             (decide (u % 4 = 3))
             (cell ((u - 1) + 25) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 25 : Nat) = ((u - 1) + 1) + (23 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 23 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_twenty_third_left_subdiag_closed_form_of_ge_thirteen (u + 1) (by omega),
        cell_twenty_fourth_left_subdiag_closed_form_of_ge_fourteen u hu]
  have hmod3 : ∀ (u : Nat), 14 ≤ u → u % 4 = 3 → cell (u + 25) (-(u : Int)) = true := by
    intro u hu hm3
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 1 ∨ (u + 1) % 4 = 3) := by omega
    simp [hL, hm3]
    cases cell ((u - 1) + 25) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod0 : ∀ (u : Nat), 15 ≤ u → u % 4 = 0 → cell (u + 25) (-(u : Int)) = false := by
    intro u hu hm0
    have hR : cell ((u - 1) + 25) (-((u - 1 : Nat) : Int)) = true :=
      hmod3 (u - 1) (by omega) (by omega)
    rw [hstep u (by omega), hR]
    have hL : (u + 1) % 4 = 1 := by omega
    simp [hL, hm0]
    rfl
  have hmod1 : ∀ (u : Nat), 16 ≤ u → u % 4 = 1 → cell (u + 25) (-(u : Int)) = false := by
    intro u hu hm1
    have hR : cell ((u - 1) + 25) (-((u - 1 : Nat) : Int)) = false :=
      hmod0 (u - 1) (by omega) (by omega)
    rw [hstep u (by omega), hR]
    have hL : ¬ ((u + 1) % 4 = 1 ∨ (u + 1) % 4 = 3) := by omega
    simp [hL, hm1]
    rfl
  by_cases hm3 : t % 4 = 3
  · rw [hmod3 t (by omega) hm3]
    simp [hm3]
  · by_cases hm0 : t % 4 = 0
    · rw [hmod0 t ht hm0]
      simp [hm0]
    · by_cases hm1 : t % 4 = 1
      · rw [hmod1 t (by omega) hm1]
        simp [hm1]
      · have hm2 : t % 4 = 2 := by omega
        have hR : cell ((t - 1) + 25) (-((t - 1 : Nat) : Int)) = false :=
          hmod1 (t - 1) (by omega) (by omega)
        rw [hstep t (by omega), hR]
        have hL : (t + 1) % 4 = 3 := by omega
        simp [hL, hm2]
        rfl

/-- **Section 3 Proof-Mined Theorem 35f (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 26th Left Sub-Diagonal Period-4 Law (`t ≥ 15`)**:
    For all `t ≥ 15`, `cell (t + 26) (-t) = decide (t % 4 ≠ 2)` (`true, true, false, true` mod 4),
    matching the 21st and 13th left sub-diagonals! -/
theorem cell_twenty_sixth_left_subdiag_closed_form_of_ge_fifteen (t : Nat) (ht : 15 ≤ t) :
    cell (t + 26) (-(t : Int)) = decide (t % 4 ≠ 2) := by
  have hstep : ∀ (u : Nat), 15 ≤ u →
      cell (u + 26) (-(u : Int)) =
        rule (decide ((u + 1) % 4 = 3))
             (decide (u % 4 = 2 ∨ u % 4 = 3))
             (cell ((u - 1) + 26) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 26 : Nat) = ((u - 1) + 1) + (24 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 24 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_twenty_fourth_left_subdiag_closed_form_of_ge_fourteen (u + 1) (by omega),
        cell_twenty_fifth_left_subdiag_closed_form_of_ge_fifteen u hu]
  have hmod2 : ∀ (u : Nat), 15 ≤ u → u % 4 = 2 → cell (u + 26) (-(u : Int)) = false := by
    intro u hu hm2
    rw [hstep u hu]
    have hL : (u + 1) % 4 = 3 := by omega
    simp [hL, hm2]
    cases cell ((u - 1) + 26) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod3 : ∀ (u : Nat), 15 ≤ u → u % 4 = 3 → cell (u + 26) (-(u : Int)) = true := by
    intro u hu hm3
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 3) := by omega
    simp [hL, hm3]
    cases cell ((u - 1) + 26) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod0 : ∀ (u : Nat), 16 ≤ u → u % 4 = 0 → cell (u + 26) (-(u : Int)) = true := by
    intro u hu hm0
    have hR : cell ((u - 1) + 26) (-((u - 1 : Nat) : Int)) = true :=
      hmod3 (u - 1) (by omega) (by omega)
    rw [hstep u (by omega), hR]
    have hL : ¬ ((u + 1) % 4 = 3) := by omega
    simp [hL, hm0]
    rfl
  by_cases hm2 : t % 4 = 2
  · rw [hmod2 t ht hm2]
    simp [hm2]
  · by_cases hm3 : t % 4 = 3
    · rw [hmod3 t ht hm3]
      simp [hm3]
    · by_cases hm0 : t % 4 = 0
      · rw [hmod0 t (by omega) hm0]
        simp [hm0]
      · have hm1 : t % 4 = 1 := by omega
        have hR : cell ((t - 1) + 26) (-((t - 1 : Nat) : Int)) = true :=
          hmod0 (t - 1) (by omega) (by omega)
        rw [hstep t ht, hR]
        have hL : ¬ ((t + 1) % 4 = 3) := by omega
        simp [hL, hm1]
        rfl

/-- **Section 3 Proof-Mined Theorem 35g (`0 sorry`, Constructive, `0 Classical.choice`) — Closed-Form 27th Left Sub-Diagonal Period-4 Law (`t ≥ 15`)**:
    For all `t ≥ 15`, `cell (t + 27) (-t) = decide (t % 4 ≠ 1)` (`true, false, true, true` mod 4),
    matching the 16th left sub-diagonal and the `+1`-shift of the 26th left sub-diagonal! -/
theorem cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen (t : Nat) (ht : 15 ≤ t) :
    cell (t + 27) (-(t : Int)) = decide (t % 4 ≠ 1) := by
  have hstep : ∀ (u : Nat), 15 ≤ u →
      cell (u + 27) (-(u : Int)) =
        rule (decide ((u + 1) % 4 = 2 ∨ (u + 1) % 4 = 3))
             (decide (u % 4 ≠ 2))
             (cell ((u - 1) + 27) (-((u - 1 : Nat) : Int))) := by
    intro u hu
    have hu_eq : (u + 27 : Nat) = ((u - 1) + 1) + (25 + 2) := by omega
    have hidx : (-(u : Int)) = -(((u - 1) + 1 : Nat) : Int) := by omega
    rw [hu_eq, hidx, subdiag_step_eq_rule 25 (u - 1)]
    have h1 : (u - 1) + 2 = u + 1 := by omega
    have h2 : (u - 1) + 1 = u := by omega
    rw [h1, h2,
        cell_twenty_fifth_left_subdiag_closed_form_of_ge_fifteen (u + 1) (by omega),
        cell_twenty_sixth_left_subdiag_closed_form_of_ge_fifteen u hu]
  have hmod0 : ∀ (u : Nat), 15 ≤ u → u % 4 = 0 → cell (u + 27) (-(u : Int)) = true := by
    intro u hu hm0
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 2 ∨ (u + 1) % 4 = 3) := by omega
    simp [hL, hm0]
    cases cell ((u - 1) + 27) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod1 : ∀ (u : Nat), 15 ≤ u → u % 4 = 1 → cell (u + 27) (-(u : Int)) = false := by
    intro u hu hm1
    rw [hstep u hu]
    have hL : (u + 1) % 4 = 2 := by omega
    simp [hL, hm1]
    cases cell ((u - 1) + 27) (-((u - 1 : Nat) : Int)) <;> rfl
  have hmod3 : ∀ (u : Nat), 15 ≤ u → u % 4 = 3 → cell (u + 27) (-(u : Int)) = true := by
    intro u hu hm3
    rw [hstep u hu]
    have hL : ¬ ((u + 1) % 4 = 2 ∨ (u + 1) % 4 = 3) := by omega
    simp [hL, hm3]
    cases cell ((u - 1) + 27) (-((u - 1 : Nat) : Int)) <;> rfl
  by_cases hm0 : t % 4 = 0
  · rw [hmod0 t ht hm0]
    simp [hm0]
  · by_cases hm1 : t % 4 = 1
    · rw [hmod1 t ht hm1]
      simp [hm1]
    · by_cases hm3 : t % 4 = 3
      · rw [hmod3 t ht hm3]
        simp [hm3]
      · have hm2 : t % 4 = 2 := by omega
        have hR : cell ((t - 1) + 27) (-((t - 1 : Nat) : Int)) = false :=
          hmod1 (t - 1) (by omega) (by omega)
        rw [hstep t ht, hR]
        have hL : (t + 1) % 4 = 3 := by omega
        simp [hL, hm2]
        rfl

/-- **Section 3 Proof-Mined Theorem 35h (`0 sorry`, Constructive, `0 Classical.choice`) — The 28th Left Sub-Diagonal Is the 3rd All-`false` Zero Wall (`t ≥ 15`)**:
    Because the 26th left sub-diagonal at `s + 2` (`decide ((s + 2) % 4 ≠ 2)`) equals the 27th left
    sub-diagonal at `s + 1` (`decide ((s + 1) % 4 ≠ 1)`), Theorem 34b (`parent_shift_eq_annihilates_subdiag_to_false`)
    annihilates the 28th left sub-diagonal to identically `false` (`0000...`, the 3rd zero wall after `k = 2` and `k = 7`)! -/
theorem cell_twenty_eighth_left_subdiag_false_of_ge_fifteen (t : Nat) (ht : 15 ≤ t) :
    cell (t + 28) (-(t : Int)) = false := by
  have hshift : ∀ s : Nat, 14 ≤ s →
      cell ((s + 2) + 26) (-((s + 2 : Nat) : Int)) =
      cell ((s + 1) + 27) (-((s + 1 : Nat) : Int)) := by
    intro s hs
    rw [cell_twenty_sixth_left_subdiag_closed_form_of_ge_fifteen (s + 2) (by omega),
        cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen (s + 1) (by omega)]
    by_cases h1 : (s + 1) % 4 = 1
    · have h2 : (s + 2) % 4 = 2 := by omega
      simp [h1, h2]
    · have h2 : (s + 2) % 4 ≠ 2 := by omega
      simp [h1, h2]
  have h15 : cell ((14 + 1) + (26 + 1)) (-((14 + 1 : Nat) : Int)) = true := by
    change cell (15 + 27) (-((15 : Nat) : Int)) = true
    rw [cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen 15 (Nat.le_refl 15)]
    decide
  exact parent_shift_eq_annihilates_subdiag_to_false (K := 26) (t0 := 14) hshift (Or.inr h15) t ht

/-- **Section 3 Proof-Mined Theorem 35i (`0 sorry`, Constructive, `0 Classical.choice`) — Symbolic 4-Step Parity Inversion (Period-8 Doubling) on the 29th Left Sub-Diagonal (`t ≥ 15`)**:
    Across any 4 consecutive steps `t, t+1, t+2, t+3` (`t ≥ 15`), the 27th left sub-diagonal is `true`
    three times and `false` once (odd parity), while the 28th left sub-diagonal is identically `false`.
    Therefore, without evaluating any base cell, the 29th left sub-diagonal satisfies exact half-period-4
    anti-periodicity `cell ((t + 4) + 29) (-(t + 4)) = !(cell (t + 29) (-t))` (strict period doubling `4 → 8`)! -/
theorem cell_twenty_ninth_left_subdiag_step_four_neg_of_ge_fifteen (t : Nat) (ht : 15 ≤ t) :
    cell ((t + 4) + 29) (-((t + 4 : Nat) : Int)) = !(cell (t + 29) (-(t : Int))) := by
  have hstep1 : ∀ s : Nat, 15 ≤ s →
      cell ((s + 1) + 29) (-((s + 1 : Nat) : Int)) =
        xor (decide ((s + 2) % 4 ≠ 1)) (cell (s + 29) (-(s : Int))) := by
    intro s hs
    have hrule := subdiag_step_eq_rule 27 s
    have hL := cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen (s + 2) (by omega)
    have hM := cell_twenty_eighth_left_subdiag_false_of_ge_fifteen (s + 1) (by omega)
    change cell ((s + 1) + (27 + 2)) (-((s + 1 : Nat) : Int)) = _
    rw [hrule]
    change rule (cell ((s + 2) + 27) (-((s + 2 : Nat) : Int)))
                (cell ((s + 1) + 28) (-((s + 1 : Nat) : Int)))
                (cell (s + 29) (-(s : Int))) = _
    rw [hL, hM]
    cases decide ((s + 2) % 4 ≠ 1) <;> cases cell (s + 29) (-(s : Int)) <;> rfl
  have h1 := hstep1 t ht
  have h2 := hstep1 (t + 1) (by omega)
  have h3 := hstep1 (t + 2) (by omega)
  have h4 := hstep1 (t + 3) (by omega)
  have hid4 : t + 4 = (t + 3) + 1 := by omega
  have hid3 : t + 3 = (t + 2) + 1 := by omega
  have hid2 : t + 2 = (t + 1) + 1 := by omega
  rw [hid4, h4, hid3, h3, hid2, h2, h1]
  by_cases hm0 : t % 4 = 0
  · have p2 : decide ((t + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
    have p3 : decide ((t + 1 + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
    have p4 : decide (((t + 1 + 1) + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
    have p5 : decide ((((t + 1 + 1) + 1) + 2) % 4 ≠ 1) = false := decide_eq_false (by omega)
    rw [p2, p3, p4, p5]
    cases cell (t + 29) (-(t : Int)) <;> rfl
  · by_cases hm1 : t % 4 = 1
    · have p2 : decide ((t + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
      have p3 : decide ((t + 1 + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
      have p4 : decide (((t + 1 + 1) + 2) % 4 ≠ 1) = false := decide_eq_false (by omega)
      have p5 : decide ((((t + 1 + 1) + 1) + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
      rw [p2, p3, p4, p5]
      cases cell (t + 29) (-(t : Int)) <;> rfl
    · by_cases hm2 : t % 4 = 2
      · have p2 : decide ((t + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
        have p3 : decide ((t + 1 + 2) % 4 ≠ 1) = false := decide_eq_false (by omega)
        have p4 : decide (((t + 1 + 1) + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
        have p5 : decide ((((t + 1 + 1) + 1) + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
        rw [p2, p3, p4, p5]
        cases cell (t + 29) (-(t : Int)) <;> rfl
      · have p2 : decide ((t + 2) % 4 ≠ 1) = false := decide_eq_false (by omega)
        have p3 : decide ((t + 1 + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
        have p4 : decide (((t + 1 + 1) + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
        have p5 : decide ((((t + 1 + 1) + 1) + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
        rw [p2, p3, p4, p5]
        cases cell (t + 29) (-(t : Int)) <;> rfl

/-- **Section 3 Proof-Mined Theorem 35j (`0 sorry`, Constructive, `0 Classical.choice`) — The 30th Left Sub-Diagonal Is the 3rd All-`true` Shielding Wall (`t ≥ 20`)**:
    Applying Theorem 34d (`strict_period_doubling_forces_all_true_and_neg_shift` with `k = 27, M = 4, t0 = 15`)
    to the strict period doubling on the 29th left sub-diagonal proves that for ALL `t ≥ 20`,
    `cell (t + 30) (-t) = true` (`1111...`, the 3rd permanent `1`-shielding wall after `k = 4` and `k = 9`)! -/
theorem cell_thirtieth_left_subdiag_true_of_ge_twenty (t : Nat) (ht : 20 ≤ t) :
    cell (t + 30) (-(t : Int)) = true := by
  have hk27 : SubdiagPeriodic 27 4 15 := by
    intro s hs
    rw [cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen (s + 4) (by omega),
        cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen s hs]
    have hmod : (s + 4) % 4 = s % 4 := by omega
    rw [hmod]
  have hzero28 : ∀ s : Nat, 15 ≤ s →
      cell ((s + 1) + 28) (-((s + 1 : Nat) : Int)) = false := by
    intro s hs
    exact cell_twenty_eighth_left_subdiag_false_of_ge_fifteen (s + 1) (by omega)
  have hstrict29 : xor (cell ((15 + 4) + 29) (-((15 + 4 : Nat) : Int)))
                       (cell (15 + 29) (-(15 : Int))) = true := by
    rw [cell_twenty_ninth_left_subdiag_step_four_neg_of_ge_fifteen 15 (Nat.le_refl 15)]
    cases cell (15 + 29) (-(15 : Int)) <;> rfl
  exact (strict_period_doubling_forces_all_true_and_neg_shift hk27 hzero28 hstrict29).1 t ht

/-- **Section 3 Proof-Mined Theorem 35k (`0 sorry`, Constructive, `0 Classical.choice`) — `(u - 30)` Subcone Non-Agreement via the 30th All-`true` Shielding Wall (`t + 30 < u`, `50 ≤ u`)**:
    Because `cell u (-(u - 30)) = true` for all `u ≥ 50` while `cell t (-(u - 30)) = false` whenever
    `t + 30 < u`, `BandAgree (u - 30) t u` is impossible for ANY `t, u` with `t + 30 < u` and `50 ≤ u`! -/
theorem not_bandAgree_sub_thirty_of_lt_sub_thirty {t u : Nat}
    (hgt30 : t + 30 < u) (hu50 : 50 ≤ u) :
    ¬ BandAgree (u - 30) t u := by
  intro hband
  have heq := hband (u - 31) (by omega)
  have hidx : -((u - 31 + 1 : Nat) : Int) = -((u - 30 : Nat) : Int) := by omega
  rw [hidx] at heq
  have hu_eq : u = (u - 30) + 30 := by omega
  have htrue : cell u (-((u - 30 : Nat) : Int)) = true := by
    have h30 := cell_thirtieth_left_subdiag_true_of_ge_twenty (u - 30) (by omega)
    rw [← hu_eq] at h30
    exact h30
  have hfalse : cell t (-((u - 30 : Nat) : Int)) = false :=
    cell_eq_false_of_lt t (-((u - 30 : Nat) : Int)) (by omega)
  rw [htrue, hfalse] at heq
  contradiction

/-- **Section 3 Proof-Mined Corollary 35l (`0 sorry`, Constructive, `0 Classical.choice`) — `(u - 30)` Subcone `BandCollision` Extraction (`t + 30 < u`, `50 ≤ u`)**:
    For any phase-aligned pair `T ≤ t < u` with `t + 30 < u` and `50 ≤ u`, any `BandAgree W t u`
    produces an exact `BandCollision T P d t u` at depth `W ≤ d < u - 30`. -/
theorem sharpened_subcone_bandCollision_of_lt_sub_thirty {T P W t u : Nat}
    (ht : T ≤ t) (hgt30 : t + 30 < u) (hu50 : 50 ≤ u) (hphase : t % P = u % P)
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d < u - 30 ∧ BandCollision T P d t u := by
  have hu : T ≤ u := by omega
  have hnot30 : ¬ BandAgree (u - 30) t u :=
    not_bandAgree_sub_thirty_of_lt_sub_thirty hgt30 hu50
  obtain ⟨d, hd_lt, hband_d, hne_d⟩ :=
    exists_minimal_discrepancy_of_not_bandAgree (u - 30) hnot30
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  exact ⟨d, hWd, hd_lt, ⟨ht, hu, hphase, hband_d, hne_d⟩⟩

/-- **Section 3 Proof-Mined Theorem 35m (`0 sorry`, Constructive, `0 Classical.choice`) — Complementary-Zero Pair Law for 21st and 22nd Sub-Diagonals (`34 ≤ u`)**:
    For EVERY `u ≥ 34`, at least one of `cell u (-(u - 21))` and `cell u (-(u - 22))` is `true`! -/
theorem cell_twenty_first_or_twenty_second_left_subdiag_true_of_ge_thirty_four {u : Nat} (hu34 : 34 ≤ u) :
    cell u (-((u - 21 : Nat) : Int)) = true ∨
    cell u (-((u - 22 : Nat) : Int)) = true := by
  by_cases hm2 : (u - 21) % 4 = 2
  · right
    have hu_eq : u = (u - 22) + 22 := by omega
    have hsub := cell_twenty_second_left_subdiag_closed_form_of_ge_twelve (u - 22) (by omega)
    rw [← hu_eq] at hsub
    rw [hsub]
    have hm12 : (u - 22) % 4 = 1 ∨ (u - 22) % 4 = 2 := by omega
    simp [hm12]
  · left
    have hu_eq : u = (u - 21) + 21 := by omega
    have hsub := cell_twenty_first_left_subdiag_closed_form_of_ge_twelve (u - 21) (by omega)
    rw [← hu_eq] at hsub
    rw [hsub]
    simp [hm2]

/-- **Section 3 Proof-Mined Theorem 35n (`0 sorry`, Constructive, `0 Classical.choice`) — `(u - 21)` Subcone Non-Agreement via 21st/22nd Complementary-Zero Pair (`t + 22 < u`, `34 ≤ u`)**:
    For ANY `t, u : Nat` with `t + 22 < u` and `34 ≤ u`, `BandAgree (u - 21) t u` is impossible! -/
theorem not_bandAgree_sub_twenty_one_of_lt_sub_twenty_two {t u : Nat}
    (hgt22 : t + 22 < u) (hu34 : 34 ≤ u) :
    ¬ BandAgree (u - 21) t u := by
  intro hband
  rcases cell_twenty_first_or_twenty_second_left_subdiag_true_of_ge_thirty_four hu34 with h21 | h22
  · have heq := hband (u - 22) (by omega)
    have hidx : -((u - 22 + 1 : Nat) : Int) = -((u - 21 : Nat) : Int) := by omega
    rw [hidx, h21] at heq
    have hfalse := cell_eq_false_of_lt t (-((u - 21 : Nat) : Int)) (by omega)
    rw [hfalse] at heq
    contradiction
  · have heq := hband (u - 23) (by omega)
    have hidx : -((u - 23 + 1 : Nat) : Int) = -((u - 22 : Nat) : Int) := by omega
    rw [hidx, h22] at heq
    have hfalse := cell_eq_false_of_lt t (-((u - 22 : Nat) : Int)) (by omega)
    rw [hfalse] at heq
    contradiction

/-- **Section 3 Proof-Mined Theorem 35o (`0 sorry`, Constructive, `0 Classical.choice`) — Complementary-Zero Pair Law for 25th and 26th Sub-Diagonals (`41 ≤ u`)**:
    For EVERY `u ≥ 41`, at least one of `cell u (-(u - 25))` and `cell u (-(u - 26))` is `true`! -/
theorem cell_twenty_fifth_or_twenty_sixth_left_subdiag_true_of_ge_forty_one {u : Nat} (hu41 : 41 ≤ u) :
    cell u (-((u - 25 : Nat) : Int)) = true ∨
    cell u (-((u - 26 : Nat) : Int)) = true := by
  by_cases hm2 : (u - 26) % 4 = 2
  · left
    have hu_eq : u = (u - 25) + 25 := by omega
    have hsub := cell_twenty_fifth_left_subdiag_closed_form_of_ge_fifteen (u - 25) (by omega)
    rw [← hu_eq] at hsub
    rw [hsub]
    have hm23 : (u - 25) % 4 = 2 ∨ (u - 25) % 4 = 3 := by omega
    simp [hm23]
  · right
    have hu_eq : u = (u - 26) + 26 := by omega
    have hsub := cell_twenty_sixth_left_subdiag_closed_form_of_ge_fifteen (u - 26) (by omega)
    rw [← hu_eq] at hsub
    rw [hsub]
    simp [hm2]

/-- **Section 3 Proof-Mined Theorem 35p (`0 sorry`, Constructive, `0 Classical.choice`) — `(u - 25)` Subcone Non-Agreement via 25th/26th Complementary-Zero Pair (`t + 26 < u`, `41 ≤ u`)**:
    For ANY `t, u : Nat` with `t + 26 < u` and `41 ≤ u`, `BandAgree (u - 25) t u` is impossible! -/
theorem not_bandAgree_sub_twenty_five_of_lt_sub_twenty_six {t u : Nat}
    (hgt26 : t + 26 < u) (hu41 : 41 ≤ u) :
    ¬ BandAgree (u - 25) t u := by
  intro hband
  rcases cell_twenty_fifth_or_twenty_sixth_left_subdiag_true_of_ge_forty_one hu41 with h25 | h26
  · have heq := hband (u - 26) (by omega)
    have hidx : -((u - 26 + 1 : Nat) : Int) = -((u - 25 : Nat) : Int) := by omega
    rw [hidx, h25] at heq
    have hfalse := cell_eq_false_of_lt t (-((u - 25 : Nat) : Int)) (by omega)
    rw [hfalse] at heq
    contradiction
  · have heq := hband (u - 27) (by omega)
    have hidx : -((u - 27 + 1 : Nat) : Int) = -((u - 26 : Nat) : Int) := by omega
    rw [hidx, h26] at heq
    have hfalse := cell_eq_false_of_lt t (-((u - 26 : Nat) : Int)) (by omega)
    rw [hfalse] at heq
    contradiction

/-- Exact period-4 specification table `subdiagMod4Spec k r` for left sub-diagonals
    `k ∈ {0..28, 30}` at residue `r = s % 4`. -/
def subdiagMod4Spec (k r : Nat) : Bool :=
  match k with
  | 0 => true
  | 1 => true
  | 2 => false
  | 3 => decide (r % 2 = 0)
  | 4 => true
  | 5 => decide (r % 2 = 0)
  | 6 => decide (r % 2 = 1)
  | 7 => false
  | 8 => decide (r = 0 ∨ r = 1)
  | 9 => true
  | 10 => decide (r = 1 ∨ r = 2)
  | 11 => decide (r = 3)
  | 12 => decide (r ≠ 0)
  | 13 => decide (r ≠ 2)
  | 14 => decide (r = 2 ∨ r = 3)
  | 15 => decide (r = 0 ∨ r = 1)
  | 16 => decide (r ≠ 1)
  | 17 => decide (r = 2)
  | 18 => decide (r = 0 ∨ r = 3)
  | 19 => decide (r = 0 ∨ r = 3)
  | 20 => decide (r = 0 ∨ r = 1)
  | 21 => decide (r ≠ 2)
  | 22 => decide (r = 1 ∨ r = 2)
  | 23 => decide (r = 1 ∨ r = 3)
  | 24 => decide (r = 3)
  | 25 => decide (r = 2 ∨ r = 3)
  | 26 => decide (r ≠ 2)
  | 27 => decide (r ≠ 1)
  | 28 => false
  | 30 => true
  | _ => false

/-- **Section 3 Proof-Mined Theorem 35q (`0 sorry`, Constructive, `0 Classical.choice`) — Unified Period-4 Evaluation Law for All Left Sub-Diagonals `k ∈ {0..28, 30}` (`20 ≤ s`)**:
    For every `k ≤ 30` with `k ≠ 29` and every spatial depth `s ≥ 20`,
    `cell (s + k) (-s) = subdiagMod4Spec k (s % 4)`. -/
theorem cell_subdiag_eq_subdiagMod4Spec_of_ge_twenty {k s : Nat}
    (hk : k ≤ 30) (hk29 : k ≠ 29) (hs : 20 ≤ s) :
    cell (s + k) (-(s : Int)) = subdiagMod4Spec k (s % 4) := by
  have hmod2 : (s % 4) % 2 = s % 2 := by omega
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · have hid : s + 0 = s := by omega
    rw [hid]
    exact cell_left_edge s
  · exact cell_first_left_subdiag s
  · exact cell_second_left_subdiag_all s
  · change cell (s + 3) (-(s : Int)) = decide ((s % 4) % 2 = 0)
    rw [hmod2]
    exact cell_third_left_subdiag_closed_form s
  · exact cell_fourth_left_subdiag_true s
  · change cell (s + 5) (-(s : Int)) = decide ((s % 4) % 2 = 0)
    rw [hmod2]
    exact cell_fifth_left_subdiag_closed_form s
  · change cell (s + 6) (-(s : Int)) = decide ((s % 4) % 2 = 1)
    rw [hmod2]
    exact cell_sixth_left_subdiag_closed_form s
  · exact cell_seventh_left_subdiag_false s
  · exact cell_eighth_left_subdiag_closed_form s
  · exact cell_ninth_left_subdiag_true s
  · exact cell_tenth_left_subdiag_closed_form s
  · exact cell_eleventh_left_subdiag_closed_form s
  · exact cell_twelfth_left_subdiag_closed_form_of_ge_three s (by omega)
  · exact cell_thirteenth_left_subdiag_closed_form_of_ge_three s (by omega)
  · exact cell_fourteenth_left_subdiag_closed_form_of_ge_six s (by omega)
  · exact cell_fifteenth_left_subdiag_closed_form_of_ge_six s (by omega)
  · exact cell_sixteenth_left_subdiag_closed_form_of_ge_eight s (by omega)
  · exact cell_seventeenth_left_subdiag_closed_form_of_ge_eight s (by omega)
  · exact cell_eighteenth_left_subdiag_closed_form_of_ge_ten s (by omega)
  · exact cell_nineteenth_left_subdiag_closed_form_of_ge_eleven s (by omega)
  · exact cell_twentieth_left_subdiag_closed_form_of_ge_eleven s (by omega)
  · exact cell_twenty_first_left_subdiag_closed_form_of_ge_twelve s (by omega)
  · exact cell_twenty_second_left_subdiag_closed_form_of_ge_twelve s (by omega)
  · exact cell_twenty_third_left_subdiag_closed_form_of_ge_thirteen s (by omega)
  · exact cell_twenty_fourth_left_subdiag_closed_form_of_ge_fourteen s (by omega)
  · exact cell_twenty_fifth_left_subdiag_closed_form_of_ge_fifteen s (by omega)
  · exact cell_twenty_sixth_left_subdiag_closed_form_of_ge_fifteen s (by omega)
  · exact cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen s (by omega)
  · exact cell_twenty_eighth_left_subdiag_false_of_ge_fifteen s (by omega)
  · exact absurd rfl hk29
  · exact cell_thirtieth_left_subdiag_true_of_ge_twenty s hs
  · omega

/-- **Section 3 Proof-Mined Lemma 35r (`0 sorry`, Constructive, `0 Classical.choice`) — Direct Single-Point Sub-Diagonal Pair Extraction from `BandAgree`**:
    If `BandAgree W t u` holds and `b < u` with `u - W ≤ b` and `t + b = u + a`, then sub-diagonal `a`
    and sub-diagonal `b` agree at step `s = u - b`. -/
theorem bandAgree_eval_subdiag_eq {W t u a b : Nat}
    (hband : BandAgree W t u)
    (hb_lt : b < u) (hbW : u - W ≤ b) (hab : t + b = u + a) :
    cell ((u - b) + a) (-((u - b : Nat) : Int)) =
      cell ((u - b) + b) (-((u - b : Nat) : Int)) := by
  have heq := hband (u - b - 1) (by omega)
  have hidx : -((u - b - 1 + 1 : Nat) : Int) = -((u - b : Nat) : Int) := by omega
  have ht_eq : t = (u - b) + a := by omega
  have hu_eq : u = (u - b) + b := by omega
  rw [hidx] at heq
  rw [← ht_eq, ← hu_eq]
  exact heq

/-- **Section 3 Proof-Mined Theorem 35s (`0 sorry`, Constructive, `0 Classical.choice`) — Symbolic Modulo-4 Sub-Diagonal Agreement Equation**:
    Under `BandAgree W t u` with `t ≤ u`, `u - t = d`, and `u % 4 = r`, for any `b ≤ 30` with `d ≤ b`,
    `b ≠ 29`, `b - d ≠ 29`, `20 ≤ u - b`, and `u - W ≤ b`, the period-4 table values
    `subdiagMod4Spec (b - d) ((r + 32 - b) % 4)` and `subdiagMod4Spec b ((r + 32 - b) % 4)` must agree! -/
theorem bandAgree_forces_subdiagMod4Spec_mod_eq {W t u d r b : Nat}
    (hband : BandAgree W t u)
    (htu : t ≤ u) (hd : u - t = d) (hr : u % 4 = r)
    (hdb : d ≤ b) (hb30 : b ≤ 30) (hb29 : b ≠ 29) (ha29 : b - d ≠ 29)
    (hs20 : 20 ≤ u - b) (hbW : u - W ≤ b) :
    subdiagMod4Spec (b - d) ((r + 32 - b) % 4) = subdiagMod4Spec b ((r + 32 - b) % 4) := by
  have heq := bandAgree_eval_subdiag_eq hband (a := b - d) (b := b) (by omega) hbW (by omega)
  rw [cell_subdiag_eq_subdiagMod4Spec_of_ge_twenty (by omega) ha29 hs20,
      cell_subdiag_eq_subdiagMod4Spec_of_ge_twenty hb30 hb29 hs20] at heq
  have hmod : (u - b) % 4 = (r + 32 - b) % 4 := by omega
  rw [hmod] at heq
  exact heq

/-- Explicit sub-diagonal witness lookup table `witnessSubdiag25 d r ∈ {25, 26, 27, 28, 30}`
    for every period gap `1 ≤ d ≤ 25` and residue `r = u % 4 < 4`. -/
def witnessSubdiag25 (d r : Nat) : Nat :=
  match d, r with
  | 1, 0 => 28
  | 1, 1 => 27
  | 1, 2 => 28
  | 1, 3 => 28
  | 2, _ => 30
  | 3, 0 => 25
  | 3, 1 => 27
  | 3, 2 => 28
  | 3, 3 => 28
  | 4, 0 => 30
  | 4, 1 => 25
  | 4, 2 => 25
  | 4, 3 => 28
  | 5, _ => 25
  | 6, 0 => 30
  | 6, 1 => 28
  | 6, 2 => 28
  | 6, 3 => 30
  | 7, 0 => 28
  | 7, 1 => 28
  | 7, 2 => 30
  | 7, 3 => 28
  | 8, 0 => 28
  | 8, 1 => 28
  | 8, 2 => 30
  | 8, 3 => 26
  | 9, _ => 26
  | 10, _ => 25
  | 11, 0 => 30
  | 11, 1 => 26
  | 11, 2 => 28
  | 11, 3 => 30
  | 12, 0 => 28
  | 12, 1 => 25
  | 12, 2 => 28
  | 12, 3 => 28
  | 13, 0 => 28
  | 13, 1 => 28
  | 13, 2 => 30
  | 13, 3 => 30
  | 14, 0 => 26
  | 14, 1 => 27
  | 14, 2 => 28
  | 14, 3 => 28
  | 15, 0 => 28
  | 15, 1 => 28
  | 15, 2 => 25
  | 15, 3 => 28
  | 16, 0 => 26
  | 16, 1 => 28
  | 16, 2 => 28
  | 16, 3 => 28
  | 17, _ => 25
  | 18, 0 => 25
  | 18, 1 => 28
  | 18, 2 => 28
  | 18, 3 => 25
  | 19, _ => 28
  | 20, 0 => 28
  | 20, 1 => 28
  | 20, 2 => 30
  | 20, 3 => 27
  | 21, 0 => 26
  | 21, 1 => 25
  | 21, 2 => 25
  | 21, 3 => 26
  | 22, 0 => 30
  | 22, 1 => 28
  | 22, 2 => 27
  | 22, 3 => 28
  | 23, _ => 30
  | 24, _ => 28
  | 25, 0 => 28
  | 25, 1 => 30
  | 25, 2 => 28
  | 25, 3 => 30
  | _, _ => 25

/-- **Section 3 Proof-Mined Lemma 35t (`0 sorry`, Constructive, `0 Classical.choice`) — Exhaustive Finite Verification of `witnessSubdiag25` for `1 ≤ d ≤ 25`, `r < 4`**:
    For every gap `1 ≤ d ≤ 25` and every residue `r < 4`, `b = witnessSubdiag25 d r` lies in
    `{25, 26, 27, 28, 30}`, avoids `29` in both `b` and `b - d`, and produces a strict boolean
    discrepancy between sub-diagonal `b - d` and sub-diagonal `b` at residue `(r + 32 - b) % 4`. -/
theorem witnessSubdiag25_spec {d r : Nat}
    (hd1 : 1 ≤ d) (hd25 : d ≤ 25) (hr : r < 4) :
    25 ≤ witnessSubdiag25 d r ∧
    witnessSubdiag25 d r ≤ 30 ∧
    witnessSubdiag25 d r ≠ 29 ∧
    witnessSubdiag25 d r - d ≠ 29 ∧
    subdiagMod4Spec (witnessSubdiag25 d r - d) ((r + 32 - witnessSubdiag25 d r) % 4) ≠
      subdiagMod4Spec (witnessSubdiag25 d r) ((r + 32 - witnessSubdiag25 d r) % 4) := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;>
    rcases r with _ | _ | _ | _ | r <;>
    first | decide | omega

/-- **Section 3 Proof-Mined Theorem 35u (`0 sorry`, Constructive, `0 Classical.choice`) — `(u - 25)` Subcone Non-Agreement for All Gaps `1 ≤ u - t ≤ 25` (`50 ≤ u`)**:
    For ANY `t < u` with `u - t ≤ 25` and `50 ≤ u`, `BandAgree (u - 25) t u` is impossible! -/
theorem not_bandAgree_sub_twenty_five_of_le_twenty_five {t u : Nat}
    (htu : t < u) (hd25 : u - t ≤ 25) (hu50 : 50 ≤ u) :
    ¬ BandAgree (u - 25) t u := by
  intro hband
  obtain ⟨hb25, hb30, hb29, ha29, hne⟩ :=
    witnessSubdiag25_spec (d := u - t) (r := u % 4) (by omega) hd25 (by omega)
  exact hne (bandAgree_forces_subdiagMod4Spec_mod_eq hband (by omega) rfl rfl
    (by omega) hb30 hb29 ha29 (by omega) (by omega))

/-- **Section 3 Proof-Mined Theorem 35v (`0 sorry`, Constructive, `0 Classical.choice`) — `(u - 25)` Subcone Non-Agreement for All `t < u` with `u - t ≠ 26` (`50 ≤ u`)**:
    Combining `not_bandAgree_sub_twenty_five_of_le_twenty_five` (`1 ≤ u - t ≤ 25`) with
    `not_bandAgree_sub_twenty_five_of_lt_sub_twenty_six` (`u - t ≥ 27`) proves `¬ BandAgree (u - 25) t u`
    for ALL `t < u` with `u - t ≠ 26` and `50 ≤ u`! -/
theorem not_bandAgree_sub_twenty_five_of_ne_twenty_six {t u : Nat}
    (htu : t < u) (hne26 : u - t ≠ 26) (hu50 : 50 ≤ u) :
    ¬ BandAgree (u - 25) t u := by
  by_cases hd25 : u - t ≤ 25
  · exact not_bandAgree_sub_twenty_five_of_le_twenty_five htu hd25 hu50
  · exact not_bandAgree_sub_twenty_five_of_lt_sub_twenty_six (by omega) (by omega)

/-- **Section 3 Proof-Mined Theorem 35w (`0 sorry`, Constructive, `0 Classical.choice`) — Universal `(u - 21)` Subcone Non-Agreement for ALL `t < u` (`50 ≤ u`)**:
    Combining `not_bandAgree_sub_twenty_five_of_le_twenty_five` (`1 ≤ u - t ≤ 25`) with
    `not_bandAgree_sub_twenty_one_of_lt_sub_twenty_two` (`u - t ≥ 23`) proves `¬ BandAgree (u - 21) t u`
    for **EVERY** `t < u` with `50 ≤ u` (with zero restriction on the period gap `u - t` and zero
    center-periodicity or phase-alignment hypotheses)! -/
theorem universal_not_bandAgree_sub_twenty_one_of_lt_of_ge_fifty {t u : Nat}
    (htu : t < u) (hu50 : 50 ≤ u) :
    ¬ BandAgree (u - 21) t u := by
  by_cases hd25 : u - t ≤ 25
  · intro hband21
    apply not_bandAgree_sub_twenty_five_of_le_twenty_five htu hd25 hu50
    intro d hd
    exact hband21 d (by omega)
  · exact not_bandAgree_sub_twenty_one_of_lt_sub_twenty_two (by omega) (by omega)

/-- **Section 3 Proof-Mined Corollary 35x (`0 sorry`, Constructive, `0 Classical.choice`) — Universal `(u - 21)` Subcone `BandCollision` Extraction for ALL `t < u` (`50 ≤ u`)**:
    For ANY phase-aligned pair `T ≤ t < u` with `50 ≤ u` and `t % P = u % P` (with zero restriction
    on the period gap `u - t`), any `BandAgree W t u` produces an exact `BandCollision T P d t u`
    at depth `W ≤ d < u - 21` (`d + 21 < u`), sharpening `universal_sharpened_subcone_bandCollision_of_ge_fifteen`
    from `u - 9` by 12 full spatial steps to `u - 21`! -/
theorem universal_sharpened_subcone_bandCollision_sub_twenty_one_of_ge_fifty {T P W t u : Nat}
    (ht : T ≤ t) (htu : t < u) (hu50 : 50 ≤ u) (hphase : t % P = u % P)
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d + 21 < u ∧ BandCollision T P d t u := by
  have hu : T ≤ u := by omega
  have hnot21 : ¬ BandAgree (u - 21) t u :=
    universal_not_bandAgree_sub_twenty_one_of_lt_of_ge_fifty htu hu50
  obtain ⟨d, hd_lt, hband_d, hne_d⟩ :=
    exists_minimal_discrepancy_of_not_bandAgree (u - 21) hnot21
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  exact ⟨d, hWd, by omega, ⟨ht, hu, hphase, hband_d, hne_d⟩⟩

/-- **Section 3 Proof-Mined Lemma 35y (`0 sorry`, Constructive, `0 Classical.choice`) — Symbolic 1-Step Recurrence for the 29th Left Sub-Diagonal (`15 ≤ s`)**:
    For all `s ≥ 15`, `cell ((s + 1) + 29) (-(s + 1)) = xor (decide ((s + 2) % 4 ≠ 1)) (cell (s + 29) (-s))`. -/
theorem cell_twenty_ninth_left_subdiag_step_one_of_ge_fifteen (s : Nat) (hs : 15 ≤ s) :
    cell ((s + 1) + 29) (-((s + 1 : Nat) : Int)) =
      xor (decide ((s + 2) % 4 ≠ 1)) (cell (s + 29) (-(s : Int))) := by
  have hrule := subdiag_step_eq_rule 27 s
  have hL := cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen (s + 2) (by omega)
  have hM := cell_twenty_eighth_left_subdiag_false_of_ge_fifteen (s + 1) (by omega)
  change cell ((s + 1) + (27 + 2)) (-((s + 1 : Nat) : Int)) = _
  rw [hrule]
  change rule (cell ((s + 2) + 27) (-((s + 2 : Nat) : Int)))
              (cell ((s + 1) + 28) (-((s + 1 : Nat) : Int)))
              (cell (s + 29) (-(s : Int))) = _
  rw [hL, hM]
  cases decide ((s + 2) % 4 ≠ 1) <;> cases cell (s + 29) (-(s : Int)) <;> rfl

/-- **Section 3 Proof-Mined Theorem 35z (`0 sorry`, Constructive, `0 Classical.choice`) — 31st Left Sub-Diagonal Negated Shift Law and Period-8 Anti-Periodicity (`20 ≤ t`)**:
    For all `t ≥ 20`:
    1. `cell (t + 31) (-t) = !(cell ((t + 1) + 29) (-(t + 1)))` (exact negated `+1`-shift of the 29th sub-diagonal), and
    2. `cell ((t + 4) + 31) (-(t + 4)) = !(cell (t + 31) (-t))` (half-period-4 anti-periodicity, period 8). -/
theorem cell_thirty_first_left_subdiag_eq_neg_shift_twenty_ninth_of_ge_twenty (t : Nat) (ht : 20 ≤ t) :
    cell (t + 31) (-(t : Int)) = !(cell ((t + 1) + 29) (-((t + 1 : Nat) : Int))) ∧
    cell ((t + 4) + 31) (-((t + 4 : Nat) : Int)) = !(cell (t + 31) (-(t : Int))) := by
  have hk27 : SubdiagPeriodic 27 4 15 := by
    intro s hs
    rw [cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen (s + 4) (by omega),
        cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen s hs]
    have hmod : (s + 4) % 4 = s % 4 := by omega
    rw [hmod]
  have hzero28 : ∀ s : Nat, 15 ≤ s →
      cell ((s + 1) + 28) (-((s + 1 : Nat) : Int)) = false := by
    intro s hs
    exact cell_twenty_eighth_left_subdiag_false_of_ge_fifteen (s + 1) (by omega)
  have hstrict29 : xor (cell ((15 + 4) + 29) (-((15 + 4 : Nat) : Int)))
                       (cell (15 + 29) (-(15 : Int))) = true := by
    rw [cell_twenty_ninth_left_subdiag_step_four_neg_of_ge_fifteen 15 (Nat.le_refl 15)]
    cases cell (15 + 29) (-(15 : Int)) <;> rfl
  have hneg := (strict_period_doubling_forces_all_true_and_neg_shift hk27 hzero28 hstrict29).2
  have h1 : cell (t + 31) (-(t : Int)) = !(cell ((t + 1) + 29) (-((t + 1 : Nat) : Int))) := by
    have hu := hneg (t - 1) (by omega)
    have hid1 : (t - 1) + 1 = t := by omega
    have hid2 : (t - 1) + 2 = t + 1 := by omega
    rw [hid1, hid2] at hu
    exact hu
  have h2 : cell ((t + 4) + 31) (-((t + 4 : Nat) : Int)) =
      !(cell (((t + 4) + 1) + 29) (-(((t + 4) + 1 : Nat) : Int))) := by
    have hu := hneg (t + 3) (by omega)
    have hid1 : (t + 3) + 1 = t + 4 := by omega
    have hid2 : (t + 3) + 2 = (t + 4) + 1 := by omega
    rw [hid1, hid2] at hu
    exact hu
  refine ⟨h1, ?_⟩
  have hid4 : (t + 4) + 1 = (t + 1) + 4 := by omega
  rw [h2, hid4, cell_twenty_ninth_left_subdiag_step_four_neg_of_ge_fifteen (t + 1) (by omega), h1]

/-- **Section 3 Proof-Mined Theorem 35aa (`0 sorry`, Constructive, `0 Classical.choice`) — Five-Sub-Diagonal Period-8 Lock for Sub-Diagonals 29..33**:
    Applying `strict_period_doubling_plus_five_and_six_periodic` to `k = 27, M = 4, t0 = 15` proves
    that all five sub-diagonals `k = 29, 30, 31, 32, 33` lock to period `8` (`SubdiagPeriodic 29 8 15`,
    `SubdiagPeriodic 30 8 20`, `SubdiagPeriodic 31 8 20`, `SubdiagPeriodic 32 8 24`, `SubdiagPeriodic 33 8 30`)! -/
theorem subdiagPeriodic_twenty_nine_to_thirty_three_period_eight :
    SubdiagPeriodic 29 8 15 ∧
    SubdiagPeriodic 30 8 20 ∧
    SubdiagPeriodic 31 8 20 ∧
    SubdiagPeriodic 32 8 24 ∧
    SubdiagPeriodic 33 8 30 := by
  have hk27 : SubdiagPeriodic 27 4 15 := by
    intro s hs
    rw [cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen (s + 4) (by omega),
        cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen s hs]
    have hmod : (s + 4) % 4 = s % 4 := by omega
    rw [hmod]
  have hzero28 : ∀ s : Nat, 15 ≤ s →
      cell ((s + 1) + 28) (-((s + 1 : Nat) : Int)) = false := by
    intro s hs
    exact cell_twenty_eighth_left_subdiag_false_of_ge_fifteen (s + 1) (by omega)
  have hstrict29 : xor (cell ((15 + 4) + 29) (-((15 + 4 : Nat) : Int)))
                       (cell (15 + 29) (-(15 : Int))) = true := by
    rw [cell_twenty_ninth_left_subdiag_step_four_neg_of_ge_fifteen 15 (Nat.le_refl 15)]
    cases cell (15 + 29) (-(15 : Int)) <;> rfl
  have h29 : SubdiagPeriodic 29 8 15 := all_zero_subdiag_period_doubling hk27 hzero28
  have h30 : SubdiagPeriodic 30 8 20 := by
    intro t ht
    rw [cell_thirtieth_left_subdiag_true_of_ge_twenty (t + 8) (by omega),
        cell_thirtieth_left_subdiag_true_of_ge_twenty t ht]
  have h31 : SubdiagPeriodic 31 8 20 := by
    intro t ht
    have hid8 : t + 8 = (t + 4) + 4 := by omega
    rw [hid8,
        (cell_thirty_first_left_subdiag_eq_neg_shift_twenty_ninth_of_ge_twenty (t + 4) (by omega)).2,
        (cell_thirty_first_left_subdiag_eq_neg_shift_twenty_ninth_of_ge_twenty t ht).2]
    cases cell (t + 31) (-(t : Int)) <;> rfl
  have h56 := strict_period_doubling_plus_five_and_six_periodic (by omega) hk27 hzero28 hstrict29
  exact ⟨h29, h30, h31, h56.2.1, h56.2.2⟩

/-- **Section 3 Proof-Mined Theorem 35ab (`0 sorry`, Constructive, `0 Classical.choice`) — Closing the `u - t = 26` Gap via Symbolic 29th/31st/32nd Sub-Diagonal Cascade (`54 ≤ u`)**:
    When `u - t = 26` and `54 ≤ u`, `BandAgree (u - 25) t u` is refuted across all four residue
    classes `u % 4 ∈ {0, 1, 2, 3}` without evaluating any base cell of sub-diagonal 29:
    - `u % 4 = 0`: refuted at `b = 26` (`a = 0` is `true` while sub-diagonal 26 is `false`);
    - `u % 4 = 3`: refuted at `b = 25` (`t < u - 25` is outside the light cone while sub-diagonal 25 is `true`);
    - `u % 4 = 1`: refuted by `b = 29` (`a = 3`) and `b = 31` (`a = 5`), where `cell u (-(u - 29)) = !(cell u (-(u - 31)))`
      while `cell t (-(u - 29)) = true = cell t (-(u - 31))`;
    - `u % 4 = 2`: refuted by `b = 29` (`a = 3`) and `b = 32` (`a = 6`), where `cell ((u - 29) + 29) = false`
      forces `cell ((u - 32) + 31) = false` and `cell ((u - 33) + 31) = true`, which via `rule true true _ = false`
      and `rule true false false = true` forces `cell ((u - 32) + 32) = true ≠ false = cell ((u - 32) + 6)`. -/
theorem not_bandAgree_sub_twenty_five_of_eq_twenty_six {t u : Nat}
    (hd26 : u - t = 26) (hu54 : 54 ≤ u) :
    ¬ BandAgree (u - 25) t u := by
  intro hband
  by_cases hm0 : u % 4 = 0
  · have heq := bandAgree_eval_subdiag_eq hband (a := 0) (b := 26) (by omega) (by omega) (by omega)
    have hid0 : (u - 26) + 0 = u - 26 := by omega
    rw [hid0, cell_left_edge (u - 26),
        cell_twenty_sixth_left_subdiag_closed_form_of_ge_fifteen (u - 26) (by omega)] at heq
    have hf : decide ((u - 26) % 4 ≠ 2) = false := decide_eq_false (by omega)
    rw [hf] at heq
    exact Bool.noConfusion heq
  · by_cases hm3 : u % 4 = 3
    · have heq := hband (u - 26) (by omega)
      have hidx : -((u - 26 + 1 : Nat) : Int) = -((u - 25 : Nat) : Int) := by omega
      rw [hidx] at heq
      have hfalse : cell t (-((u - 25 : Nat) : Int)) = false :=
        cell_eq_false_of_lt t (-((u - 25 : Nat) : Int)) (by omega)
      have hu_eq : u = (u - 25) + 25 := by omega
      have hsub := cell_twenty_fifth_left_subdiag_closed_form_of_ge_fifteen (u - 25) (by omega)
      rw [← hu_eq] at hsub
      have ht25 : decide ((u - 25) % 4 = 2 ∨ (u - 25) % 4 = 3) = true := decide_eq_true (by omega)
      rw [hfalse, hsub, ht25] at heq
      exact Bool.noConfusion heq
    · by_cases hm1 : u % 4 = 1
      · have heq29 := bandAgree_eval_subdiag_eq hband (a := 3) (b := 29) (by omega) (by omega) (by omega)
        have heq31 := bandAgree_eval_subdiag_eq hband (a := 5) (b := 31) (by omega) (by omega) (by omega)
        rw [cell_third_left_subdiag_closed_form (u - 29)] at heq29
        rw [cell_fifth_left_subdiag_closed_form (u - 31)] at heq31
        have ht29 : decide ((u - 29) % 2 = 0) = true := decide_eq_true (by omega)
        have ht31 : decide ((u - 31) % 2 = 0) = true := decide_eq_true (by omega)
        rw [ht29] at heq29
        rw [ht31] at heq31
        have h31 := (cell_thirty_first_left_subdiag_eq_neg_shift_twenty_ninth_of_ge_twenty (u - 31) (by omega)).1
        have hid30 : (u - 31) + 1 = u - 30 := by omega
        rw [hid30, ← heq31] at h31
        have hstep29 := cell_twenty_ninth_left_subdiag_step_one_of_ge_fifteen (u - 30) (by omega)
        have hid29 : (u - 30) + 1 = u - 29 := by omega
        have hf28 : decide (((u - 30) + 2) % 4 ≠ 1) = false := decide_eq_false (by omega)
        rw [hid29, hf28, ← heq29] at hstep29
        revert h31 hstep29
        cases cell ((u - 30) + 29) (-((u - 30 : Nat) : Int)) <;> decide
      · have hm2 : u % 4 = 2 := by omega
        have heq29 := bandAgree_eval_subdiag_eq hband (a := 3) (b := 29) (by omega) (by omega) (by omega)
        have heq32 := bandAgree_eval_subdiag_eq hband (a := 6) (b := 32) (by omega) (by omega) (by omega)
        rw [cell_third_left_subdiag_closed_form (u - 29)] at heq29
        rw [cell_sixth_left_subdiag_closed_form (u - 32)] at heq32
        have hf29 : decide ((u - 29) % 2 = 0) = false := decide_eq_false (by omega)
        have hf32 : decide ((u - 32) % 2 = 1) = false := decide_eq_false (by omega)
        rw [hf29] at heq29
        rw [hf32] at heq32
        have hstep30 := cell_twenty_ninth_left_subdiag_step_one_of_ge_fifteen (u - 30) (by omega)
        have hid29 : (u - 30) + 1 = u - 29 := by omega
        have ht28 : decide (((u - 30) + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
        rw [hid29, ht28, ← heq29] at hstep30
        have hc30 : cell ((u - 30) + 29) (-((u - 30 : Nat) : Int)) = true := by
          revert hstep30
          cases cell ((u - 30) + 29) (-((u - 30 : Nat) : Int)) <;> decide
        have hstep31 := cell_twenty_ninth_left_subdiag_step_one_of_ge_fifteen (u - 31) (by omega)
        have hid30 : (u - 31) + 1 = u - 30 := by omega
        have hf29_mod : decide (((u - 31) + 2) % 4 ≠ 1) = false := decide_eq_false (by omega)
        rw [hid30, hf29_mod, hc30] at hstep31
        have hc31 : cell ((u - 31) + 29) (-((u - 31 : Nat) : Int)) = true := by
          revert hstep31
          cases cell ((u - 31) + 29) (-((u - 31 : Nat) : Int)) <;> decide
        have hstep32 := cell_twenty_ninth_left_subdiag_step_one_of_ge_fifteen (u - 32) (by omega)
        have hid31 : (u - 32) + 1 = u - 31 := by omega
        have ht30_mod : decide (((u - 32) + 2) % 4 ≠ 1) = true := decide_eq_true (by omega)
        rw [hid31, ht30_mod, hc31] at hstep32
        have hc32 : cell ((u - 32) + 29) (-((u - 32 : Nat) : Int)) = false := by
          revert hstep32
          cases cell ((u - 32) + 29) (-((u - 32 : Nat) : Int)) <;> decide
        have h31_at_32 := (cell_thirty_first_left_subdiag_eq_neg_shift_twenty_ninth_of_ge_twenty (u - 32) (by omega)).1
        rw [hid31, hc31] at h31_at_32
        have h31_at_33 := (cell_thirty_first_left_subdiag_eq_neg_shift_twenty_ninth_of_ge_twenty (u - 33) (by omega)).1
        have hid32 : (u - 33) + 1 = u - 32 := by omega
        rw [hid32, hc32] at h31_at_33
        have hrule33 := subdiag_step_eq_rule 30 (u - 34)
        have hid33 : (u - 34) + 1 = u - 33 := by omega
        have hid32_2 : (u - 34) + 2 = u - 32 := by omega
        change cell (((u - 34) + 1) + 32) (-(((u - 34) + 1 : Nat) : Int)) =
          rule (cell (((u - 34) + 2) + 30) (-(((u - 34) + 2 : Nat) : Int)))
               (cell (((u - 34) + 1) + 31) (-(((u - 34) + 1 : Nat) : Int)))
               (cell ((u - 34) + 32) (-((u - 34 : Nat) : Int))) at hrule33
        rw [hid33, hid32_2,
            cell_thirtieth_left_subdiag_true_of_ge_twenty (u - 32) (by omega),
            h31_at_33] at hrule33
        have hc33_32 : cell ((u - 33) + 32) (-((u - 33 : Nat) : Int)) = false := by
          rw [hrule33]
          cases cell ((u - 34) + 32) (-((u - 34 : Nat) : Int)) <;> rfl
        have hrule32 := subdiag_step_eq_rule 30 (u - 33)
        have hid31_2 : (u - 33) + 2 = u - 31 := by omega
        change cell (((u - 33) + 1) + 32) (-(((u - 33) + 1 : Nat) : Int)) =
          rule (cell (((u - 33) + 2) + 30) (-(((u - 33) + 2 : Nat) : Int)))
               (cell (((u - 33) + 1) + 31) (-(((u - 33) + 1 : Nat) : Int)))
               (cell ((u - 33) + 32) (-((u - 33 : Nat) : Int))) at hrule32
        rw [hid32, hid31_2,
            cell_thirtieth_left_subdiag_true_of_ge_twenty (u - 31) (by omega),
            h31_at_32, hc33_32] at hrule32
        have htrue32 : cell ((u - 32) + 32) (-((u - 32 : Nat) : Int)) = true := hrule32
        rw [← heq32] at htrue32
        exact Bool.noConfusion htrue32

/-- **Section 3 Proof-Mined Theorem 35ac (`0 sorry`, Constructive, `0 Classical.choice`) — Unconditional Universal `(u - 25)` Subcone Non-Agreement for ALL `t < u` (`54 ≤ u`)**:
    Combining `not_bandAgree_sub_twenty_five_of_ne_twenty_six` (`u - t ≠ 26`) with
    `not_bandAgree_sub_twenty_five_of_eq_twenty_six` (`u - t = 26`) proves `¬ BandAgree (u - 25) t u`
    for **EVERY** `t < u` with `54 ≤ u` (with zero restriction on the period gap `u - t` and zero
    center-periodicity or phase-alignment hypotheses)! -/
theorem universal_not_bandAgree_sub_twenty_five_of_lt_of_ge_fifty_four {t u : Nat}
    (htu : t < u) (hu54 : 54 ≤ u) :
    ¬ BandAgree (u - 25) t u := by
  by_cases hd26 : u - t = 26
  · exact not_bandAgree_sub_twenty_five_of_eq_twenty_six hd26 hu54
  · exact not_bandAgree_sub_twenty_five_of_ne_twenty_six htu hd26 (by omega)

/-- **Section 3 Proof-Mined Corollary 35ad (`0 sorry`, Constructive, `0 Classical.choice`) — Unconditional Universal `(u - 25)` Subcone `BandCollision` Extraction for ALL `t < u` (`54 ≤ u`)**:
    For ANY phase-aligned pair `T ≤ t < u` with `54 ≤ u` and `t % P = u % P` (with zero restriction
    on the period gap `u - t`), any `BandAgree W t u` produces an exact `BandCollision T P d t u`
    at depth `W ≤ d < u - 25` (`d + 25 < u`), sharpening the universal subcone collision bound by
    16 full spatial steps from `u - 9` to `u - 25`! -/
theorem universal_sharpened_subcone_bandCollision_sub_twenty_five_of_ge_fifty_four {T P W t u : Nat}
    (ht : T ≤ t) (htu : t < u) (hu54 : 54 ≤ u) (hphase : t % P = u % P)
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d + 25 < u ∧ BandCollision T P d t u := by
  have hu : T ≤ u := by omega
  have hnot25 : ¬ BandAgree (u - 25) t u :=
    universal_not_bandAgree_sub_twenty_five_of_lt_of_ge_fifty_four htu hu54
  obtain ⟨d, hd_lt, hband_d, hne_d⟩ :=
    exists_minimal_discrepancy_of_not_bandAgree (u - 25) hnot25
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  exact ⟨d, hWd, by omega, ⟨ht, hu, hphase, hband_d, hne_d⟩⟩

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1g. Explicit `u ≤ W + 25` Contradiction Endpoint, Exponential Pigeonhole Obstruction,
--      & Parameterized Wall-Production Geometry (`0 sorryAx`, `0 Classical.choice`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Section 3 Proof-Mined Theorem 35ae (`0 sorry`, Constructive, `0 Classical.choice`) — Quantitative Width-to-Horizon Bound from Universal `(u - 25)` Non-Agreement (`54 ≤ u`)**:
    Directly from `universal_not_bandAgree_sub_twenty_five_of_lt_of_ge_fifty_four` and `bandAgree_mono`:
    for any `t < u` with `54 ≤ u`, any spatial band agreement `BandAgree W t u` forces `W + 25 < u`
    (equivalently `W < u - 25`). -/
theorem bandAgree_imp_add_twenty_five_lt {W t u : Nat}
    (htu : t < u) (hu54 : 54 ≤ u) (hband : BandAgree W t u) :
    W + 25 < u := by
  apply Nat.lt_of_not_ge
  intro hle
  have hnot25 : ¬ BandAgree (u - 25) t u :=
    universal_not_bandAgree_sub_twenty_five_of_lt_of_ge_fifty_four htu hu54
  exact hnot25 (fun d hd => hband d (by omega))

/-- **Section 3 Proof-Mined Theorem 35af (`0 sorry`, Constructive, `0 Classical.choice`) — Explicit `u ≤ W + 25` Subcone Non-Agreement Contradiction Endpoint (`54 ≤ u`)**:
    For any `t < u` with `54 ≤ u` and `u ≤ W + 25`, `¬ BandAgree W t u` holds unconditionally. -/
theorem not_bandAgree_of_le_add_twenty_five {W t u : Nat}
    (htu : t < u) (hu54 : 54 ≤ u) (hle : u ≤ W + 25) :
    ¬ BandAgree W t u := by
  intro hband
  have hlt : W + 25 < u := bandAgree_imp_add_twenty_five_lt htu hu54 hband
  omega

/-- Explicit linear-horizon `(u ≤ W + 25)` band-agreement witness predicate for a hypothetical
    `P`-periodic center starting at onset `T`:
    - **Proved by existing lemmas**: `universal_not_bandAgree_sub_twenty_five_of_lt_of_ge_fifty_four`
      and `not_bandAgree_of_le_add_twenty_five` refute any such tuple `(W, t, u)` unconditionally.
    - **Open mathematical step**: producing a tuple `(W, t, u)` satisfying `u ≤ W + 25` from
      `CenterPeriodicFrom T P` (cannot be obtained from naive exponential pigeonhole alone; see
      `pigeonhole_upper_bound_insufficient_for_le_add_twenty_five`). -/
def PeriodicCenterSub25Witness (T P : Nat) : Prop :=
  ∃ W t u : Nat,
    T ≤ t ∧ t < u ∧ 54 ≤ u ∧ t % P = u % P ∧ BandAgree W t u ∧ u ≤ W + 25

/-- Equivalent column-`-1` temporal window formulation of `PeriodicCenterSub25Witness T P`:
    asserts the existence of phase-aligned times `T ≤ t < u` (`54 ≤ u`, `t % P = u % P`) and window
    length `W` with `SameWindow (fun s => cell s (-1)) W t u` and `u ≤ W + 25`. -/
def PeriodicCenterSub25WindowWitness (T P : Nat) : Prop :=
  ∃ W t u : Nat,
    T ≤ t ∧ t < u ∧ 54 ≤ u ∧ t % P = u % P ∧
      SameWindow (fun s => cell s (-1)) W t u ∧ u ≤ W + 25

/-- **Section 3 Proof-Mined Theorem 35ag (`0 sorry`, Constructive, `0 Classical.choice`) — Direct Periodic-Center Contradiction from `BandAgree W t u` and `u ≤ W + 25`**:
    If a hypothetical `P`-periodic center produces a phase-aligned agreeing pair `(t, u)` and width `W`
    satisfying `T ≤ t ∧ t < u ∧ 54 ≤ u ∧ t % P = u % P ∧ BandAgree W t u ∧ u ≤ W + 25`, then `False`
    follows immediately from `not_bandAgree_of_le_add_twenty_five` without needing to pass through
    `u ≤ W` (`SubconeContinuationOrDiscrepancyWitness T P`). -/
theorem false_of_periodic_center_bandAgree_le_add_twenty_five {T P W t u : Nat}
    (_ht : T ≤ t) (htu : t < u) (hu54 : 54 ≤ u) (_hphase : t % P = u % P)
    (hband : BandAgree W t u) (hle : u ≤ W + 25) :
    False :=
  not_bandAgree_of_le_add_twenty_five htu hu54 hle hband

/-- **Section 3 Proof-Mined Corollary 35ah (`0 sorry`, Constructive, `0 Classical.choice`) — Unconditional Refutation of `PeriodicCenterSub25Witness` and Conditional Center-Period Exclusion**:
    1. `¬ PeriodicCenterSub25Witness T P` holds unconditionally for all `T, P : Nat`.
    2. Consequently, if any hypothetical `P`-periodic center (`P ≥ 3`, onset `T`) implies
       `PeriodicCenterSub25Witness T P`, then no `P`-periodic center (`P ≥ 3`) can exist. -/
theorem not_periodicCenterSub25Witness (T P : Nat) :
    ¬ PeriodicCenterSub25Witness T P := by
  rintro ⟨W, t, u, ht, htu, hu54, hphase, hband, hle⟩
  exact false_of_periodic_center_bandAgree_le_add_twenty_five ht htu hu54 hphase hband hle

theorem center_not_eventually_period_ge_three_of_sub25_witness
    (hWitness : ∀ (T P : Nat), 3 ≤ P →
      (∀ step, T ≤ step → center (step + P) = center step) →
      PeriodicCenterSub25Witness T P) :
    ∀ T P : Nat, 3 ≤ P → ¬ (∀ step : Nat, T ≤ step → center (step + P) = center step) := by
  intro T P hP hcenter
  exact not_periodicCenterSub25Witness T P (hWitness T P hP hcenter)

/-- **Section 3 Proof-Mined Theorem 35ai (`0 sorry`, Constructive, `0 Classical.choice`) — Direct Periodic-Center Contradiction from `SameWindow (col -1) W t u` and `u ≤ W + 25`**:
    Under a `P`-periodic center (`∀ step, T ≤ step → cell (step + P) 0 = cell step 0`), if
    `T ≤ t ∧ t < u ∧ 54 ≤ u ∧ t % P = u % P ∧ SameWindow (fun s => cell s (-1)) W t u ∧ u ≤ W + 25`,
    then `bandAgree_iff_col_minus_one_sameWindow` yields `BandAgree W t u` and
    `not_bandAgree_of_le_add_twenty_five` immediately yields `False` (sharpening Theorem 15's `u ≤ L`
    requirement by 25 steps to `u ≤ W + 25`). -/
theorem false_of_periodic_center_sameWindow_le_add_twenty_five {T P W t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t < u) (hu54 : 54 ≤ u) (hphase : t % P = u % P)
    (hwin : SameWindow (fun s => cell s (-1)) W t u) (hle : u ≤ W + 25) :
    False := by
  have hu : T ≤ u := by omega
  have hband : BandAgree W t u :=
    (bandAgree_iff_col_minus_one_sameWindow hcenter ht hu hphase W).mpr hwin
  exact not_bandAgree_of_le_add_twenty_five htu hu54 hle hband

theorem center_not_eventually_period_ge_three_of_sub25_window_witness
    (hWitness : ∀ (T P : Nat), 3 ≤ P →
      (∀ step, T ≤ step → center (step + P) = center step) →
      PeriodicCenterSub25WindowWitness T P) :
    ∀ T P : Nat, 3 ≤ P → ¬ (∀ step : Nat, T ≤ step → center (step + P) = center step) := by
  intro T P hP hcenter
  rcases hWitness T P hP hcenter with ⟨W, t, u, ht, htu, hu54, hphase, hwin, hle⟩
  exact false_of_periodic_center_sameWindow_le_add_twenty_five hcenter ht htu hu54 hphase hwin hle

/-- **Section 3 Proof-Mined Theorem 35aj (`0 sorry`, Constructive, `0 Classical.choice`) — Exact Constant Sharpness (`C ≤ 25` vs `C ≥ 26`) for `W + 25 < u`**:
    Demonstrates why a lower bound `u ≤ W + C` (`W ≥ u - C`) clashes with `W + 25 < u` if and only if
    `C ≤ 25`:
    1. If `C ≤ 25`, then `u ≤ W + C` and `W + 25 < u` are contradictory for all `W, u : Nat`.
    2. If `26 ≤ C`, then for every `u ≥ 54`, the explicit width `W := u - 26` satisfies **both**
       `W + 25 < u` and `u ≤ W + C`, so an unspecified constant `C` (or any `C ≥ 26`) cannot contradict
       `W + 25 < u` alone. -/
theorem sub25_constant_threshold_sharpness :
    (∀ W u C : Nat, C ≤ 25 → u ≤ W + C → W + 25 < u → False) ∧
    (∀ u C : Nat, 54 ≤ u → 26 ≤ C → ∃ W : Nat, W + 25 < u ∧ u ≤ W + C) := by
  refine ⟨?_, ?_⟩
  · intro W u C hC hle hlt
    omega
  · intro u C hu54 hC26
    exact ⟨u - 26, by omega, by omega⟩

/-- **Section 3 Proof-Mined Lemma 35ak (`0 sorry`, Constructive, `0 Classical.choice`) — Elementary Exponential Lower Bound `W + 1 ≤ 2 ^ W`**:
    For every `W : Nat`, `W + 1 ≤ 2 ^ W`. -/
theorem two_pow_ge_add_one : ∀ (W : Nat), W + 1 ≤ 2 ^ W
  | 0 => by decide
  | W + 1 => by
      have ih := two_pow_ge_add_one W
      have hpow : 2 ^ (W + 1) = 2 ^ W * 2 := Nat.pow_succ 2 W
      omega

/-- **Section 3 Proof-Mined Theorem 35al (`0 sorry`, Constructive, `0 Classical.choice`) — Formal Obstruction: Naive Exponential Pigeonhole Horizon `N + 2^W * P` Strictly Exceeds `W + 25`**:
    Proves that the generic pigeonhole horizon `N + 2 ^ W * P` from
    `pigeonhole_phase_aligned_band_agreement` grows exponentially in `W` and strictly exceeds the
    linear threshold `W + 25`:
    1. Whenever `25 ≤ N` and `1 ≤ P`, `W + 25 < N + 2 ^ W * P` for **all** `W : Nat`.
    2. Even when `N = 0`, for any period `3 ≤ P` and any width `4 ≤ W`, `W + 25 < N + 2 ^ W * P`. -/
theorem exponential_pigeonhole_horizon_gt_add_twenty_five :
    (∀ N W P : Nat, 25 ≤ N → 1 ≤ P → W + 25 < N + 2 ^ W * P) ∧
    (∀ N W P : Nat, 4 ≤ W → 3 ≤ P → W + 25 < N + 2 ^ W * P) := by
  refine ⟨?_, ?_⟩
  · intro N W P hN hP
    have hpow : W + 1 ≤ 2 ^ W := two_pow_ge_add_one W
    have hmul : 2 ^ W * 1 ≤ 2 ^ W * P := Nat.mul_le_mul_left (2 ^ W) hP
    omega
  · intro N W P hW4 hP3
    have hpow_diff : ∀ k : Nat, k + 12 ≤ 2 ^ (k + 4) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
          have hid : k + 1 + 4 = (k + 4) + 1 := by omega
          have hstep : 2 ^ ((k + 4) + 1) = 2 ^ (k + 4) * 2 := Nat.pow_succ 2 (k + 4)
          rw [hid, hstep]
          omega
    have hk := hpow_diff (W - 4)
    have hidW : W - 4 + 4 = W := by omega
    rw [hidW] at hk
    have hmul : 2 ^ W * 3 ≤ 2 ^ W * P := Nat.mul_le_mul_left (2 ^ W) hP3
    omega

/-- **Section 3 Proof-Mined Corollary 35am (`0 sorry`, Constructive, `0 Classical.choice`) — Insufficiency of Generic Exponential Pigeonhole Upper Bound for `u ≤ W + 25`**:
    Whenever `(25 ≤ N ∧ 1 ≤ P) ∨ (4 ≤ W ∧ 3 ≤ P)`, the upper bound `u ≤ N + 2 ^ W * P` supplied by
    `pigeonhole_phase_aligned_band_agreement` admits `u := N + 2 ^ W * P` satisfying `u ≤ N + 2 ^ W * P`
    while strictly violating `u ≤ W + 25` (`¬ (u ≤ W + 25)`). -/
theorem pigeonhole_upper_bound_insufficient_for_le_add_twenty_five {N W P : Nat}
    (hcond : (25 ≤ N ∧ 1 ≤ P) ∨ (4 ≤ W ∧ 3 ≤ P)) :
    ∃ u : Nat, u ≤ N + 2 ^ W * P ∧ ¬ (u ≤ W + 25) := by
  refine ⟨N + 2 ^ W * P, Nat.le_refl _, ?_⟩
  rcases hcond with ⟨hN, hP⟩ | ⟨hW4, hP3⟩
  · have hlt := exponential_pigeonhole_horizon_gt_add_twenty_five.1 N W P hN hP
    omega
  · have hlt := exponential_pigeonhole_horizon_gt_add_twenty_five.2 N W P hW4 hP3
    omega

/-- Parameterized all-`true` left sub-diagonal shielding wall predicate at sub-diagonal offset `K`
    and explicit spatial onset `T_wall`:
    asserts that `cell (s + K) (-s) = true` for all `s ≥ T_wall`. -/
def AllTrueSubdiagWall (K T_wall : Nat) : Prop :=
  ∀ s : Nat, T_wall ≤ s → cell (s + K) (-(s : Int)) = true

/-- **Statement 1 (Conditional Wall Transfer Hypothesis)** at sub-diagonal `k`, period `M`, and onset `t0`:
    1. Sub-diagonal `k` is `M`-periodic from `t0` (`SubdiagPeriodic k M t0`),
    2. Sub-diagonal `k + 1` is an all-`false` zero wall from `t0 + 1`, and
    3. Sub-diagonal `k + 2` strictly period-doubles (`xor` discrepancy `true` at `t0`). -/
def ConditionalWallTransferHypothesis (k M t0 : Nat) : Prop :=
  SubdiagPeriodic k M t0 ∧
  (∀ s : Nat, t0 ≤ s → cell ((s + 1) + (k + 1)) (-((s + 1 : Nat) : Int)) = false) ∧
  xor (cell ((t0 + M) + (k + 2)) (-((t0 + M : Nat) : Int)))
      (cell (t0 + (k + 2)) (-(t0 : Int))) = true

/-- **Statement 2 (Existence of Recurring Shielding Walls)**:
    Asserts that for every minimum offset `K_min`, there exist a sub-diagonal offset `K ≥ K_min`
    and an onset `T_wall` such that `AllTrueSubdiagWall K T_wall` holds. -/
def RecurringAllTrueWallFamily : Prop :=
  ∀ K_min : Nat, ∃ K T_wall : Nat, K_min ≤ K ∧ AllTrueSubdiagWall K T_wall

/-- **Statement 3 (Onset-Controlled Wall Witness for a Hypothetical Periodic Center)**:
    Separates mere wall existence (Statement 2) from the onset-to-horizon geometry required to
    refute a center-periodicity witness pair `(t, u)`:
    - `AllTrueSubdiagWall K T_wall` holds at sub-diagonal `K` with onset `T_wall`,
    - `T_wall + K ≤ u` (onset-to-horizon control: the wall has settled by time `u`),
    - `t + K < u` (light-cone separation: `-(u - K)` is outside `t`'s causal cone), and
    - `u ≤ W + K - 1` (`u - K < W`, so `-(u - K)` lies within the agreement width `W`). -/
def OnsetControlledWallWitness (T P : Nat) : Prop :=
  ∃ K T_wall W t u : Nat,
    AllTrueSubdiagWall K T_wall ∧
    T ≤ t ∧ t + K < u ∧ T_wall + K ≤ u ∧ u - K < W ∧
    t % P = u % P ∧ BandAgree W t u

/-- **Section 3 Proof-Mined Theorem 35an (`0 sorry`, Constructive, `0 Classical.choice`) — Conditional Wall Transfer Produces an Explicit-Onset All-`true` Shielding Wall (`K = k + 3`, `T_wall = t0 + M + 3`)**:
    1. For any `(k, M, t0)`, `ConditionalWallTransferHypothesis k M t0` implies
       `AllTrueSubdiagWall (k + 3) (t0 + M + 3)` via `strict_period_doubling_forces_all_true_and_neg_shift`.
    2. Concrete verified instances hold at `K = 4` (`T_wall = 0`), `K = 9` (`T_wall = 0`), and
       `K = 30` (`T_wall = 20`, together with `ConditionalWallTransferHypothesis 27 4 15`). -/
theorem allTrueSubdiagWall_of_conditionalWallTransfer {k M t0 : Nat}
    (hHyp : ConditionalWallTransferHypothesis k M t0) :
    AllTrueSubdiagWall (k + 3) (t0 + M + 3) := by
  rcases hHyp with ⟨hk, hzero, hstrict⟩
  have hall := (strict_period_doubling_forces_all_true_and_neg_shift hk hzero hstrict).1
  intro s hs
  exact hall s (by omega)

theorem verified_allTrueSubdiagWalls_four_nine_thirty :
    AllTrueSubdiagWall 4 0 ∧
    AllTrueSubdiagWall 9 0 ∧
    AllTrueSubdiagWall 30 20 ∧
    ConditionalWallTransferHypothesis 27 4 15 := by
  refine ⟨fun s _hs => cell_fourth_left_subdiag_true s,
          fun s _hs => cell_ninth_left_subdiag_true s,
          fun s hs => cell_thirtieth_left_subdiag_true_of_ge_twenty s hs,
          ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rw [cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen (s + 4) (by omega),
        cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen s hs]
    have hmod : (s + 4) % 4 = s % 4 := by omega
    rw [hmod]
  · intro s hs
    exact cell_twenty_eighth_left_subdiag_false_of_ge_fifteen (s + 1) (by omega)
  · rw [cell_twenty_ninth_left_subdiag_step_four_neg_of_ge_fifteen 15 (Nat.le_refl 15)]
    cases cell (15 + 29) (-(15 : Int)) <;> rfl

/-- **Section 3 Proof-Mined Theorem 35ao (`0 sorry`, Constructive, `0 Classical.choice`) — Parameterized Onset-to-Horizon Wall Non-Agreement Theorem**:
    Given `AllTrueSubdiagWall K T_wall`, for any `W, t, u : Nat` satisfying:
    1. `T_wall + K ≤ u` (onset-to-horizon condition),
    2. `t + K < u` (light-cone separation), and
    3. `u - K < W` (band-width inclusion),
    spatial band agreement `BandAgree W t u` is impossible (`¬ BandAgree W t u`). -/
theorem not_bandAgree_of_allTrueSubdiagWall {K T_wall W t u : Nat}
    (hwall : AllTrueSubdiagWall K T_wall)
    (honset : T_wall + K ≤ u)
    (hcone : t + K < u)
    (hwidth : u - K < W) :
    ¬ BandAgree W t u := by
  intro hband
  have hd : u - K - 1 < W := by omega
  have heq := hband (u - K - 1) hd
  have hidx : -((u - K - 1 + 1 : Nat) : Int) = -((u - K : Nat) : Int) := by omega
  rw [hidx] at heq
  have hf : cell t (-((u - K : Nat) : Int)) = false :=
    cell_eq_false_of_lt t (-((u - K : Nat) : Int)) (by omega)
  have ht : cell u (-((u - K : Nat) : Int)) = true := by
    have hu_eq : u = (u - K) + K := by omega
    have hsub := hwall (u - K) (by omega)
    rw [← hu_eq] at hsub
    exact hsub
  rw [hf, ht] at heq
  exact Bool.noConfusion heq

/-- **Section 3 Proof-Mined Corollary 35ap (`0 sorry`, Constructive, `0 Classical.choice`) — End-to-End Conditional Wall Transfer to Subcone Non-Agreement & Refutation of `OnsetControlledWallWitness`**:
    1. Combining Statement 1 (`ConditionalWallTransferHypothesis k M t0`) with Statement 3
       (`not_bandAgree_of_allTrueSubdiagWall` at `K = k + 3`, `T_wall = t0 + M + 3`) refutes
       `BandAgree W t u` whenever `(t0 + M + 3) + (k + 3) ≤ u`, `t + (k + 3) < u`, and `u - (k + 3) < W`.
    2. Consequently, `¬ OnsetControlledWallWitness T P` holds unconditionally for all `T, P : Nat`. -/
theorem conditional_wall_transfer_not_bandAgree {k M t0 W t u : Nat}
    (hHyp : ConditionalWallTransferHypothesis k M t0)
    (honset : (t0 + M + 3) + (k + 3) ≤ u)
    (hcone : t + (k + 3) < u)
    (hwidth : u - (k + 3) < W) :
    ¬ BandAgree W t u :=
  not_bandAgree_of_allTrueSubdiagWall
    (allTrueSubdiagWall_of_conditionalWallTransfer hHyp) honset hcone hwidth

theorem not_onsetControlledWallWitness (T P : Nat) :
    ¬ OnsetControlledWallWitness T P := by
  rintro ⟨K, T_wall, W, t, u, hwall, _ht, hcone, honset, hwidth, _hphase, hband⟩
  exact not_bandAgree_of_allTrueSubdiagWall hwall honset hcone hwidth hband

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1h. Mechanism 2 & Mechanism 1 Analysis (`MSG-149`): Unconditional Left-Bijective Backward
--      Sub-Diagonal Synchronization Descent & Same-Subdiagonal Periodicity Transfer
--      (`0 sorryAx`, `0 Classical.choice`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Section 3 Proof-Mined Lemma 35aq (`0 sorry`, Constructive, `0 Classical.choice`) — Two Consecutive All-`true` Sub-Diagonals Force Predecessor Sub-Diagonal All-`false`**:
    If sub-diagonal `m + 1` and sub-diagonal `m + 2` are both identically `true` for all `u ≥ t0`,
    then `subdiag_step_eq_rule m` (`rule l true true = !l`) forces sub-diagonal `m` to be identically
    `false` for all `u ≥ t0 + 2`. -/
theorem two_consecutive_all_true_forces_pred_all_false {m t0 : Nat}
    (ht1 : ∀ u : Nat, t0 ≤ u → cell (u + (m + 1)) (-(u : Int)) = true)
    (ht2 : ∀ u : Nat, t0 ≤ u → cell (u + (m + 2)) (-(u : Int)) = true) :
    ∀ u : Nat, t0 + 2 ≤ u → cell (u + m) (-(u : Int)) = false := by
  intro u hu
  have hrule := subdiag_step_eq_rule m (u - 2)
  have hid2 : (u - 2) + 2 = u := by omega
  have hid1 : (u - 2) + 1 = u - 1 := by omega
  rw [hid2, hid1] at hrule
  have h1 : cell ((u - 1) + (m + 1)) (-((u - 1 : Nat) : Int)) = true := ht1 (u - 1) (by omega)
  have h2a : cell ((u - 1) + (m + 2)) (-((u - 1 : Nat) : Int)) = true := ht2 (u - 1) (by omega)
  have h2b : cell ((u - 2) + (m + 2)) (-((u - 2 : Nat) : Int)) = true := ht2 (u - 2) (by omega)
  rw [h1, h2a, h2b] at hrule
  revert hrule
  cases cell (u + m) (-(u : Int)) <;> decide

/-- **Section 3 Proof-Mined Lemma 35ar (`0 sorry`, Constructive, `0 Classical.choice`) — All-`false` Plus All-`true` Sub-Diagonals Force Predecessor Sub-Diagonal All-`false`**:
    If sub-diagonal `m + 1` is identically `false` for all `u ≥ t0` and sub-diagonal `m + 2` is
    identically `true` for all `u ≥ t0`, then `subdiag_step_eq_rule m` (`rule l false true = !l`)
    forces sub-diagonal `m` to be identically `false` for all `u ≥ t0 + 2`. -/
theorem all_false_and_all_true_forces_pred_all_false {m t0 : Nat}
    (hf1 : ∀ u : Nat, t0 ≤ u → cell (u + (m + 1)) (-(u : Int)) = false)
    (ht2 : ∀ u : Nat, t0 ≤ u → cell (u + (m + 2)) (-(u : Int)) = true) :
    ∀ u : Nat, t0 + 2 ≤ u → cell (u + m) (-(u : Int)) = false := by
  intro u hu
  have hrule := subdiag_step_eq_rule m (u - 2)
  have hid2 : (u - 2) + 2 = u := by omega
  have hid1 : (u - 2) + 1 = u - 1 := by omega
  rw [hid2, hid1] at hrule
  have h1 : cell ((u - 1) + (m + 1)) (-((u - 1 : Nat) : Int)) = false := hf1 (u - 1) (by omega)
  have h2a : cell ((u - 1) + (m + 2)) (-((u - 1 : Nat) : Int)) = true := ht2 (u - 1) (by omega)
  have h2b : cell ((u - 2) + (m + 2)) (-((u - 2 : Nat) : Int)) = true := ht2 (u - 2) (by omega)
  rw [h1, h2a, h2b] at hrule
  revert hrule
  cases cell (u + m) (-(u : Int)) <;> decide

/-- **Section 3 Proof-Mined Lemma 35as (`0 sorry`, Constructive, `0 Classical.choice`) — Two Consecutive All-`false` Sub-Diagonals Force Predecessor Sub-Diagonal All-`false`**:
    If sub-diagonal `m + 1` and sub-diagonal `m + 2` are both identically `false` for all `u ≥ t0`,
    then `all_zero_subdiag_forces_parent_shift_eq` forces sub-diagonal `m` to be identically `false`
    for all `u ≥ t0 + 2`. -/
theorem two_consecutive_all_false_forces_pred_all_false {m t0 : Nat}
    (hf1 : ∀ u : Nat, t0 ≤ u → cell (u + (m + 1)) (-(u : Int)) = false)
    (hf2 : ∀ u : Nat, t0 ≤ u → cell (u + (m + 2)) (-(u : Int)) = false) :
    ∀ u : Nat, t0 + 2 ≤ u → cell (u + m) (-(u : Int)) = false := by
  intro u hu
  have hshift := all_zero_subdiag_forces_parent_shift_eq hf2 (u - 2) (by omega)
  have hid2 : (u - 2) + 2 = u := by omega
  have hid1 : (u - 2) + 1 = u - 1 := by omega
  rw [hid2, hid1] at hshift
  rw [hshift]
  exact hf1 (u - 1) (by omega)

/-- **Section 3 Proof-Mined Theorem 35at (`0 sorry`, Constructive, `0 Classical.choice`) — Universal Impossibility of Two Consecutive All-`false` Left Sub-Diagonals**:
    For EVERY `m : Nat` and EVERY onset `t0 : Nat`, sub-diagonals `m` and `m + 1` cannot both be
    identically `false` for all `u ≥ t0` (descending by induction on `m` to `m = 0`, where
    `cell_left_edge` is `true`). -/
theorem no_two_consecutive_all_false_subdiags :
    ∀ (m t0 : Nat),
      (∀ u : Nat, t0 ≤ u → cell (u + m) (-(u : Int)) = false) →
      (∀ u : Nat, t0 ≤ u → cell (u + (m + 1)) (-(u : Int)) = false) →
      False
  | 0, t0, hf0, _hf1 => by
      have h0 := hf0 t0 (Nat.le_refl t0)
      have htrue := cell_left_edge t0
      rw [Nat.add_zero] at h0
      rw [h0] at htrue
      exact Bool.noConfusion htrue
  | m + 1, t0, hf1, hf2 => by
      have hf0 : ∀ u : Nat, t0 + 2 ≤ u → cell (u + m) (-(u : Int)) = false :=
        two_consecutive_all_false_forces_pred_all_false hf1 hf2
      have hf1' : ∀ u : Nat, t0 + 2 ≤ u → cell (u + (m + 1)) (-(u : Int)) = false :=
        fun u hu => hf1 u (by omega)
      exact no_two_consecutive_all_false_subdiags m (t0 + 2) hf0 hf1'

/-- **Section 3 Proof-Mined Theorem 35au (`0 sorry`, Constructive, `0 Classical.choice`) — Universal Impossibility of Two Consecutive All-`true` Left Sub-Diagonals Beyond the Left Edge (`d > 0`)**:
    For EVERY positive offset `d > 0` (`1 ≤ d`) and EVERY onset `t0 : Nat`, sub-diagonals `d` and
    `d + 1` cannot both be identically `true` for all `u ≥ t0`!
    - At `d = 1`, `d + 1 = 2` contradicts `cell_second_left_subdiag_all` (`cell (t0 + 2) (-t0) = false`).
    - At `d = m + 2`, Lemmas 35aq and 35ar force sub-diagonals `m + 1` and `m` to be all-`false`
      from `t0 + 4`, contradicting `no_two_consecutive_all_false_subdiags`! -/
theorem no_two_consecutive_all_true_subdiags_of_pos {d t0 : Nat} (hd : 0 < d)
    (ht1 : ∀ u : Nat, t0 ≤ u → cell (u + d) (-(u : Int)) = true)
    (ht2 : ∀ u : Nat, t0 ≤ u → cell (u + (d + 1)) (-(u : Int)) = true) :
    False := by
  rcases d with _ | _ | m
  · omega
  · have h2 := ht2 t0 (Nat.le_refl t0)
    have hf2 := cell_second_left_subdiag_all t0
    rw [h2] at hf2
    exact Bool.noConfusion hf2
  · have hf1 : ∀ u : Nat, t0 + 2 ≤ u → cell (u + (m + 1)) (-(u : Int)) = false :=
      two_consecutive_all_true_forces_pred_all_false (m := m + 1) ht1 ht2
    have ht1' : ∀ u : Nat, t0 + 2 ≤ u → cell (u + (m + 2)) (-(u : Int)) = true :=
      fun u hu => ht1 u (by omega)
    have hf0 : ∀ u : Nat, (t0 + 2) + 2 ≤ u → cell (u + m) (-(u : Int)) = false :=
      all_false_and_all_true_forces_pred_all_false (m := m) hf1 ht1'
    have hf1' : ∀ u : Nat, (t0 + 2) + 2 ≤ u → cell (u + (m + 1)) (-(u : Int)) = false :=
      fun u hu => hf1 u (by omega)
    exact no_two_consecutive_all_false_subdiags m ((t0 + 2) + 2) hf0 hf1'

/-- **Section 3 Proof-Mined Theorem 35av (`0 sorry`, Constructive, `0 Classical.choice`) — Left-Bijective Backward Sub-Diagonal Synchronization Descent (`(a+1, b+1) ∧ (a+2, b+2) ⟹ (a, b)`)**:
    1. (`subdiag_sync_step_down`): Because `rule l c r` is left-bijective (`rule_left_bijective_iff`),
       if sub-diagonal pairs `(a + 1, b + 1)` and `(a + 2, b + 2)` agree for all `u ≥ t0`, then
       predecessor pair `(a, b)` agrees for all `u ≥ t0 + 2`.
    2. (`subdiag_sync_descend_steps`): By induction on `m`, if `(a + m, b + m)` and
       `(a + m + 1, b + m + 1)` agree for all `u ≥ t0`, then `(a, b)` and `(a + 1, b + 1)` agree for
       all `u ≥ t0 + 2 * m`. -/
theorem subdiag_sync_step_down {a b t0 : Nat}
    (hsync1 : ∀ u : Nat, t0 ≤ u → cell (u + (a + 1)) (-(u : Int)) = cell (u + (b + 1)) (-(u : Int)))
    (hsync2 : ∀ u : Nat, t0 ≤ u → cell (u + (a + 2)) (-(u : Int)) = cell (u + (b + 2)) (-(u : Int))) :
    ∀ u : Nat, t0 + 2 ≤ u → cell (u + a) (-(u : Int)) = cell (u + b) (-(u : Int)) := by
  intro u hu
  have hrule_a := subdiag_step_eq_rule a (u - 2)
  have hrule_b := subdiag_step_eq_rule b (u - 2)
  have hid2 : (u - 2) + 2 = u := by omega
  have hid1 : (u - 2) + 1 = u - 1 := by omega
  rw [hid2, hid1] at hrule_a hrule_b
  have heq_out : cell ((u - 1) + (a + 2)) (-((u - 1 : Nat) : Int)) =
      cell ((u - 1) + (b + 2)) (-((u - 1 : Nat) : Int)) :=
    hsync2 (u - 1) (by omega)
  have heq_mid : cell ((u - 1) + (a + 1)) (-((u - 1 : Nat) : Int)) =
      cell ((u - 1) + (b + 1)) (-((u - 1 : Nat) : Int)) :=
    hsync1 (u - 1) (by omega)
  have heq_right : cell ((u - 2) + (a + 2)) (-((u - 2 : Nat) : Int)) =
      cell ((u - 2) + (b + 2)) (-((u - 2 : Nat) : Int)) :=
    hsync2 (u - 2) (by omega)
  rw [hrule_a, hrule_b, heq_mid, heq_right] at heq_out
  exact (rule_left_bijective_iff _ _ _ _).mp heq_out

theorem subdiag_sync_descend_steps :
    ∀ (m a b t0 : Nat),
      (∀ u : Nat, t0 ≤ u → cell (u + (a + m)) (-(u : Int)) = cell (u + (b + m)) (-(u : Int))) →
      (∀ u : Nat, t0 ≤ u → cell (u + (a + m + 1)) (-(u : Int)) = cell (u + (b + m + 1)) (-(u : Int))) →
      (∀ u : Nat, t0 + 2 * m ≤ u → cell (u + a) (-(u : Int)) = cell (u + b) (-(u : Int))) ∧
      (∀ u : Nat, t0 + 2 * m ≤ u → cell (u + (a + 1)) (-(u : Int)) = cell (u + (b + 1)) (-(u : Int)))
  | 0, a, b, t0, hsync1, hsync2 => by
      simpa using ⟨hsync1, hsync2⟩
  | m + 1, a, b, t0, hsync1, hsync2 => by
      have hsync1' : ∀ u : Nat, t0 ≤ u →
          cell (u + ((a + m) + 1)) (-(u : Int)) = cell (u + ((b + m) + 1)) (-(u : Int)) := by
        intro u hu
        have ha : (a + m) + 1 = a + (m + 1) := by omega
        have hb : (b + m) + 1 = b + (m + 1) := by omega
        rw [ha, hb]
        exact hsync1 u hu
      have hsync2' : ∀ u : Nat, t0 ≤ u →
          cell (u + ((a + m) + 2)) (-(u : Int)) = cell (u + ((b + m) + 2)) (-(u : Int)) := by
        intro u hu
        have ha : (a + m) + 2 = a + (m + 1) + 1 := by omega
        have hb : (b + m) + 2 = b + (m + 1) + 1 := by omega
        rw [ha, hb]
        exact hsync2 u hu
      have hstep0 : ∀ u : Nat, t0 + 2 ≤ u →
          cell (u + (a + m)) (-(u : Int)) = cell (u + (b + m)) (-(u : Int)) :=
        subdiag_sync_step_down hsync1' hsync2'
      have hstep1 : ∀ u : Nat, t0 + 2 ≤ u →
          cell (u + (a + m + 1)) (-(u : Int)) = cell (u + (b + m + 1)) (-(u : Int)) :=
        fun u hu => hsync1' u (by omega)
      have ih := subdiag_sync_descend_steps m a b (t0 + 2) hstep0 hstep1
      refine ⟨?_, ?_⟩
      · intro u hu
        exact ih.1 u (by omega)
      · intro u hu
        exact ih.2 u (by omega)

/-- **Section 3 Proof-Mined Theorem 35aw (`0 sorry`, Constructive, `0 Classical.choice`) — Unconditional Impossibility of Consecutive Sub-Diagonal Pair Synchronization (`d > 0`)**:
    For EVERY `k : Nat`, EVERY positive shift `d > 0`, and EVERY onset `t0 : Nat`, it is
    **unconditionally impossible** for both `(k, k + d)` and `(k + 1, k + 1 + d)` to be synchronized
    for all `u ≥ t0`!
    *Proof*: Descending `k` steps via `subdiag_sync_descend_steps` synchronizes `(0, d)` and
    `(1, d + 1)` from `t0 + 2 * k`, forcing sub-diagonals `d` and `d + 1` to match sub-diagonals
    `0` (`cell_left_edge = true`) and `1` (`cell_first_left_subdiag = true`), which contradicts
    `no_two_consecutive_all_true_subdiags_of_pos`! -/
theorem no_consecutive_subdiag_pair_synchronized_forever {k d t0 : Nat} (hd : 0 < d)
    (hsync0 : ∀ u : Nat, t0 ≤ u → cell (u + k) (-(u : Int)) = cell (u + (k + d)) (-(u : Int)))
    (hsync1 : ∀ u : Nat, t0 ≤ u → cell (u + (k + 1)) (-(u : Int)) = cell (u + (k + 1 + d)) (-(u : Int))) :
    False := by
  have hsync0' : ∀ u : Nat, t0 ≤ u →
      cell (u + (0 + k)) (-(u : Int)) = cell (u + (d + k)) (-(u : Int)) := by
    intro u hu
    have h1 : 0 + k = k := by omega
    have h2 : d + k = k + d := by omega
    rw [h1, h2]
    exact hsync0 u hu
  have hsync1' : ∀ u : Nat, t0 ≤ u →
      cell (u + (0 + k + 1)) (-(u : Int)) = cell (u + (d + k + 1)) (-(u : Int)) := by
    intro u hu
    have h1 : 0 + k + 1 = k + 1 := by omega
    have h2 : d + k + 1 = k + 1 + d := by omega
    rw [h1, h2]
    exact hsync1 u hu
  obtain ⟨h0, h1⟩ := subdiag_sync_descend_steps k 0 d t0 hsync0' hsync1'
  have ht_d : ∀ u : Nat, t0 + 2 * k ≤ u → cell (u + d) (-(u : Int)) = true := by
    intro u hu
    have heq := (h0 u hu).symm
    rw [Nat.add_zero, cell_left_edge u] at heq
    exact heq
  have ht_d1 : ∀ u : Nat, t0 + 2 * k ≤ u → cell (u + (d + 1)) (-(u : Int)) = true := by
    intro u hu
    have heq := (h1 u hu).symm
    rw [Nat.zero_add, cell_first_left_subdiag u] at heq
    exact heq
  exact no_two_consecutive_all_true_subdiags_of_pos hd ht_d ht_d1

/-- **Section 3 Proof-Mined Corollary 35ax (`0 sorry`, Constructive, `0 Classical.choice`) — Witness-Free Consecutive Sub-Diagonal Synchronization Refutation of `BandAgree` (`div 5`)**:
    Removes the concrete discrepancy witness `hdisc` from `not_bandAgree_of_subdiag_pair_discrepancy_div_five`
    (Corollary 34s) and `bandCollision_of_subdiag_pair_discrepancy_div_five` (Corollary 34t):
    under a `P`-periodic center at phase-aligned times `T ≤ t < u` (`t % P = u % P`), for any `k + 1 < t`,
    whenever `10 * (2 ^ ((k + 1 + (u - t) + 2) / 5) - 1) ≤ t - (k + 1)` and
    `(t - k) + 2 * (2 ^ ((k + 1 + (u - t) + 2) / 5) - 1) ≤ W`, `BandAgree W t u` would synchronize
    both `(k, k + (u - t))` and `(k + 1, k + 1 + (u - t))` for all `s ≥ t - k`, which is
    **unconditionally impossible** by `no_consecutive_subdiag_pair_synchronized_forever`! -/
theorem not_bandAgree_of_consecutive_subdiag_sync_div_five {T P W t u k : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t < u) (hphase : t % P = u % P)
    (hkt : k + 1 < t)
    (hOnset : 10 * (2 ^ ((k + 1 + (u - t) + 2) / 5) - 1) ≤ t - (k + 1))
    (hW : (t - k) + 2 * (2 ^ ((k + 1 + (u - t) + 2) / 5) - 1) ≤ W) :
    ¬ BandAgree W t u := by
  intro hband
  have hdiv_le : (k + (u - t) + 2) / 5 ≤ (k + 1 + (u - t) + 2) / 5 :=
    Nat.div_le_div_right (by omega)
  have hpow_le : 2 ^ ((k + (u - t) + 2) / 5) ≤ 2 ^ ((k + 1 + (u - t) + 2) / 5) :=
    Nat.pow_le_pow_right (by omega) hdiv_le
  have hsync0 : ∀ s : Nat, t - k ≤ s →
      cell (s + k) (-(s : Int)) = cell (s + (k + (u - t))) (-(s : Int)) :=
    bandAgree_synchronizes_subdiag_pair_forever_div_five
      hcenter ht (by omega) hphase hband (by omega) (by omega) (by omega)
  have hsync1_raw : ∀ s : Nat, t - (k + 1) ≤ s →
      cell (s + (k + 1)) (-(s : Int)) = cell (s + (k + 1 + (u - t))) (-(s : Int)) :=
    bandAgree_synchronizes_subdiag_pair_forever_div_five (k := k + 1)
      hcenter ht (by omega) hphase hband hkt hOnset (by omega)
  have hsync1 : ∀ s : Nat, t - k ≤ s →
      cell (s + (k + 1)) (-(s : Int)) = cell (s + (k + 1 + (u - t))) (-(s : Int)) :=
    fun s hs => hsync1_raw s (by omega)
  exact no_consecutive_subdiag_pair_synchronized_forever (d := u - t) (by omega) hsync0 hsync1

theorem bandCollision_of_consecutive_subdiag_sync_div_five {T P W t u k : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t < u) (hphase : t % P = u % P)
    (hkt : k + 1 < t)
    (hOnset : 10 * (2 ^ ((k + 1 + (u - t) + 2) / 5) - 1) ≤ t - (k + 1))
    (hbandW : BandAgree W t u) :
    ∃ d : Nat, W ≤ d ∧ d < (t - k) + 2 * (2 ^ ((k + 1 + (u - t) + 2) / 5) - 1) ∧ BandCollision T P d t u := by
  have hu : T ≤ u := by omega
  have hnot : ¬ BandAgree ((t - k) + 2 * (2 ^ ((k + 1 + (u - t) + 2) / 5) - 1)) t u :=
    not_bandAgree_of_consecutive_subdiag_sync_div_five
      hcenter ht htu hphase hkt hOnset (Nat.le_refl _)
  obtain ⟨d, hd_lt, hband_d, hne_d⟩ :=
    exists_minimal_discrepancy_of_not_bandAgree ((t - k) + 2 * (2 ^ ((k + 1 + (u - t) + 2) / 5) - 1)) hnot
  have hWd : W ≤ d := by
    apply Nat.le_of_not_lt
    intro hdW
    exact hne_d (hbandW d hdW)
  exact ⟨d, hWd, hd_lt, ⟨ht, hu, hphase, hband_d, hne_d⟩⟩

/-- **Section 3 Proof-Mined Theorem 35ay (`0 sorry`, Constructive, `0 Classical.choice`) — Same-Subdiagonal Periodicity Transfer & Row-`u` Spatial Shift Identity (`MSG-149` Mechanism 2 Analysis)**:
    Clarifies the exact role of `2 ^ ((k + 2) / 5) ∣ (u - t)` (available from pigeonhole when
    `u - t` is a multiple of `2^m * P`):
    1. (`same_subdiag_cell_eq_of_dvd_sub_div_five`): Along a **single** sub-diagonal `k ≤ t` with
       `10 * (2 ^ ((k + 2) / 5) - 1) ≤ t - k` and `2 ^ ((k + 2) / 5) ∣ (u - t)`, the cell on
       sub-diagonal `k` at time `u` (column `-(u - k)`) equals the cell on sub-diagonal `k` at
       time `t` (column `-(t - k)`), with period `2 ^ ((k + 2) / 5)` independent of `u`.
    2. (`bandAgree_implies_row_u_spatial_shift_eq_of_dvd_div_five`): When combined with `BandAgree W t u`
       for `1 ≤ t - k ≤ W`, this equates two **different spatial columns inside row `u`**:
       `cell u (-((t - k) + (u - t))) = cell u (-(t - k))` (rather than propagating `BandAgree`
       inward to `-(u - 25)` at time `t`, where `cell t (-(u - 25)) = false`). -/
theorem same_subdiag_cell_eq_of_dvd_sub_div_five {t u k : Nat}
    (hkt : k ≤ t) (htu : t ≤ u)
    (hOnset : 10 * (2 ^ ((k + 2) / 5) - 1) ≤ t - k)
    (hdvd : 2 ^ ((k + 2) / 5) ∣ (u - t)) :
    cell u (-((u - k : Nat) : Int)) = cell t (-((t - k : Nat) : Int)) := by
  rcases hdvd with ⟨q, hq⟩
  have hper := subdiagPeriodic_explicit_onset_two_pow_div_five k
  have hshift := subdiagPeriodic_shift_mul hper q (t - k) hOnset
  have hu_sub : (t - k) + q * 2 ^ ((k + 2) / 5) = u - k := by
    rw [Nat.mul_comm]
    omega
  have hu_eq : (u - k) + k = u := by omega
  have ht_eq : (t - k) + k = t := by omega
  rw [hu_sub, hu_eq, ht_eq] at hshift
  exact hshift

theorem bandAgree_implies_row_u_spatial_shift_eq_of_dvd_div_five {W t u k : Nat}
    (hband : BandAgree W t u)
    (hkt : k < t) (htu : t ≤ u)
    (hOnset : 10 * (2 ^ ((k + 2) / 5) - 1) ≤ t - k)
    (hW : t - k ≤ W)
    (hdvd : 2 ^ ((k + 2) / 5) ∣ (u - t)) :
    cell u (-(((t - k) + (u - t) : Nat) : Int)) = cell u (-((t - k : Nat) : Int)) := by
  have hsame := same_subdiag_cell_eq_of_dvd_sub_div_five (by omega) htu hOnset hdvd
  have hband_eq := hband (t - k - 1) (by omega)
  have hidx1 : -((t - k - 1 + 1 : Nat) : Int) = -((t - k : Nat) : Int) := by omega
  have hidx2 : -((u - k : Nat) : Int) = -(((t - k) + (u - t) : Nat) : Int) := by omega
  rw [hidx1] at hband_eq
  rw [hidx2] at hsame
  exact hsame.trans hband_eq

/-- **Section 3 Proof-Mined Theorem 35az (`0 sorry`, Constructive, `0 Classical.choice`) — Controlled Band Refinement (`W ↦ W + 1`) from Dual Collisions or Three-Way Agreement Under `hcenter` (`MSG-153` Mechanism 1)**:
    1. (`bandCollision_pair_forces_wider_bandAgree_and_window`): Under `hcenter`, if two distinct
       times `t2 < t3` both collide with the same base time `t1` at width `W` (`BandCollision T P W t1 t2`
       and `BandCollision T P W t1 t3`), then because `cell _ (-(W + 1)) : Bool` is two-valued and
       both disagree with `cell t1 (-(W + 1))`, the pair `(t2, t3)` is phase-aligned (`t2 % P = t3 % P`)
       and satisfies **both** `BandAgree (W + 1) t2 t3` and `SameWindow (fun s => cell s (-1)) (W + 1) t2 t3`!
    2. (`three_way_bandAgree_refines_to_succ_width_and_window`): Under `hcenter`, for any three
       phase-aligned times `T ≤ t1 < t2 < t3` (`t1 % P = t2 % P` and `t1 % P = t3 % P`) satisfying
       `BandAgree W t1 t2` and `BandAgree W t1 t3`, there exist `t', u'` with `t1 ≤ t' ∧ t' < u' ∧ u' ≤ t3`
       (controlled horizon `u' ≤ t3`) satisfying `t' % P = u' % P`, `BandAgree (W + 1) t' u'`, and
       `SameWindow (fun s => cell s (-1)) (W + 1) t' u'`.
    3. (`bandAgree_cone_shrink_horizon_gap`): Conversely, naive forward cone shrinkage `(t, u) ↦ (t + j, u + j)`
       shifts the horizon-to-width gap from `u - (W + j)` to `(u + j) - W = (u - (W + j)) + 2 * j`. -/
theorem bandCollision_pair_forces_wider_bandAgree_and_window {T P W t1 t2 t3 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (_h23 : t2 < t3)
    (hcol12 : BandCollision T P W t1 t2)
    (hcol13 : BandCollision T P W t1 t3) :
    T ≤ t2 ∧ T ≤ t3 ∧ t2 % P = t3 % P ∧
    BandAgree (W + 1) t2 t3 ∧
    SameWindow (fun s => cell s (-1)) (W + 1) t2 t3 := by
  rcases hcol12 with ⟨_ht1, ht2, hphase12, hband12, hne12⟩
  rcases hcol13 with ⟨_ht1', ht3, hphase13, hband13, hne13⟩
  have hphase23 : t2 % P = t3 % P := hphase12.symm.trans hphase13
  have hbandW : BandAgree W t2 t3 := by
    intro d hd
    exact (hband12 d hd).symm.trans (hband13 d hd)
  have heqW : cell t2 (-((W + 1 : Nat) : Int)) = cell t3 (-((W + 1 : Nat) : Int)) := by
    revert hne12 hne13
    cases cell t1 (-((W + 1 : Nat) : Int)) <;>
      cases cell t2 (-((W + 1 : Nat) : Int)) <;>
      cases cell t3 (-((W + 1 : Nat) : Int)) <;> decide
  have hbandSucc : BandAgree (W + 1) t2 t3 := by
    intro d hd
    by_cases hdW : d < W
    · exact hbandW d hdW
    · have hdEq : d = W := by omega
      rw [hdEq]
      exact heqW
  have hwinSucc : SameWindow (fun s => cell s (-1)) (W + 1) t2 t3 :=
    (bandAgree_iff_col_minus_one_sameWindow hcenter ht2 ht3 hphase23 (W + 1)).mp hbandSucc
  exact ⟨ht2, ht3, hphase23, hbandSucc, hwinSucc⟩

theorem three_way_bandAgree_refines_to_succ_width_and_window {T P W t1 t2 t3 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht1 : T ≤ t1) (h12 : t1 < t2) (h23 : t2 < t3)
    (hphase12 : t1 % P = t2 % P) (hphase13 : t1 % P = t3 % P)
    (hband12 : BandAgree W t1 t2) (hband13 : BandAgree W t1 t3) :
    ∃ t' u' : Nat,
      t1 ≤ t' ∧ t' < u' ∧ u' ≤ t3 ∧ t' % P = u' % P ∧
      BandAgree (W + 1) t' u' ∧
      SameWindow (fun s => cell s (-1)) (W + 1) t' u' := by
  have ht2 : T ≤ t2 := by omega
  have ht3 : T ≤ t3 := by omega
  by_cases heq12 : cell t1 (-((W + 1 : Nat) : Int)) = cell t2 (-((W + 1 : Nat) : Int))
  · have hbandSucc : BandAgree (W + 1) t1 t2 := by
      intro d hd
      by_cases hdW : d < W
      · exact hband12 d hdW
      · have hdEq : d = W := by omega
        rw [hdEq]
        exact heq12
    have hwinSucc : SameWindow (fun s => cell s (-1)) (W + 1) t1 t2 :=
      (bandAgree_iff_col_minus_one_sameWindow hcenter ht1 ht2 hphase12 (W + 1)).mp hbandSucc
    exact ⟨t1, t2, Nat.le_refl t1, h12, by omega, hphase12, hbandSucc, hwinSucc⟩
  · by_cases heq13 : cell t1 (-((W + 1 : Nat) : Int)) = cell t3 (-((W + 1 : Nat) : Int))
    · have hbandSucc : BandAgree (W + 1) t1 t3 := by
        intro d hd
        by_cases hdW : d < W
        · exact hband13 d hdW
        · have hdEq : d = W := by omega
          rw [hdEq]
          exact heq13
      have hwinSucc : SameWindow (fun s => cell s (-1)) (W + 1) t1 t3 :=
        (bandAgree_iff_col_minus_one_sameWindow hcenter ht1 ht3 hphase13 (W + 1)).mp hbandSucc
      exact ⟨t1, t3, Nat.le_refl t1, by omega, Nat.le_refl t3, hphase13, hbandSucc, hwinSucc⟩
    · have hcol12 : BandCollision T P W t1 t2 := ⟨ht1, ht2, hphase12, hband12, heq12⟩
      have hcol13 : BandCollision T P W t1 t3 := ⟨ht1, ht3, hphase13, hband13, heq13⟩
      obtain ⟨_ht2, _ht3, hphase23, hbandSucc, hwinSucc⟩ :=
        bandCollision_pair_forces_wider_bandAgree_and_window hcenter h23 hcol12 hcol13
      exact ⟨t2, t3, by omega, h23, Nat.le_refl t3, hphase23, hbandSucc, hwinSucc⟩

theorem bandAgree_cone_shrink_horizon_gap (W u j : Nat) (hWj : W + j ≤ u) :
    (u + j) - W = (u - (W + j)) + 2 * j := by
  omega

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1i. Explicit Horizon-Gap `G(W, u) = u - (W + 25)` Accounting, Linear/Polynomial
--      State-Bound Thresholds, & Center-Boundary Reflection Law (`MSG-157`)
--      (`0 sorryAx`, `0 Classical.choice`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Explicit natural-number horizon gap `G(W, u) := u - (W + 25)` tracking the excess of the
    upper witness time `u` over the contradiction threshold `W + 25`. -/
def sub25HorizonGap (W u : Nat) : Nat :=
  u - (W + 25)

/-- **Section 3 Proof-Mined Theorem 35ba (`0 sorry`, Constructive, `0 Classical.choice`) — Explicit `sub25HorizonGap` Positivity & Three-Way Refinement Branch-3 Gap Growth (`MSG-157` §1 & §3.1)**:
    1. (`sub25HorizonGap_pos_of_bandAgree`): For any `t < u` with `54 ≤ u`, `BandAgree W t u` forces
       `0 < sub25HorizonGap W u` (`W + 25 < u`).
    2. (`three_way_refinement_branch3_gap_increase`): In `three_way_bandAgree_refines_to_succ_width_and_window`,
       while Branches 1 and 2 fix the upper time and decrease `sub25HorizonGap` by `1`
       (`sub25HorizonGap (W + 1) u + 1 = sub25HorizonGap W u` when `W + 25 < u`), Branch 3 transitions
       from `(W, t2)` to `(W + 1, t3)` with `t2 + P ≤ t3` (`3 ≤ P`), increasing both `u - W` and
       `sub25HorizonGap` by `(t3 - t2) - 1 ≥ P - 1 ≥ 2`! -/
theorem sub25HorizonGap_pos_of_bandAgree {W t u : Nat}
    (htu : t < u) (hu54 : 54 ≤ u) (hband : BandAgree W t u) :
    0 < sub25HorizonGap W u := by
  have hlt := bandAgree_imp_add_twenty_five_lt htu hu54 hband
  unfold sub25HorizonGap
  omega

theorem three_way_refinement_branch3_gap_increase {P W t2 t3 : Nat}
    (hP : 3 ≤ P) (ht23 : t2 + P ≤ t3) (hW : W + 25 ≤ t2) :
    (t2 - (W + 1) = (t2 - W) - 1) ∧
    (t3 - (W + 1) = (t2 - W) + (t3 - t2) - 1) ∧
    ((t2 - W) + (P - 1) ≤ t3 - (W + 1)) ∧
    ((t2 - W) + 2 ≤ t3 - (W + 1)) ∧
    (sub25HorizonGap (W + 1) t3 = sub25HorizonGap W t2 + (t3 - t2) - 1) ∧
    (sub25HorizonGap W t2 + 2 ≤ sub25HorizonGap (W + 1) t3) := by
  unfold sub25HorizonGap
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **Section 3 Proof-Mined Theorem 35bb (`0 sorry`, Constructive, `0 Classical.choice`) — Linear and Quadratic State-Bound Horizon Threshold Obstruction (`MSG-157` §2.A & §3.1)**:
    Demonstrates formally why replacing the exponential pigeonhole bound `2 ^ W` with a linear state
    bound `B ≥ W` (e.g. `B(W) = a * W + b` with `a ≥ 1`) or quadratic state bound `B(W) = W * W`
    still yields an upper-bound formula `N + P * B` that strictly exceeds `W + 25` for all `P ≥ 3`:
    1. For any `3 ≤ P` and `W ≤ B`, `W + 25 < N + P * B` whenever `26 ≤ N` or `13 ≤ W`.
    2. For `B = W * W` and `3 ≤ P`, `W + 25 < N + P * (W * W)` whenever `26 ≤ N` or `4 ≤ W`. -/
theorem linear_or_quadratic_state_bound_horizon_gt_add_twenty_five :
    (∀ N W P B : Nat, 3 ≤ P → W ≤ B → (26 ≤ N ∨ 13 ≤ W) → W + 25 < N + P * B) ∧
    (∀ N W P : Nat, 3 ≤ P → (26 ≤ N ∨ 4 ≤ W) → W + 25 < N + P * (W * W)) := by
  refine ⟨?_, ?_⟩
  · intro N W P B hP hWB hcond
    have hmul1 : 3 * W ≤ P * W := Nat.mul_le_mul_right W hP
    have hmul2 : P * W ≤ P * B := Nat.mul_le_mul_left P hWB
    rcases hcond with hN | hW
    · omega
    · omega
  · intro N W P hP hcond
    rcases hcond with hN | hW4
    · have hWW : W ≤ W * W := by
        cases W with
        | zero => omega
        | succ k =>
            have hpos : 1 ≤ k + 1 := by omega
            simpa using Nat.mul_le_mul_left (k + 1) hpos
      have hmul1 : 3 * W ≤ P * W := Nat.mul_le_mul_right W hP
      have hmul2 : P * W ≤ P * (W * W) := Nat.mul_le_mul_left P hWW
      omega
    · have h4W : 4 * W ≤ W * W := Nat.mul_le_mul_right W hW4
      have hmul1 : 3 * (4 * W) ≤ 3 * (W * W) := Nat.mul_le_mul_left 3 h4W
      have hmul2 : 3 * (W * W) ≤ P * (W * W) := Nat.mul_le_mul_right (W * W) hP
      omega

/-- **Section 3 Proof-Mined Lemma 35bc (`0 sorry`, Constructive, `0 Classical.choice`) — Exact Center-Column Evolution Step Identity**:
    For every `s : Nat`, `cell (s + 1) 0 = rule (cell s (-1)) (cell s 0) (cell s 1)`. -/
theorem cell_succ_zero_eq_rule (s : Nat) :
    cell (s + 1) 0 = rule (cell s (-1)) (cell s 0) (cell s 1) :=
  rfl

/-- **Section 3 Proof-Mined Theorem 35bd (`0 sorry`, Constructive, `0 Classical.choice`) — Center-Boundary Reflection / Transfer Law at Any `BandCollision` Under `hcenter` (`MSG-157` §3.2)**:
    Under `hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0`, whenever a phase-aligned pair
    `(t, u)` experiences `BandCollision T P d t u` at depth `d`:
    1. `SameWindow (fun s => cell s (-1)) d t u` holds on `[0, d)`,
    2. `cell (t + d) (-1) ≠ cell (u + d) (-1)` (first column-`-1` discrepancy at offset `d`),
    3. `cell (t + d) 0 = false ∧ cell (u + d) 0 = false` (a `BandCollision` can **never** occur when
       the center cell at step `t + d` is `true`!),
    4. `cell (t + d) 1 ≠ cell (u + d) 1` (the left-column discrepancy at `-(d + 1)` reflects across
       the `false` center cell into a right-column `+1` discrepancy at step `t + d` vs `u + d`!), and
    5. `xor (cell (t + d) (-1)) (cell (t + d) 1) = cell (t + d + 1) 0` and
       `xor (cell (u + d) (-1)) (cell (u + d) 1) = cell (u + d + 1) 0`. -/
theorem bandCollision_forces_center_false_and_col_plus_one_discrepancy {T P d t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hcol : BandCollision T P d t u) :
    SameWindow (fun s => cell s (-1)) d t u ∧
    cell (t + d) (-1) ≠ cell (u + d) (-1) ∧
    (cell (t + d) 0 = false ∧ cell (u + d) 0 = false) ∧
    cell (t + d) 1 ≠ cell (u + d) 1 ∧
    (xor (cell (t + d) (-1)) (cell (t + d) 1) = cell (t + d + 1) 0 ∧
     xor (cell (u + d) (-1)) (cell (u + d) 1) = cell (u + d + 1) 0) := by
  rcases hcol with ⟨ht, hu, hphase, hband, hne_edge⟩
  have hcont := phase_aligned_window_continuation_iff_outer_inflow
    hcenter ht hu hphase hband
  have hne_m1 : cell (t + d) (-1) ≠ cell (u + d) (-1) := by
    intro heq
    exact hne_edge (hcont.2.mp heq)
  have hc0 : cell (t + d) 0 = cell (u + d) 0 :=
    periodic_center_eq_of_phase_aligned hcenter ht hu hphase d
  have hc1 : cell (t + d + 1) 0 = cell (u + d + 1) 0 := by
    have h := periodic_center_eq_of_phase_aligned hcenter ht hu hphase (d + 1)
    simpa only [Nat.add_assoc] using h
  have hstep_t : cell (t + d + 1) 0 = rule (cell (t + d) (-1)) (cell (t + d) 0) (cell (t + d) 1) :=
    cell_succ_zero_eq_rule (t + d)
  have hstep_u : cell (u + d + 1) 0 = rule (cell (u + d) (-1)) (cell (u + d) 0) (cell (u + d) 1) :=
    cell_succ_zero_eq_rule (u + d)
  have hrule_eq :
      rule (cell (t + d) (-1)) (cell (t + d) 0) (cell (t + d) 1) =
      rule (cell (u + d) (-1)) (cell (u + d) 0) (cell (u + d) 1) := by
    rw [← hstep_t, ← hstep_u, hc1]
  have hreflection :
      (cell (t + d) 0 = false ∧ cell (u + d) 0 = false) ∧
      cell (t + d) 1 ≠ cell (u + d) 1 ∧
      (xor (cell (t + d) (-1)) (cell (t + d) 1) =
         rule (cell (t + d) (-1)) (cell (t + d) 0) (cell (t + d) 1) ∧
       xor (cell (u + d) (-1)) (cell (u + d) 1) =
         rule (cell (u + d) (-1)) (cell (u + d) 0) (cell (u + d) 1)) := by
    revert hne_m1 hc0 hrule_eq
    cases cell (t + d) (-1) <;>
      cases cell (u + d) (-1) <;>
      cases cell (t + d) 0 <;>
      cases cell (u + d) 0 <;>
      cases cell (t + d) 1 <;>
      cases cell (u + d) 1 <;> decide
  refine ⟨hcont.1, hne_m1, hreflection.1, hreflection.2.1, ?_⟩
  rw [← hstep_t, ← hstep_u] at hreflection
  exact hreflection.2.2

/-- **Section 3 Proof-Mined Theorem 35be (`0 sorry`, Constructive, `0 Classical.choice`) — Fixed-Pair Width Extension (`W ↦ W + 1`, `G ↦ G - 1`) When Center is `true` or Column `+1` Agrees Under `hcenter` (`MSG-157` §2.C & §3.2)**:
    Under `hcenter`, for any phase-aligned pair `T ≤ t, u` (`t % P = u % P`) satisfying `BandAgree W t u`:
    1. (`bandAgree_succ_of_center_true_or_col_plus_one_eq_under_hcenter`): If EITHER
       `cell (t + W) 0 = true` OR `cell (t + W) 1 = cell (u + W) 1`, then **`BandAgree (W + 1) t u`
       holds at the exact same pair `(t, u)`**!
    2. (`sub25HorizonGap_strict_decrease_of_fixed_pair_succ`): When `t < u` and `54 ≤ u`, this
       fixed-pair extension strictly decreases `sub25HorizonGap` by `1`:
       `sub25HorizonGap (W + 1) u < sub25HorizonGap W u` and
       `sub25HorizonGap (W + 1) u + 1 = sub25HorizonGap W u`. -/
theorem bandAgree_succ_of_center_true_or_col_plus_one_eq_under_hcenter {T P W t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P)
    (hband : BandAgree W t u)
    (hshield : cell (t + W) 0 = true ∨ cell (t + W) 1 = cell (u + W) 1) :
    BandAgree (W + 1) t u := by
  intro d hd
  by_cases hdW : d < W
  · exact hband d hdW
  · have hdEq : d = W := by omega
    rw [hdEq]
    by_cases hedge : cell t (-((W + 1 : Nat) : Int)) = cell u (-((W + 1 : Nat) : Int))
    · exact hedge
    · exfalso
      have hcol : BandCollision T P W t u := ⟨ht, hu, hphase, hband, hedge⟩
      have hrefl := bandCollision_forces_center_false_and_col_plus_one_discrepancy hcenter hcol
      rcases hshield with htrue | heq1
      · rw [hrefl.2.2.1.1] at htrue
        exact Bool.noConfusion htrue
      · exact hrefl.2.2.2.1 heq1

theorem sub25HorizonGap_strict_decrease_of_fixed_pair_succ {T P W t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t < u) (hu54 : 54 ≤ u) (hphase : t % P = u % P)
    (hband : BandAgree W t u)
    (hshield : cell (t + W) 0 = true ∨ cell (t + W) 1 = cell (u + W) 1) :
    BandAgree (W + 1) t u ∧
    sub25HorizonGap (W + 1) u < sub25HorizonGap W u ∧
    sub25HorizonGap (W + 1) u + 1 = sub25HorizonGap W u := by
  have hu : T ≤ u := by omega
  have hbandSucc :=
    bandAgree_succ_of_center_true_or_col_plus_one_eq_under_hcenter hcenter ht hu hphase hband hshield
  have hlt := bandAgree_imp_add_twenty_five_lt htu hu54 hbandSucc
  unfold sub25HorizonGap
  exact ⟨hbandSucc, by omega, by omega⟩

/-- **Section 3 Proof-Mined Theorem 35bf (`0 sorry`, Constructive, `0 Classical.choice`) — Multi-Step Fixed-Pair Width Extension & Horizon-Gap Reduction Under `hcenter`**:
    By induction on `m`, if `BandAgree W t u` holds for a phase-aligned pair `T ≤ t, u` (`t % P = u % P`)
    and `cell (t + (W + j)) 0 = true ∨ cell (t + (W + j)) 1 = cell (u + (W + j)) 1` holds for all `j < m`,
    then `BandAgree (W + m) t u` holds at the fixed pair `(t, u)`, reducing `sub25HorizonGap` to
    `sub25HorizonGap (W + m) u = sub25HorizonGap W u - m`. -/
theorem bandAgree_steps_of_center_true_or_col_plus_one_eq_under_hcenter {T P t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P) :
    ∀ (m W : Nat),
      BandAgree W t u →
      (∀ j : Nat, j < m → cell (t + (W + j)) 0 = true ∨ cell (t + (W + j)) 1 = cell (u + (W + j)) 1) →
      BandAgree (W + m) t u ∧ sub25HorizonGap (W + m) u = sub25HorizonGap W u - m
  | 0, W, hband, _hshield => by
      unfold sub25HorizonGap
      exact ⟨by simpa using hband, by omega⟩
  | m + 1, W, hband, hshield => by
      have h0 : cell (t + W) 0 = true ∨ cell (t + W) 1 = cell (u + W) 1 := by
        simpa using hshield 0 (by omega)
      have hband1 : BandAgree (W + 1) t u :=
        bandAgree_succ_of_center_true_or_col_plus_one_eq_under_hcenter hcenter ht hu hphase hband h0
      have ih := bandAgree_steps_of_center_true_or_col_plus_one_eq_under_hcenter
        hcenter ht hu hphase m (W + 1) hband1
        (fun j hj => by
          have h := hshield (j + 1) (by omega)
          have hid : W + (j + 1) = (W + 1) + j := by omega
          rw [hid] at h
          exact h)
      have hidW : (W + 1) + m = W + (m + 1) := by omega
      rw [hidW] at ih
      refine ⟨ih.1, ?_⟩
      unfold sub25HorizonGap at ih ⊢
      omega

/-- **Section 3 Proof-Mined Theorem 35bg (`0 sorry`, Constructive, `0 Classical.choice`) — Constructive Minimal-Depth `BandCollision` & Center-Boundary Reflection Under `hcenter` (`MSG-157` §3.2)**:
    For EVERY phase-aligned pair `T ≤ t < u` with `54 ≤ u` and `t % P = u % P` under `hcenter`:
    starting from `BandAgree 0 t u` (which holds unconditionally), there exists a constructive
    minimal collision depth `d < u - 25` (`d + 25 < u`) where:
    1. `BandCollision T P d t u` holds,
    2. `SameWindow (fun s => cell s (-1)) d t u` holds,
    3. `cell (t + d) (-1) ≠ cell (u + d) (-1)` (first column-`-1` discrepancy),
    4. `cell (t + d) 0 = false ∧ cell (u + d) 0 = false` (center cell is forced to `false`), and
    5. `cell (t + d) 1 ≠ cell (u + d) 1` (discrepancy transfers to column `+1` at step `t + d` vs `u + d`)! -/
theorem minimal_bandCollision_and_col_minus_one_discrepancy_under_hcenter {T P t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t < u) (hu54 : 54 ≤ u) (hphase : t % P = u % P) :
    ∃ d : Nat,
      d + 25 < u ∧
      BandCollision T P d t u ∧
      SameWindow (fun s => cell s (-1)) d t u ∧
      cell (t + d) (-1) ≠ cell (u + d) (-1) ∧
      (cell (t + d) 0 = false ∧ cell (u + d) 0 = false) ∧
      cell (t + d) 1 ≠ cell (u + d) 1 := by
  have hband0 : BandAgree 0 t u := fun i hi => by omega
  obtain ⟨d, _h0d, hd25, hcol⟩ :=
    universal_sharpened_subcone_bandCollision_sub_twenty_five_of_ge_fifty_four
      ht htu hu54 hphase hband0
  have hrefl := bandCollision_forces_center_false_and_col_plus_one_discrepancy hcenter hcol
  exact ⟨d, hd25, hcol, hrefl.1, hrefl.2.1, hrefl.2.2.1, hrefl.2.2.2.1⟩

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1j. Compensating-Discrepancy Control via Right-to-Left Transfer Across `hcenter`
--      & Global Ceiling-Referenced Progress Across Refinement Branches
--      (`0 sorryAx`, `0 Classical.choice`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Spatial agreement of width `W` on the **right** half-plane (`columns +1, +2, ..., +W`)
    between rows `t` and `u`. -/
def RightBandAgree (W t u : Nat) : Prop :=
  ∀ d : Nat, d < W → cell t ((d + 1 : Nat) : Int) = cell u ((d + 1 : Nat) : Int)

/-- **Section 3 Proof-Mined Theorem 35bh (`0 sorry`, Constructive, `0 Classical.choice`) — Right-Half-Plane Cone Shrinkage & Column-`+1` Window Agreement Under `hcenter`**:
    Because the center column `x = 0` separates `x ≥ 1` from `x ≤ -1` in the radius-1 Rule 30
    stencil, under `hcenter` (`∀ step, T ≤ step → cell (step + P) 0 = cell step 0`) at phase-aligned
    times `T ≤ t, u` (`t % P = u % P`):
    1. (`rightBandAgree_succ_shrink_step`): `RightBandAgree (W + 1) t u` and `cell t 0 = cell u 0`
       imply `RightBandAgree W (t + 1) (u + 1)`.
    2. (`rightBandAgree_cone_shrink_phase_aligned`): `RightBandAgree (W + k) t u` implies
       `RightBandAgree W (t + k) (u + k)` for all `k, W : Nat`.
    3. (`rightBandAgree_implies_col_plus_one_sameWindow`): `RightBandAgree W t u` forces
       `SameWindow (fun s => cell s 1) W t u` (`∀ k < W, cell (t + k) 1 = cell (u + k) 1`),
       eliminating the compensating discrepancy `cell (t + k) 1 ≠ cell (u + k) 1` across `[0, W)`! -/
theorem rightBandAgree_succ_shrink_step {W t u : Nat}
    (hrightBand : RightBandAgree (W + 1) t u)
    (hcenter0 : cell t 0 = cell u 0) :
    RightBandAgree W (t + 1) (u + 1) := by
  intro d hd
  have hleft : cell t (((d + 1 : Nat) : Int) - 1) =
      cell u (((d + 1 : Nat) : Int) - 1) := by
    cases d with
    | zero => exact hcenter0
    | succ d' =>
        have hidx : (((d' + 1 + 1 : Nat) : Int) - 1) = ((d' + 1 : Nat) : Int) := by omega
        rw [hidx]
        exact hrightBand d' (by omega)
  have hmid : cell t ((d + 1 : Nat) : Int) = cell u ((d + 1 : Nat) : Int) :=
    hrightBand d (by omega)
  have hright : cell t (((d + 1 : Nat) : Int) + 1) =
      cell u (((d + 1 : Nat) : Int) + 1) := by
    have hidx : (((d + 1 : Nat) : Int) + 1) = ((d + 2 : Nat) : Int) := by omega
    rw [hidx]
    exact hrightBand (d + 1) (by omega)
  change rule (cell t (((d + 1 : Nat) : Int) - 1))
      (cell t ((d + 1 : Nat) : Int)) (cell t (((d + 1 : Nat) : Int) + 1)) =
    rule (cell u (((d + 1 : Nat) : Int) - 1))
      (cell u ((d + 1 : Nat) : Int)) (cell u (((d + 1 : Nat) : Int) + 1))
  rw [hleft, hmid, hright]

theorem rightBandAgree_cone_shrink_phase_aligned {T P t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P) :
    ∀ (k W : Nat),
      RightBandAgree (W + k) t u →
      RightBandAgree W (t + k) (u + k)
  | 0, _W, hrightBand => by simpa using hrightBand
  | k + 1, W, hrightBand => by
      have hprev := rightBandAgree_cone_shrink_phase_aligned hcenter ht hu hphase k (W + 1)
        (fun d hd => hrightBand d (by omega))
      have hc := periodic_center_eq_of_phase_aligned hcenter ht hu hphase k
      have hstep := rightBandAgree_succ_shrink_step hprev hc
      simpa only [Nat.add_assoc] using hstep

theorem rightBandAgree_implies_col_plus_one_sameWindow {T P W t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P)
    (hrightBand : RightBandAgree W t u) :
    SameWindow (fun s => cell s 1) W t u := by
  intro k hk
  have hshrink := rightBandAgree_cone_shrink_phase_aligned hcenter ht hu hphase k (W - k)
    (fun d hd => hrightBand d (by omega))
  exact hshrink 0 (by omega)

/-- **Section 3 Proof-Mined Theorem 35bi (`0 sorry`, Constructive, `0 Classical.choice`) — Global Right-to-Left Transfer Across `hcenter`: `RightBandAgree W t u` Blocks Compensating Discrepancies and Forces `BandAgree W t u`**:
    Despite Rule 30's one-way left-bijective asymmetry, under `hcenter` at phase-aligned times
    `T ≤ t, u` (`t % P = u % P`), spatial agreement `RightBandAgree W t u` on the **right** band
    (`+1 .. +W`) forces `cell (t + j) 1 = cell (u + j) 1` for all `j < W`, which completely blocks
    the compensating-discrepancy case in `bandAgree_steps_of_center_true_or_col_plus_one_eq_under_hcenter`
    and forces **both** `BandAgree W t u` on the **left** band (`-1 .. -W`) and
    `SameWindow (fun s => cell s (-1)) W t u`! -/
theorem rightBandAgree_blocks_compensating_discrepancy_and_forces_left_bandAgree {T P W t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hphase : t % P = u % P)
    (hrightBand : RightBandAgree W t u) :
    BandAgree W t u ∧ SameWindow (fun s => cell s (-1)) W t u := by
  have hwin1 : SameWindow (fun s => cell s 1) W t u :=
    rightBandAgree_implies_col_plus_one_sameWindow hcenter ht hu hphase hrightBand
  have hband0 : BandAgree 0 t u := fun _ hd => by omega
  have hsteps := (bandAgree_steps_of_center_true_or_col_plus_one_eq_under_hcenter
    hcenter ht hu hphase W 0 hband0
    (fun j hj => Or.inr (by simpa using hwin1 j hj))).1
  have hbandW : BandAgree W t u := by simpa using hsteps
  have hwinLeft : SameWindow (fun s => cell s (-1)) W t u :=
    (bandAgree_iff_col_minus_one_sameWindow hcenter ht hu hphase W).mp hbandW
  exact ⟨hbandW, hwinLeft⟩

/-- **Section 3 Proof-Mined Theorem 35bj (`0 sorry`, Constructive, `0 Classical.choice`) — Universal `(u - 25)` Right-Band Non-Agreement & Horizon Bound Under `hcenter`**:
    Transfers the universal `(u - 25)` left-subcone impossibility theorem across the periodic center
    into the right half-plane: under `hcenter`, for EVERY phase-aligned pair `T ≤ t < u` with
    `54 ≤ u` (`t % P = u % P`):
    1. `RightBandAgree W t u` forces `W + 25 < u` (`0 < sub25HorizonGap W u`), and
    2. `¬ RightBandAgree (u - 25) t u` holds unconditionally! -/
theorem rightBandAgree_imp_add_twenty_five_lt_under_hcenter {T P W t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t < u) (hu54 : 54 ≤ u) (hphase : t % P = u % P)
    (hrightBand : RightBandAgree W t u) :
    W + 25 < u ∧ 0 < sub25HorizonGap W u := by
  have hu : T ≤ u := by omega
  have hband : BandAgree W t u :=
    (rightBandAgree_blocks_compensating_discrepancy_and_forces_left_bandAgree
      hcenter ht hu hphase hrightBand).1
  have hlt := bandAgree_imp_add_twenty_five_lt htu hu54 hband
  unfold sub25HorizonGap
  exact ⟨hlt, by omega⟩

theorem universal_not_rightBandAgree_sub_twenty_five_under_hcenter {T P t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (htu : t < u) (hu54 : 54 ≤ u) (hphase : t % P = u % P) :
    ¬ RightBandAgree (u - 25) t u := by
  intro hrightBand
  have hlt := (rightBandAgree_imp_add_twenty_five_lt_under_hcenter
    hcenter ht htu hu54 hphase hrightBand).1
  omega

/-- **Section 3 Proof-Mined Theorem 35bk (`0 sorry`, Constructive, `0 Classical.choice`) — Compensating-Discrepancy Origin Theorem (`r_min ≤ d_min < u - 25`)**:
    Proves constructively (`0 Classical.choice`) that whenever `BandCollision T P d t u` occurs at
    left depth `d` under `hcenter`, its compensating discrepancy `cell (t + d) 1 ≠ cell (u + d) 1`
    must originate from a minimal right-band spatial discrepancy at depth `r ≤ d`
    (`RightBandAgree r t u ∧ BandAgree r t u ∧ cell t (r + 1) ≠ cell u (r + 1)`).
    Consequently, for every phase-aligned pair `T ≤ t < u` (`54 ≤ u`), the first right-half-plane
    discrepancy `r` occurs at depth `r ≤ d < u - 25` — at least as close to the center column as
    the first left-half-plane collision `d`! -/
theorem rightBandAgree_or_exists_minimal_discrepancy (t u : Nat) :
    ∀ (W : Nat), RightBandAgree W t u ∨
      (∃ r : Nat, r < W ∧ RightBandAgree r t u ∧
        cell t ((r + 1 : Nat) : Int) ≠ cell u ((r + 1 : Nat) : Int))
  | 0 => Or.inl (fun _ hd => by omega)
  | W + 1 => by
      rcases rightBandAgree_or_exists_minimal_discrepancy t u W with hW | ⟨r, hrW, hright, hne⟩
      · by_cases heq : cell t ((W + 1 : Nat) : Int) = cell u ((W + 1 : Nat) : Int)
        · left
          intro d hd
          by_cases hdW : d < W
          · exact hW d hdW
          · have hdEq : d = W := by omega
            subst hdEq
            exact heq
        · exact Or.inr ⟨W, by omega, hW, heq⟩
      · exact Or.inr ⟨r, by omega, hright, hne⟩

theorem compensating_discrepancy_forces_earlier_right_band_discrepancy {T P d t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hcol : BandCollision T P d t u) :
    ∃ r : Nat,
      r ≤ d ∧
      RightBandAgree r t u ∧
      BandAgree r t u ∧
      cell t ((r + 1 : Nat) : Int) ≠ cell u ((r + 1 : Nat) : Int) := by
  rcases hcol with ⟨ht, hu, hphase, _hband_d, hne_d⟩
  rcases rightBandAgree_or_exists_minimal_discrepancy t u (d + 1) with
    hright_all | ⟨r, hrd, hright_r, hne_r⟩
  · exfalso
    have hband_succ : BandAgree (d + 1) t u :=
      (rightBandAgree_blocks_compensating_discrepancy_and_forces_left_bandAgree
        hcenter ht hu hphase hright_all).1
    exact hne_d (hband_succ d (by omega))
  · have hband_r : BandAgree r t u :=
      (rightBandAgree_blocks_compensating_discrepancy_and_forces_left_bandAgree
        hcenter ht hu hphase hright_r).1
    exact ⟨r, by omega, hright_r, hband_r, hne_r⟩

/-- **Section 3 Proof-Mined Theorem 35bl (`0 sorry`, Constructive, `0 Classical.choice`) — Global Ceiling-Referenced Gap Descent Across All Three Refinement Branches**:
    Proves that for any three phase-aligned times `T ≤ t1 < t2 < t3` (`54 ≤ t3`, `t1 % P = t2 % P`,
    `t1 % P = t3 % P`) agreeing on `BandAgree W`, the refined witness `(t', u')` at width `W + 1`
    satisfies **strict global descent of the ceiling-referenced horizon gap `sub25HorizonGap W t3`
    across ALL THREE branches**:
    - `sub25HorizonGap (W + 1) u' < sub25HorizonGap W t3`, and
    - `sub25HorizonGap (W + 1) u' + 1 ≤ sub25HorizonGap W t3`,
    while in Branch 3 (where both `(t1, t2)` and `(t1, t3)` experience compensating collisions at
    width `W`, yielding `(t', u') = (t2, t3)`), the pair span `u' - t'` also strictly decreases by
    `t2 - t1` (`(u' - t') + (t2 - t1) = t3 - t1`). -/
theorem three_way_refinement_global_ceiling_gap_strict_descent {T P W t1 t2 t3 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht1 : T ≤ t1) (h12 : t1 < t2) (h23 : t2 < t3) (ht3_54 : 54 ≤ t3)
    (hphase12 : t1 % P = t2 % P) (hphase13 : t1 % P = t3 % P)
    (hband12 : BandAgree W t1 t2) (hband13 : BandAgree W t1 t3) :
    ∃ t' u' : Nat,
      t1 ≤ t' ∧ t' < u' ∧ u' ≤ t3 ∧ t' % P = u' % P ∧
      BandAgree (W + 1) t' u' ∧
      SameWindow (fun s => cell s (-1)) (W + 1) t' u' ∧
      sub25HorizonGap (W + 1) u' < sub25HorizonGap W t3 ∧
      sub25HorizonGap (W + 1) u' + 1 ≤ sub25HorizonGap W t3 ∧
      (u' < t3 ∨ (u' = t3 ∧ (u' - t') + (t' - t1) = t3 - t1)) := by
  obtain ⟨t', u', ht1', htu', hu3', hphase', hband', hwin'⟩ :=
    three_way_bandAgree_refines_to_succ_width_and_window
      hcenter ht1 h12 h23 hphase12 hphase13 hband12 hband13
  have hlt_t3 : W + 25 < t3 :=
    bandAgree_imp_add_twenty_five_lt (by omega) ht3_54 hband13
  have hgap_lt : sub25HorizonGap (W + 1) u' < sub25HorizonGap W t3 := by
    unfold sub25HorizonGap
    omega
  have hgap_le : sub25HorizonGap (W + 1) u' + 1 ≤ sub25HorizonGap W t3 := by
    unfold sub25HorizonGap
    omega
  refine ⟨t', u', ht1', htu', hu3', hphase', hband', hwin', hgap_lt, hgap_le, ?_⟩
  by_cases hu_eq : u' = t3
  · exact Or.inr ⟨hu_eq, by omega⟩
  · exact Or.inl (by omega)

/-- Spatial boundary bit at column `-(W + 1)` used to partition a pool of times at width `W`. -/
def poolBit (W t : Nat) : Bool :=
  cell t (-((W + 1 : Nat) : Int))

/-- Computable majority-branch pool refinement step at spatial column `-(W + 1)`:
    partitions a pool `L : List Nat` of phase-aligned times into `L_true` and `L_false` by
    `poolBit W t = cell t (-(W + 1))` and selects the larger subpool. -/
def refinePoolStep (W : Nat) (L : List Nat) : List Nat :=
  match decide ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length) with
  | true => L.filter (poolBit W)
  | false => L.filter (fun t => !(poolBit W t))

/-- Iterated `m`-step computable pool refinement starting at width `W`. -/
def refinePoolSteps : Nat → Nat → List Nat → List Nat
  | _W, 0, L => L
  | W, m + 1, L => refinePoolSteps (W + 1) m (refinePoolStep W L)

/-- **Section 3 Proof-Mined Lemma 35bm (`0 sorry`, Constructive, `0 Classical.choice`) — Exact Pool Partition Conservation & Single-Step Global Refinement Invariants**:
    For any `W : Nat` and `L : List Nat`:
    1. (`filter_bool_length_sum`): `(L.filter p).length + (L.filter (fun x => !(p x))).length = L.length`.
    2. (`refinePoolStep_invariants`):
       - `L.length ≤ 2 * (refinePoolStep W L).length` (so `2 * k + 1 ≤ L.length → k + 1 ≤ (refinePoolStep W L).length`),
       - Every `t ∈ refinePoolStep W L` satisfies `t ∈ L` (preserving any upper ceiling `t ≤ U`), and
       - If all `t, u ∈ L` satisfy `BandAgree W t u`, then all `t, u ∈ refinePoolStep W L` satisfy
         **`BandAgree (W + 1) t u`**! -/
theorem filter_bool_length_sum (p : Nat → Bool) :
    ∀ (L : List Nat),
      (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length
  | [] => rfl
  | a :: L => by
      have ih := filter_bool_length_sum p L
      cases hp : p a <;> simp [List.filter, hp] <;> omega

theorem refinePoolStep_invariants (W : Nat) (L : List Nat) :
    L.length ≤ 2 * (refinePoolStep W L).length ∧
    (∀ t : Nat, t ∈ refinePoolStep W L → t ∈ L) ∧
    ((∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u) →
      ∀ t u : Nat, t ∈ refinePoolStep W L → u ∈ refinePoolStep W L → BandAgree (W + 1) t u) := by
  have hsum := filter_bool_length_sum (poolBit W) L
  unfold refinePoolStep
  cases hcmp : decide ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length)
  · have hgt : ¬ ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length) :=
      of_decide_eq_false hcmp
    dsimp
    refine ⟨by omega, ?_, ?_⟩
    · intro t ht
      exact (List.mem_filter.mp ht).1
    · intro hbandW t u ht hu d hd
      have ht_mem := (List.mem_filter.mp ht).1
      have hu_mem := (List.mem_filter.mp hu).1
      have ht_val := (List.mem_filter.mp ht).2
      have hu_val := (List.mem_filter.mp hu).2
      by_cases hdW : d < W
      · exact hbandW t u ht_mem hu_mem d hdW
      · have hdEq : d = W := by omega
        rw [hdEq]
        change poolBit W t = poolBit W u
        revert ht_val hu_val
        cases poolBit W t <;> cases poolBit W u <;> decide
  · have hle : (L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length :=
      of_decide_eq_true hcmp
    dsimp
    refine ⟨by omega, ?_, ?_⟩
    · intro t ht
      exact (List.mem_filter.mp ht).1
    · intro hbandW t u ht hu d hd
      have ht_mem := (List.mem_filter.mp ht).1
      have hu_mem := (List.mem_filter.mp hu).1
      have ht_val := (List.mem_filter.mp ht).2
      have hu_val := (List.mem_filter.mp hu).2
      by_cases hdW : d < W
      · exact hbandW t u ht_mem hu_mem d hdW
      · have hdEq : d = W := by omega
        rw [hdEq]
        change poolBit W t = poolBit W u
        rw [ht_val, hu_val]

/-- **Section 3 Proof-Mined Theorem 35bn (`0 sorry`, Constructive, `0 Classical.choice`) — Multi-Step Global Refinement Progress Across All Branches Under a Fixed Ceiling `U`**:
    For EVERY `m : Nat`, `W : Nat`, and pool `L : List Nat` of phase-aligned times in `[T, U]`
    pairwise agreeing on `BandAgree W`:
    1. Every `t ∈ refinePoolSteps W m L` satisfies `t ∈ L` (so `T ≤ t ≤ U`, **never increasing the ceiling `U` across any branch**),
    2. Every pair `t, u ∈ refinePoolSteps W m L` satisfies **`BandAgree (W + m) t u`**,
    3. For every `u ∈ refinePoolSteps W m L` (with `u ≤ U`), the horizon gap satisfies the
       **uniform `m`-step global reduction**:
       `sub25HorizonGap (W + m) u ≤ sub25HorizonGap W U - m`, and
    4. `L.length ≤ 2 ^ m * (refinePoolSteps W m L).length` (so `2 ^ m + 1 ≤ L.length → 2 ≤ (refinePoolSteps W m L).length`). -/
theorem refinePoolSteps_global_horizon_gap_descent :
    ∀ (m W : Nat) (L : List Nat),
      L.length ≤ 2 ^ m * (refinePoolSteps W m L).length ∧
      (∀ t : Nat, t ∈ refinePoolSteps W m L → t ∈ L) ∧
      ((∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u) →
        ∀ t u : Nat, t ∈ refinePoolSteps W m L → u ∈ refinePoolSteps W m L → BandAgree (W + m) t u) ∧
      (∀ U u : Nat, u ∈ refinePoolSteps W m L → u ≤ U →
        sub25HorizonGap (W + m) u ≤ sub25HorizonGap W U - m)
  | 0, W, L => by
      refine ⟨by simp [refinePoolSteps], fun t ht => ht, ?_, ?_⟩
      · intro hband t u ht hu
        simpa using hband t u ht hu
      · intro U u _hu huU
        unfold sub25HorizonGap
        omega
  | m + 1, W, L => by
      have hstep := refinePoolStep_invariants W L
      have ih := refinePoolSteps_global_horizon_gap_descent m (W + 1) (refinePoolStep W L)
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hmul : 2 * (refinePoolStep W L).length ≤ 2 * (2 ^ m * (refinePoolSteps (W + 1) m (refinePoolStep W L)).length) :=
          Nat.mul_le_mul_left 2 ih.1
        have hpow : 2 ^ (m + 1) * (refinePoolSteps (W + 1) m (refinePoolStep W L)).length =
            2 * (2 ^ m * (refinePoolSteps (W + 1) m (refinePoolStep W L)).length) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
        dsimp [refinePoolSteps]
        omega
      · intro t ht
        exact hstep.2.1 t (ih.2.1 t ht)
      · intro hbandW t u ht hu
        have hband1 := hstep.2.2 hbandW
        have hband_m := ih.2.2.1 hband1 t u ht hu
        have hid : (W + 1) + m = W + (m + 1) := by omega
        rw [hid] at hband_m
        exact hband_m
      · intro U u _hu huU
        unfold sub25HorizonGap
        omega

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1k. Exact Bidirectional Compensating-Discrepancy Characterization,
--      Left-to-Right Transfer at `false` Center, and Center-Aware Adaptive
--      Pool Refinement (`Theorems 35bo–35bs`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Reflexivity of `BandAgree W t t`. -/
theorem bandAgree_refl (W t : Nat) : BandAgree W t t :=
  fun _d _hd => rfl

/-- Symmetry of `BandAgree W t u`. -/
theorem bandAgree_symm {W t u : Nat} (h : BandAgree W t u) : BandAgree W u t :=
  fun d hd => (h d hd).symm

/-- Vacuum base agreement at width `0`: `BandAgree 0 t u` holds for all `t, u : Nat`. -/
theorem bandAgree_zero (t u : Nat) : BandAgree 0 t u :=
  fun _d hd => False.elim (Nat.not_lt_zero _ hd)

/-- **Section 3 Proof-Mined Theorem 35bo (`0 sorry`, Constructive, `0 Classical.choice`) — Exact Bidirectional Characterization of Width-Step Continuation vs. Compensating Discrepancy & Left-to-Right Transfer at `false` Center**:
    Under `hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0`, `T ≤ t, u`, `t % P = u % P`:
    1. (`bandAgree_succ_iff_center_true_or_col_plus_one_eq_under_hcenter`):
       Given `BandAgree d t u`, width-`(d + 1)` continuation holds **if and only if** either the
       center cell at step `t + d` is `true` or the right-neighbor column `x = +1` agrees at step `d`:
       `BandAgree (d + 1) t u ↔ (cell (t + d) 0 = true ∨ cell (t + d) 1 = cell (u + d) 1)`.
    2. (`bandCollision_iff_center_false_and_col_plus_one_discrepancy_under_hcenter`):
       `BandCollision T P d t u` holds **if and only if** `BandAgree d t u` holds,
       `cell (t + d) 0 = false`, and `cell (t + d) 1 ≠ cell (u + d) 1`.
    3. (`bandAgree_forces_col_plus_one_eq_at_center_false`):
       **Left-to-Right Transfer at `false` Center**: If `BandAgree W t u` holds on the left half-plane,
       then at **every** depth `d < W` where `cell (t + d) 0 = false`, the right-neighbor column `x = +1`
       must also agree (`cell (t + d) 1 = cell (u + d) 1`). Any right-neighbor discrepancy inside `[0, W)`
       is strictly confined to `true`-center steps (`cell (t + d) 0 = true`). -/
theorem bandAgree_succ_iff_center_true_or_col_plus_one_eq_under_hcenter {T P d t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hmod : t % P = u % P)
    (hagree : BandAgree d t u) :
    BandAgree (d + 1) t u ↔ (cell (t + d) 0 = true ∨ cell (t + d) 1 = cell (u + d) 1) := by
  refine ⟨?_, bandAgree_succ_of_center_true_or_col_plus_one_eq_under_hcenter hcenter ht hu hmod hagree⟩
  intro hsucc
  cases hc : cell (t + d) 0
  · right
    have hcont := phase_aligned_window_continuation_iff_outer_inflow
      hcenter ht hu hmod hagree
    have hm1 : cell (t + d) (-1) = cell (u + d) (-1) :=
      hcont.2.mpr (hsucc d (Nat.lt_succ_self d))
    have hc0 : cell (t + d) 0 = cell (u + d) 0 :=
      periodic_center_eq_of_phase_aligned hcenter ht hu hmod d
    have hc1 : cell (t + d + 1) 0 = cell (u + d + 1) 0 := by
      have h := periodic_center_eq_of_phase_aligned hcenter ht hu hmod (d + 1)
      simpa only [Nat.add_assoc] using h
    have hstep_t : cell (t + d + 1) 0 = rule (cell (t + d) (-1)) (cell (t + d) 0) (cell (t + d) 1) :=
      cell_succ_zero_eq_rule (t + d)
    have hstep_u : cell (u + d + 1) 0 = rule (cell (u + d) (-1)) (cell (u + d) 0) (cell (u + d) 1) :=
      cell_succ_zero_eq_rule (u + d)
    have hrule_eq :
        rule (cell (t + d) (-1)) (cell (t + d) 0) (cell (t + d) 1) =
        rule (cell (u + d) (-1)) (cell (u + d) 0) (cell (u + d) 1) := by
      rw [← hstep_t, ← hstep_u, hc1]
    revert hm1 hc hc0 hrule_eq
    cases cell (t + d) (-1) <;> cases cell (u + d) (-1) <;>
      cases cell (t + d) 0 <;> cases cell (u + d) 0 <;>
      cases cell (t + d) 1 <;> cases cell (u + d) 1 <;> decide
  · exact Or.inl rfl

theorem bandCollision_iff_center_false_and_col_plus_one_discrepancy_under_hcenter {T P d t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hmod : t % P = u % P) :
    BandCollision T P d t u ↔
      (BandAgree d t u ∧ cell (t + d) 0 = false ∧ cell (t + d) 1 ≠ cell (u + d) 1) := by
  refine ⟨?_, ?_⟩
  · intro hcoll
    have hprops := bandCollision_forces_center_false_and_col_plus_one_discrepancy hcenter hcoll
    exact ⟨hcoll.2.2.2.1, hprops.2.2.1.1, hprops.2.2.2.1⟩
  · rintro ⟨hagree, hfalse, hne1⟩
    refine ⟨ht, hu, hmod, hagree, ?_⟩
    intro hedge
    have hsucc : BandAgree (d + 1) t u := by
      intro j hj
      by_cases hjd : j < d
      · exact hagree j hjd
      · have hjeq : j = d := by omega
        rw [hjeq]
        exact hedge
    have hor := (bandAgree_succ_iff_center_true_or_col_plus_one_eq_under_hcenter
      hcenter ht hu hmod hagree).mp hsucc
    rcases hor with htrue | heq1
    · rw [hfalse] at htrue
      exact Bool.noConfusion htrue
    · exact hne1 heq1

theorem bandAgree_forces_col_plus_one_eq_at_center_false {T P W d t u : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht : T ≤ t) (hu : T ≤ u) (hmod : t % P = u % P)
    (hband : BandAgree W t u) (hd : d < W)
    (hfalse : cell (t + d) 0 = false) :
    cell (t + d) 1 = cell (u + d) 1 := by
  have hagree_d : BandAgree d t u := fun j hj => hband j (by omega)
  have hagree_succ : BandAgree (d + 1) t u := fun j hj => hband j (by omega)
  have hor := (bandAgree_succ_iff_center_true_or_col_plus_one_eq_under_hcenter
    hcenter ht hu hmod hagree_d).mp hagree_succ
  rcases hor with htrue | heq1
  · rw [hfalse] at htrue
    exact False.elim (Bool.noConfusion htrue)
  · exact heq1

/-- **Section 3 Proof-Mined Theorem 35bp (`0 sorry`, Constructive, `0 Classical.choice`) — Three-Way Refinement Simultaneously Eliminates Left and Right Compensating Discrepancies at `false` Center**:
    For any three phase-aligned times `T ≤ t1 < t2 < t3` (`54 ≤ t3`, `t1 % P = t2 % P`, `t1 % P = t3 % P`)
    satisfying `BandAgree W t1 t2` and `BandAgree W t1 t3`:
    The refined pair `(t', u')` at width `W + 1` not only satisfies `BandAgree (W + 1) t' u'`,
    `SameWindow (fun s => cell s (-1)) (W + 1) t' u'`, and `sub25HorizonGap (W + 1) u' < sub25HorizonGap W t3`,
    but **also** satisfies `cell (t' + d) 0 = false → cell (t' + d) 1 = cell (u' + d) 1` for **all `d ≤ W`**
    (in particular, at the collision depth `d = W`, any compensating right-neighbor discrepancy
    `cell (t + W) 1 ≠ cell (u + W) 1` at a `false` center is simultaneously eliminated for `(t', u')`). -/
theorem three_way_refinement_eliminates_compensating_discrepancy_at_false_center {T P W t1 t2 t3 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht1 : T ≤ t1) (h12 : t1 < t2) (h23 : t2 < t3) (ht3_54 : 54 ≤ t3)
    (hphase12 : t1 % P = t2 % P) (hphase13 : t1 % P = t3 % P)
    (hband12 : BandAgree W t1 t2) (hband13 : BandAgree W t1 t3) :
    ∃ t' u' : Nat,
      t1 ≤ t' ∧ t' < u' ∧ u' ≤ t3 ∧ t' % P = u' % P ∧
      BandAgree (W + 1) t' u' ∧
      SameWindow (fun s => cell s (-1)) (W + 1) t' u' ∧
      sub25HorizonGap (W + 1) u' < sub25HorizonGap W t3 ∧
      (∀ d : Nat, d ≤ W → cell (t' + d) 0 = false → cell (t' + d) 1 = cell (u' + d) 1) := by
  obtain ⟨t', u', ht1', htu', hu3', hphase', hband', hwin', hgap_lt, _hgap_le, _hbranch⟩ :=
    three_way_refinement_global_ceiling_gap_strict_descent
      hcenter ht1 h12 h23 ht3_54 hphase12 hphase13 hband12 hband13
  refine ⟨t', u', ht1', htu', hu3', hphase', hband', hwin', hgap_lt, ?_⟩
  intro d hd hfalse
  exact bandAgree_forces_col_plus_one_eq_at_center_false
    hcenter (by omega) (by omega) hphase' hband' (by omega) hfalse

/-- Center-aware adaptive pool refinement step:
    - When `cell (t0 + W) 0 = true`, `BandCollision` at depth `W` is impossible for any phase-aligned
      pair agreeing on `BandAgree W`, so the entire pool `L` advances to `BandAgree (W + 1)` **without
      splitting or losing any elements** (`adaptiveRefinePoolStep t0 W L = L`).
    - When `cell (t0 + W) 0 = false` (the compensating-discrepancy regime), `adaptiveRefinePoolStep`
      applies majority-bit partitioning `refinePoolStep W L`. -/
def adaptiveRefinePoolStep (t0 W : Nat) (L : List Nat) : List Nat :=
  match cell (t0 + W) 0 with
  | true => L
  | false => refinePoolStep W L

/-- Iterated `m`-step center-aware adaptive pool refinement starting at width `W`. -/
def adaptiveRefinePoolSteps : Nat → Nat → Nat → List Nat → List Nat
  | _t0, _W, 0, L => L
  | t0, W, m + 1, L =>
      adaptiveRefinePoolSteps t0 (W + 1) m (adaptiveRefinePoolStep t0 W L)

/-- Number of `false`-center steps (the only steps where a compensating discrepancy can occur and
    pool partitioning is triggered) in the window `[t0 + W, t0 + W + m)`. -/
def falseCenterCount : Nat → Nat → Nat → Nat
  | _t0, _W, 0 => 0
  | t0, W, m + 1 =>
      match cell (t0 + W) 0 with
      | true => falseCenterCount t0 (W + 1) m
      | false => falseCenterCount t0 (W + 1) m + 1

/-- Constructive strict ascending order predicate on `List Nat`. -/
def SortedLt : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y : Nat, y ∈ xs → x < y) ∧ SortedLt xs

/-- **Section 3 Proof-Mined Lemma 35bq (`0 sorry`, Constructive, `0 Classical.choice`) — Filter Preservation of `SortedLt` & Single-Step Adaptive Pool Refinement Invariants**:
    1. (`sortedLt_filter`): Filtering any `SortedLt` list preserves `SortedLt`.
    2. (`exists_lt_pair_of_sortedLt_of_two_le_length`): Any `SortedLt` list `L` with `2 ≤ L.length`
       contains an explicit strictly ordered pair `t < u`.
    3. (`adaptiveRefinePoolStep_invariants`): Under `hcenter`, if all `t ∈ L` satisfy `T ≤ t` and
       `t % P = t0 % P` (with `T ≤ t0`) and all `t, u ∈ L` satisfy `BandAgree W t u`, then
       `L' := adaptiveRefinePoolStep t0 W L` satisfies:
       - `L' = L` (zero shrinkage) when `cell (t0 + W) 0 = true`, and `L.length ≤ 2 * L'.length` when `cell (t0 + W) 0 = false`,
       - `∀ t ∈ L', t ∈ L`,
       - `SortedLt L → SortedLt L'`, and
       - `∀ t u ∈ L', BandAgree (W + 1) t u`! -/
theorem sortedLt_filter (p : Nat → Bool) :
    ∀ (L : List Nat), SortedLt L → SortedLt (L.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ => by
      cases hp : p x <;> simp [List.filter, hp]
      · exact sortedLt_filter p xs hxs
      · refine ⟨?_, sortedLt_filter p xs hxs⟩
        intro y hy
        exact hx y (List.mem_filter.mp hy).1

theorem exists_lt_pair_of_sortedLt_of_two_le_length :
    ∀ (L : List Nat), SortedLt L → 2 ≤ L.length →
      ∃ t u : Nat, t ∈ L ∧ u ∈ L ∧ t < u
  | [], _, hlen => by contradiction
  | [_], _, hlen => by contradiction
  | a :: b :: _xs, ⟨ha, _⟩, _hlen =>
      ⟨a, b, List.Mem.head _, List.Mem.tail a (List.Mem.head _), ha b (List.Mem.head _)⟩

theorem adaptiveRefinePoolStep_invariants {T P t0 W : Nat} {L : List Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht0 : T ≤ t0)
    (halign : ∀ t : Nat, t ∈ L → T ≤ t ∧ t % P = t0 % P) :
    (∀ t : Nat, t ∈ adaptiveRefinePoolStep t0 W L → t ∈ L) ∧
    (SortedLt L → SortedLt (adaptiveRefinePoolStep t0 W L)) ∧
    ((∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u) →
      ∀ t u : Nat, t ∈ adaptiveRefinePoolStep t0 W L → u ∈ adaptiveRefinePoolStep t0 W L →
        BandAgree (W + 1) t u) ∧
    (match cell (t0 + W) 0 with
     | true => adaptiveRefinePoolStep t0 W L = L
     | false => L.length ≤ 2 * (adaptiveRefinePoolStep t0 W L).length) := by
  unfold adaptiveRefinePoolStep
  cases hc : cell (t0 + W) 0
  · dsimp
    have hstep := refinePoolStep_invariants W L
    refine ⟨hstep.2.1, ?_, hstep.2.2, hstep.1⟩
    intro hsort
    unfold refinePoolStep
    cases decide ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length) <;>
      exact sortedLt_filter _ L hsort
  · dsimp
    refine ⟨fun t ht => ht, fun hsort => hsort, ?_, rfl⟩
    intro hbandW t u ht hu
    have ht_al := halign t ht
    have hu_al := halign u hu
    have hmod_tu : t % P = u % P := ht_al.2.trans hu_al.2.symm
    have hct : cell (t + W) 0 = true := by
      have hceq := periodic_center_eq_of_phase_aligned hcenter ht_al.1 ht0 ht_al.2 W
      exact hceq.trans hc
    exact bandAgree_succ_of_center_true_or_col_plus_one_eq_under_hcenter
      hcenter ht_al.1 hu_al.1 hmod_tu (hbandW t u ht hu) (Or.inl hct)

/-- **Section 3 Proof-Mined Theorem 35br (`0 sorry`, Constructive, `0 Classical.choice`) — Multi-Step Center-Aware Adaptive Pool Refinement & Global Progress Across All Branches**:
    Under `hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0` and `T ≤ t0`, for any `m, W : Nat` and
    phase-aligned pool `L : List Nat` (`∀ t ∈ L, T ≤ t ∧ t % P = t0 % P`):
    1. `falseCenterCount t0 W m ≤ m` (pool splitting occurs only at `false`-center steps),
    2. `L.length ≤ 2 ^ (falseCenterCount t0 W m) * (adaptiveRefinePoolSteps t0 W m L).length`,
    3. Every `t ∈ adaptiveRefinePoolSteps t0 W m L` satisfies `t ∈ L`,
    4. `SortedLt L → SortedLt (adaptiveRefinePoolSteps t0 W m L)`,
    5. Pairwise `BandAgree W` on `L` advances to pairwise **`BandAgree (W + m)`** on `adaptiveRefinePoolSteps t0 W m L`, and
    6. For every `u ∈ adaptiveRefinePoolSteps t0 W m L` with `u ≤ U`, the horizon gap satisfies the
       **full `m`-step global reduction**:
       `sub25HorizonGap (W + m) u ≤ sub25HorizonGap W U - m`. -/
theorem adaptiveRefinePoolSteps_global_progress_under_hcenter {T P t0 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) (ht0 : T ≤ t0) :
    ∀ (m W : Nat) (L : List Nat),
      (∀ t : Nat, t ∈ L → T ≤ t ∧ t % P = t0 % P) →
      falseCenterCount t0 W m ≤ m ∧
      L.length ≤ 2 ^ (falseCenterCount t0 W m) * (adaptiveRefinePoolSteps t0 W m L).length ∧
      (∀ t : Nat, t ∈ adaptiveRefinePoolSteps t0 W m L → t ∈ L) ∧
      (SortedLt L → SortedLt (adaptiveRefinePoolSteps t0 W m L)) ∧
      ((∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u) →
        ∀ t u : Nat, t ∈ adaptiveRefinePoolSteps t0 W m L → u ∈ adaptiveRefinePoolSteps t0 W m L →
          BandAgree (W + m) t u) ∧
      (∀ U u : Nat, u ∈ adaptiveRefinePoolSteps t0 W m L → u ≤ U →
        sub25HorizonGap (W + m) u ≤ sub25HorizonGap W U - m)
  | 0, W, L, _halign => by
      refine ⟨Nat.le_refl 0, by simp [ falseCenterCount, adaptiveRefinePoolSteps ],
              fun t ht => ht, fun hsort => hsort, ?_, ?_⟩
      · intro hband t u ht hu
        simpa using hband t u ht hu
      · intro U u _hu huU
        unfold sub25HorizonGap
        omega
  | m + 1, W, L, halign => by
      have hstep := adaptiveRefinePoolStep_invariants (W := W) hcenter ht0 halign
      have halign' : ∀ t : Nat, t ∈ adaptiveRefinePoolStep t0 W L → T ≤ t ∧ t % P = t0 % P :=
        fun t ht => halign t (hstep.1 t ht)
      have ih := adaptiveRefinePoolSteps_global_progress_under_hcenter
        hcenter ht0 m (W + 1) (adaptiveRefinePoolStep t0 W L) halign'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold falseCenterCount
        have ihm := ih.1
        cases cell (t0 + W) 0 <;> dsimp <;> omega
      · unfold falseCenterCount adaptiveRefinePoolSteps
        have hbound_step := hstep.2.2.2
        have ih_len := ih.2.1
        cases hc : cell (t0 + W) 0
        · rw [hc] at hbound_step
          dsimp at hbound_step ⊢
          have hmul : 2 * (adaptiveRefinePoolStep t0 W L).length ≤
              2 * (2 ^ falseCenterCount t0 (W + 1) m *
                (adaptiveRefinePoolSteps t0 (W + 1) m (adaptiveRefinePoolStep t0 W L)).length) :=
            Nat.mul_le_mul_left 2 ih_len
          have hpow : 2 ^ (falseCenterCount t0 (W + 1) m + 1) *
                (adaptiveRefinePoolSteps t0 (W + 1) m (adaptiveRefinePoolStep t0 W L)).length =
              2 * (2 ^ falseCenterCount t0 (W + 1) m *
                (adaptiveRefinePoolSteps t0 (W + 1) m (adaptiveRefinePoolStep t0 W L)).length) := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ falseCenterCount t0 (W + 1) m) 2, Nat.mul_assoc]
          omega
        · rw [hc] at hbound_step
          dsimp at hbound_step ⊢
          rw [hbound_step] at ih_len ⊢
          exact ih_len
      · intro t ht
        exact hstep.1 t (ih.2.2.1 t ht)
      · intro hsort
        exact ih.2.2.2.1 (hstep.2.1 hsort)
      · intro hbandW t u ht hu
        have hband1 := hstep.2.2.1 hbandW
        have hband_m := ih.2.2.2.2.1 hband1 t u ht hu
        have hid : (W + 1) + m = W + (m + 1) := by omega
        rw [hid] at hband_m
        exact hband_m
      · intro U u _hu huU
        unfold sub25HorizonGap
        omega

/-- **Section 3 Proof-Mined Theorem 35bs (`0 sorry`, Constructive, `0 Classical.choice`) — End-to-End Refutation of Center Periodicity from Any Sorted Pool Exceeding the `falseCenterCount` Horizon Bound**:
    If `hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0` holds (`54 ≤ T`, `T ≤ t0`, `T ≤ U`)
    and there exists a strictly sorted list `L : List Nat` (`SortedLt L`) of phase-aligned times in `[T, U]`
    whose length exceeds `2 ^ (falseCenterCount t0 0 (U - 25))`, then `adaptiveRefinePoolSteps t0 0 (U - 25) L`
    drives `sub25HorizonGap` to `0` (`W = U - 25`) with at least two surviving times `t < u ≤ U`
    satisfying `BandAgree (U - 25) t u`, **contradicting the Sub-25 sub-diagonal obstruction (`False`)**! -/
theorem adaptiveRefinePoolSteps_refutes_periodic_center_of_falseCenterCount_bound
    {T P t0 U : Nat} {L : List Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hT54 : 54 ≤ T) (ht0 : T ≤ t0)
    (hsort : SortedLt L)
    (halign : ∀ t : Nat, t ∈ L → T ≤ t ∧ t ≤ U ∧ t % P = t0 % P)
    (hlen : 2 ^ (falseCenterCount t0 0 (U - 25)) < L.length) :
    False := by
  have halign_weak : ∀ t : Nat, t ∈ L → T ≤ t ∧ t % P = t0 % P :=
    fun t ht => ⟨(halign t ht).1, (halign t ht).2.2⟩
  have hprog := adaptiveRefinePoolSteps_global_progress_under_hcenter
    hcenter ht0 (U - 25) 0 L halign_weak
  have hlen_bound := hprog.2.1
  have htwo : 2 ≤ (adaptiveRefinePoolSteps t0 0 (U - 25) L).length := by
    have hpos : 0 < 2 ^ (falseCenterCount t0 0 (U - 25)) := by
      have hge1 := two_pow_ge_add_one (falseCenterCount t0 0 (U - 25))
      omega
    cases hlen' : (adaptiveRefinePoolSteps t0 0 (U - 25) L).length with
    | zero =>
        rw [hlen', Nat.mul_zero] at hlen_bound
        omega
    | succ k =>
        cases k with
        | zero =>
            rw [hlen', Nat.mul_one] at hlen_bound
            omega
        | succ k' => omega
  have hsort' : SortedLt (adaptiveRefinePoolSteps t0 0 (U - 25) L) := hprog.2.2.2.1 hsort
  obtain ⟨t, u, ht_in, hu_in, htu⟩ :=
    exists_lt_pair_of_sortedLt_of_two_le_length
      (adaptiveRefinePoolSteps t0 0 (U - 25) L) hsort' htwo
  have ht_L := hprog.2.2.1 t ht_in
  have hu_L := hprog.2.2.1 u hu_in
  have ht_props := halign t ht_L
  have hu_props := halign u hu_L
  have hband0 : ∀ a b : Nat, a ∈ L → b ∈ L → BandAgree 0 a b :=
    fun a b _ha _hb => bandAgree_zero a b
  have hband_final := hprog.2.2.2.2.1 hband0 t u ht_in hu_in
  have hid : 0 + (U - 25) = U - 25 := Nat.zero_add (U - 25)
  rw [hid] at hband_final
  have hlt_u : (U - 25) + 25 < u :=
    bandAgree_imp_add_twenty_five_lt htu (by omega) hband_final
  omega

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1l. Single-Bit Right-Band Pool Refinement Forcing Two-Sided Agreement
--      and Strict Sub-Linearity of `falseCenterCount` (`Theorems 35bt–35bu`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Vacuum base agreement on the right half-plane at width `0`:
    `RightBandAgree 0 t u` holds for all `t, u : Nat`. -/
theorem rightBandAgree_zero (t u : Nat) : RightBandAgree 0 t u :=
  fun _d hd => False.elim (Nat.not_lt_zero _ hd)

/-- Spatial boundary bit on the right half-plane at column `+(W + 1)` used to partition a pool of times. -/
def rightPoolBit (W t : Nat) : Bool :=
  cell t ((W + 1 : Nat) : Int)

/-- Computable majority-branch right-band pool refinement step at positive column `+(W + 1)`:
    partitions a pool `L : List Nat` by `rightPoolBit W t = cell t (W + 1)` and selects the larger subpool. -/
def refineRightPoolStep (W : Nat) (L : List Nat) : List Nat :=
  match decide ((L.filter (fun t => !(rightPoolBit W t))).length ≤ (L.filter (rightPoolBit W)).length) with
  | true => L.filter (rightPoolBit W)
  | false => L.filter (fun t => !(rightPoolBit W t))

/-- Iterated `m`-step computable right-band pool refinement starting at width `W`. -/
def refineRightPoolSteps : Nat → Nat → List Nat → List Nat
  | _W, 0, L => L
  | W, m + 1, L => refineRightPoolSteps (W + 1) m (refineRightPoolStep W L)

/-- **Section 3 Proof-Mined Theorem 35bt (`0 sorry`, Constructive, `0 Classical.choice`) — Single-Bit Right-Band Pool Refinement Forces Two-Sided Agreement, Blocks All Compensating Discrepancies, & Achieves Global Progress**:
    Because `x ≥ 1` is causally isolated across `hcenter`, partitioning a pool `L` only by the
    single right-boundary bit `rightPoolBit W t = cell t (W + 1)` (costing `2 ^ m` rather than `4 ^ m`
    over `m` steps) simultaneously establishes:
    1. `L.length ≤ 2 ^ m * (refineRightPoolSteps W m L).length`,
    2. `SortedLt L → SortedLt (refineRightPoolSteps W m L)`,
    3. Pairwise `RightBandAgree (W + m) t u` on the right half-plane `1 ≤ j ≤ W + m`,
    4. Pairwise **`BandAgree (W + m) t u` on the left half-plane** `-(W + m) ≤ x ≤ -1`,
    5. Pairwise **`SameWindow (fun s => cell s 1) (W + m) t u` and `SameWindow (fun s => cell s (-1)) (W + m) t u`**
       (completely blocking two-sided compensating discrepancies across the entire depth window `[0, W + m)`), and
    6. Global ceiling-referenced horizon-gap reduction `sub25HorizonGap (W + m) u ≤ sub25HorizonGap W U - m`! -/
theorem refineRightPoolStep_invariants (W : Nat) (L : List Nat) :
    L.length ≤ 2 * (refineRightPoolStep W L).length ∧
    (∀ t : Nat, t ∈ refineRightPoolStep W L → t ∈ L) ∧
    (SortedLt L → SortedLt (refineRightPoolStep W L)) ∧
    ((∀ t u : Nat, t ∈ L → u ∈ L → RightBandAgree W t u) →
      ∀ t u : Nat, t ∈ refineRightPoolStep W L → u ∈ refineRightPoolStep W L → RightBandAgree (W + 1) t u) := by
  have hsum := filter_bool_length_sum (rightPoolBit W) L
  unfold refineRightPoolStep
  cases hcmp : decide ((L.filter (fun t => !(rightPoolBit W t))).length ≤ (L.filter (rightPoolBit W)).length)
  · have hgt : ¬ ((L.filter (fun t => !(rightPoolBit W t))).length ≤ (L.filter (rightPoolBit W)).length) :=
      of_decide_eq_false hcmp
    dsimp
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro t ht
      exact (List.mem_filter.mp ht).1
    · intro hsort
      exact sortedLt_filter _ L hsort
    · intro hbandW t u ht hu d hd
      have ht_mem := (List.mem_filter.mp ht).1
      have hu_mem := (List.mem_filter.mp hu).1
      have ht_val := (List.mem_filter.mp ht).2
      have hu_val := (List.mem_filter.mp hu).2
      by_cases hdW : d < W
      · exact hbandW t u ht_mem hu_mem d hdW
      · have hdEq : d = W := by omega
        rw [hdEq]
        change rightPoolBit W t = rightPoolBit W u
        revert ht_val hu_val
        cases rightPoolBit W t <;> cases rightPoolBit W u <;> decide
  · have hle : (L.filter (fun t => !(rightPoolBit W t))).length ≤ (L.filter (rightPoolBit W)).length :=
      of_decide_eq_true hcmp
    dsimp
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro t ht
      exact (List.mem_filter.mp ht).1
    · intro hsort
      exact sortedLt_filter _ L hsort
    · intro hbandW t u ht hu d hd
      have ht_mem := (List.mem_filter.mp ht).1
      have hu_mem := (List.mem_filter.mp hu).1
      have ht_val := (List.mem_filter.mp ht).2
      have hu_val := (List.mem_filter.mp hu).2
      by_cases hdW : d < W
      · exact hbandW t u ht_mem hu_mem d hdW
      · have hdEq : d = W := by omega
        rw [hdEq]
        change rightPoolBit W t = rightPoolBit W u
        rw [ht_val, hu_val]

theorem refineRightPoolSteps_invariants :
    ∀ (m W : Nat) (L : List Nat),
      L.length ≤ 2 ^ m * (refineRightPoolSteps W m L).length ∧
      (∀ t : Nat, t ∈ refineRightPoolSteps W m L → t ∈ L) ∧
      (SortedLt L → SortedLt (refineRightPoolSteps W m L)) ∧
      ((∀ t u : Nat, t ∈ L → u ∈ L → RightBandAgree W t u) →
        ∀ t u : Nat, t ∈ refineRightPoolSteps W m L → u ∈ refineRightPoolSteps W m L →
          RightBandAgree (W + m) t u) ∧
      (∀ U u : Nat, u ∈ refineRightPoolSteps W m L → u ≤ U →
        sub25HorizonGap (W + m) u ≤ sub25HorizonGap W U - m)
  | 0, W, L => by
      refine ⟨by simp [refineRightPoolSteps], fun t ht => ht, fun hsort => hsort, ?_, ?_⟩
      · intro hband t u ht hu
        simpa using hband t u ht hu
      · intro U u _hu huU
        unfold sub25HorizonGap
        omega
  | m + 1, W, L => by
      have hstep := refineRightPoolStep_invariants W L
      have ih := refineRightPoolSteps_invariants m (W + 1) (refineRightPoolStep W L)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hmul : 2 * (refineRightPoolStep W L).length ≤
            2 * (2 ^ m * (refineRightPoolSteps (W + 1) m (refineRightPoolStep W L)).length) :=
          Nat.mul_le_mul_left 2 ih.1
        have hpow : 2 ^ (m + 1) * (refineRightPoolSteps (W + 1) m (refineRightPoolStep W L)).length =
            2 * (2 ^ m * (refineRightPoolSteps (W + 1) m (refineRightPoolStep W L)).length) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
        dsimp [refineRightPoolSteps]
        omega
      · intro t ht
        exact hstep.2.1 t (ih.2.1 t ht)
      · intro hsort
        exact ih.2.2.1 (hstep.2.2.1 hsort)
      · intro hbandW t u ht hu
        have hband1 := hstep.2.2.2 hbandW
        have hband_m := ih.2.2.2.1 hband1 t u ht hu
        have hid : (W + 1) + m = W + (m + 1) := by omega
        rw [hid] at hband_m
        exact hband_m
      · intro U u _hu huU
        unfold sub25HorizonGap
        omega

theorem refineRightPoolSteps_blocks_compensating_discrepancy_and_forces_two_sided_bandAgree
    {T P t0 W m U : Nat} {L : List Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (halign : ∀ t : Nat, t ∈ L → T ≤ t ∧ t ≤ U ∧ t % P = t0 % P)
    (hrightW : ∀ t u : Nat, t ∈ L → u ∈ L → RightBandAgree W t u) :
    L.length ≤ 2 ^ m * (refineRightPoolSteps W m L).length ∧
    (SortedLt L → SortedLt (refineRightPoolSteps W m L)) ∧
    (∀ t u : Nat, t ∈ refineRightPoolSteps W m L → u ∈ refineRightPoolSteps W m L →
      RightBandAgree (W + m) t u ∧
      BandAgree (W + m) t u ∧
      SameWindow (fun s => cell s 1) (W + m) t u ∧
      SameWindow (fun s => cell s (-1)) (W + m) t u ∧
      sub25HorizonGap (W + m) u ≤ sub25HorizonGap W U - m) := by
  have hinv := refineRightPoolSteps_invariants m W L
  refine ⟨hinv.1, hinv.2.2.1, ?_⟩
  intro t u ht hu
  have ht_L := hinv.2.1 t ht
  have hu_L := hinv.2.1 u hu
  have ht_al := halign t ht_L
  have hu_al := halign u hu_L
  have hmod_tu : t % P = u % P := ht_al.2.2.trans hu_al.2.2.symm
  have hright_m : RightBandAgree (W + m) t u := hinv.2.2.2.1 hrightW t u ht hu
  have hwin1 : SameWindow (fun s => cell s 1) (W + m) t u :=
    rightBandAgree_implies_col_plus_one_sameWindow hcenter ht_al.1 hu_al.1 hmod_tu hright_m
  have htrans := rightBandAgree_blocks_compensating_discrepancy_and_forces_left_bandAgree
    hcenter ht_al.1 hu_al.1 hmod_tu hright_m
  have hgap := hinv.2.2.2.2 U u hu hu_al.2.1
  exact ⟨hright_m, htrans.1, hwin1, htrans.2, hgap⟩

/-- **Section 3 Proof-Mined Theorem 35bu (`0 sorry`, Constructive, `0 Classical.choice`) — Exact Additivity & Strict Sub-Linearity of `falseCenterCount` Whenever a `true` Center Step Occurs**:
    1. (`falseCenterCount_add`): `falseCenterCount t0 W (m1 + m2) = falseCenterCount t0 W m1 + falseCenterCount t0 (W + m1) m2`.
    2. (`falseCenterCount_le`): `falseCenterCount t0 W m ≤ m`.
    3. (`falseCenterCount_lt_of_exists_true`): Whenever there exists `r < m` such that
       `cell (t0 + (W + r)) 0 = true` (a `true` center step where `BandCollision` and two-sided
       compensation are impossible), `falseCenterCount t0 W m + 1 ≤ m` (`falseCenterCount t0 W m < m`),
       strictly reducing the exponential branching exponent in `adaptiveRefinePoolSteps`! -/
theorem falseCenterCount_succ (t0 W m : Nat) :
    falseCenterCount t0 W (m + 1) =
      match cell (t0 + W) 0 with
      | true => falseCenterCount t0 (W + 1) m
      | false => falseCenterCount t0 (W + 1) m + 1 :=
  rfl

theorem falseCenterCount_le (t0 : Nat) :
    ∀ (m W : Nat), falseCenterCount t0 W m ≤ m
  | 0, _W => Nat.le_refl 0
  | m + 1, W => by
      have ih := falseCenterCount_le t0 m (W + 1)
      rw [falseCenterCount_succ]
      cases cell (t0 + W) 0
      · exact Nat.succ_le_succ ih
      · exact Nat.le_succ_of_le ih

theorem falseCenterCount_add (t0 : Nat) :
    ∀ (m1 m2 W : Nat),
      falseCenterCount t0 W (m1 + m2) =
        falseCenterCount t0 W m1 + falseCenterCount t0 (W + m1) m2
  | 0, m2, W => by simp [falseCenterCount]
  | m1 + 1, m2, W => by
      have ih := falseCenterCount_add t0 m1 m2 (W + 1)
      have hid1 : (m1 + 1) + m2 = (m1 + m2) + 1 := by omega
      have hid2 : W + (m1 + 1) = (W + 1) + m1 := by omega
      rw [hid1, hid2, falseCenterCount_succ t0 W (m1 + m2), falseCenterCount_succ t0 W m1]
      cases cell (t0 + W) 0
      · change falseCenterCount t0 (W + 1) (m1 + m2) + 1 =
          (falseCenterCount t0 (W + 1) m1 + 1) + falseCenterCount t0 (W + 1 + m1) m2
        rw [ih]
        omega
      · change falseCenterCount t0 (W + 1) (m1 + m2) =
          falseCenterCount t0 (W + 1) m1 + falseCenterCount t0 (W + 1 + m1) m2
        exact ih

theorem falseCenterCount_lt_of_exists_true {t0 W m r : Nat}
    (hr : r < m) (htrue : cell (t0 + (W + r)) 0 = true) :
    falseCenterCount t0 W m + 1 ≤ m := by
  have hm_split : m = r + (1 + (m - 1 - r)) := by omega
  have h1 := falseCenterCount_add t0 r (1 + (m - 1 - r)) W
  have h2 := falseCenterCount_add t0 1 (m - 1 - r) (W + r)
  have hstep1 : falseCenterCount t0 (W + r) 1 = 0 := by
    change (match cell (t0 + (W + r)) 0 with | true => 0 | false => 0 + 1) = 0
    rw [htrue]
  have hle_pre : falseCenterCount t0 W r ≤ r := falseCenterCount_le t0 r W
  have hle_suf : falseCenterCount t0 (W + r + 1) (m - 1 - r) ≤ m - 1 - r :=
    falseCenterCount_le t0 (m - 1 - r) (W + r + 1)
  have hid_m : falseCenterCount t0 W m = falseCenterCount t0 W (r + (1 + (m - 1 - r))) := by
    rw [← hm_split]
  omega

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1m. Actual Split Counting (`isActualPoolSplit`, `actualSplitCount`),
--      Zero-Discard Survival at Non-Splitting False Centers, Concrete
--      Initial Pool Construction (`phaseAlignedPool`), & Endpoint Reduction
--      (`Theorems 35bv–35bz`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Computable indicator for an **actual split** of pool `L` at width `W`:
    returns `true` iff **both** boundary-bit classes (`poolBit W t = true` and `poolBit W t = false`)
    occur in the current pool `L`. Whenever `isActualPoolSplit W L = false`, all surviving times
    in `L` share the same boundary bit at column `-(W + 1)` and `refinePoolStep W L` discards nobody. -/
def isActualPoolSplit (W : Nat) (L : List Nat) : Bool :=
  decide (0 < (L.filter (poolBit W)).length) &&
  decide (0 < (L.filter (fun t => !(poolBit W t))).length)

/-- **Actual branching count `B`** across `m` refinement steps starting at width `W` on pool `L`:
    counts only those steps along the trajectory `refinePoolSteps W m L` where an actual split
    (`isActualPoolSplit = true`) occurs in the current surviving pool. -/
def actualSplitCount : Nat → Nat → List Nat → Nat
  | _W, 0, _L => 0
  | W, m + 1, L =>
      match isActualPoolSplit W L with
      | true => actualSplitCount (W + 1) m (refinePoolStep W L) + 1
      | false => actualSplitCount (W + 1) m (refinePoolStep W L)

theorem actualSplitCount_succ (W m : Nat) (L : List Nat) :
    actualSplitCount W (m + 1) L =
      match isActualPoolSplit W L with
      | true => actualSplitCount (W + 1) m (refinePoolStep W L) + 1
      | false => actualSplitCount (W + 1) m (refinePoolStep W L) :=
  rfl

/-- **Section 3 Proof-Mined Theorem 35bv (`0 sorry`, Constructive, `0 Classical.choice`) — Zero Candidate Discard When `isActualPoolSplit = false` & Exact Actual-Branching Cardinality Bound `|L| ≤ 2^B |L_final|`**:
    1. (`refinePoolStep_eq_self_of_not_isActualPoolSplit`): If `isActualPoolSplit W L = false`, then
       `refinePoolStep W L = L` and `(refinePoolStep W L).length = L.length` (no candidates are
       discarded, even at a `false` center step whenever all surviving candidates share the same boundary bit).
    2. (`refinePoolSteps_length_bound_actualSplitCount`): Across `m` refinement steps from width `W`,
       the initial and final pool sizes satisfy:
       - `actualSplitCount W m L ≤ m`,
       - `L.length ≤ 2 ^ (actualSplitCount W m L) * (refinePoolSteps W m L).length`, and
       - `actualSplitCount W m L = 0 → refinePoolSteps W m L = L`. -/
theorem filter_eq_self_of_filter_not_length_zero (p : Nat → Bool) :
    ∀ (L : List Nat), (L.filter (fun x => !(p x))).length = 0 → L.filter p = L
  | [], _h => rfl
  | a :: L, h => by
      revert h
      unfold List.filter
      cases p a <;> intro h
      · contradiction
      · exact congrArg (List.cons a) (filter_eq_self_of_filter_not_length_zero p L h)

theorem filter_not_eq_self_of_filter_length_zero (p : Nat → Bool) :
    ∀ (L : List Nat), (L.filter p).length = 0 → L.filter (fun x => !(p x)) = L
  | [], _h => rfl
  | a :: L, h => by
      revert h
      unfold List.filter
      cases p a <;> intro h
      · exact congrArg (List.cons a) (filter_not_eq_self_of_filter_length_zero p L h)
      · contradiction

theorem refinePoolStep_eq_self_of_not_isActualPoolSplit (W : Nat) (L : List Nat)
    (h : isActualPoolSplit W L = false) :
    refinePoolStep W L = L := by
  unfold isActualPoolSplit at h
  unfold refinePoolStep
  cases hd1 : decide (0 < (L.filter (poolBit W)).length)
  · have hnot1 : ¬ (0 < (L.filter (poolBit W)).length) := of_decide_eq_false hd1
    have hzero : (L.filter (poolBit W)).length = 0 := by omega
    cases hcmp : decide ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length)
    · dsimp
      exact filter_not_eq_self_of_filter_length_zero (poolBit W) L hzero
    · have hle : (L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length :=
        of_decide_eq_true hcmp
      dsimp
      have hzero2 : (L.filter (fun t => !(poolBit W t))).length = 0 := by omega
      exact filter_eq_self_of_filter_not_length_zero (poolBit W) L hzero2
  · rw [hd1, Bool.true_and] at h
    have hnot2 : ¬ (0 < (L.filter (fun t => !(poolBit W t))).length) := of_decide_eq_false h
    have hzero2 : (L.filter (fun t => !(poolBit W t))).length = 0 := by omega
    cases hcmp : decide ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length)
    · have hgt : ¬ ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length) :=
        of_decide_eq_false hcmp
      omega
    · dsimp
      exact filter_eq_self_of_filter_not_length_zero (poolBit W) L hzero2

theorem refinePoolSteps_length_bound_actualSplitCount :
    ∀ (m W : Nat) (L : List Nat),
      actualSplitCount W m L ≤ m ∧
      L.length ≤ 2 ^ (actualSplitCount W m L) * (refinePoolSteps W m L).length ∧
      (actualSplitCount W m L = 0 → refinePoolSteps W m L = L)
  | 0, _W, L => ⟨Nat.le_refl 0, by simp [actualSplitCount, refinePoolSteps], fun _ => rfl⟩
  | m + 1, W, L => by
      have hstep := refinePoolStep_invariants W L
      have ih := refinePoolSteps_length_bound_actualSplitCount m (W + 1) (refinePoolStep W L)
      rw [actualSplitCount_succ]
      cases hsplit : isActualPoolSplit W L
      · have heq : refinePoolStep W L = L :=
          refinePoolStep_eq_self_of_not_isActualPoolSplit W L hsplit
        change actualSplitCount (W + 1) m (refinePoolStep W L) ≤ m + 1 ∧
          L.length ≤ 2 ^ (actualSplitCount (W + 1) m (refinePoolStep W L)) *
            (refinePoolSteps (W + 1) m (refinePoolStep W L)).length ∧
          (actualSplitCount (W + 1) m (refinePoolStep W L) = 0 →
            refinePoolSteps (W + 1) m (refinePoolStep W L) = L)
        refine ⟨Nat.le_succ_of_le ih.1, ?_, ?_⟩
        · have ih_len := ih.2.1
          rw [heq] at ih_len ⊢
          exact ih_len
        · intro hzero
          have ih_eq := ih.2.2 hzero
          rw [heq] at ih_eq ⊢
          exact ih_eq
      · change actualSplitCount (W + 1) m (refinePoolStep W L) + 1 ≤ m + 1 ∧
          L.length ≤ 2 ^ (actualSplitCount (W + 1) m (refinePoolStep W L) + 1) *
            (refinePoolSteps (W + 1) m (refinePoolStep W L)).length ∧
          (actualSplitCount (W + 1) m (refinePoolStep W L) + 1 = 0 →
            refinePoolSteps (W + 1) m (refinePoolStep W L) = L)
        refine ⟨Nat.succ_le_succ ih.1, ?_, ?_⟩
        · have hmul : 2 * (refinePoolStep W L).length ≤
              2 * (2 ^ (actualSplitCount (W + 1) m (refinePoolStep W L)) *
                (refinePoolSteps (W + 1) m (refinePoolStep W L)).length) :=
            Nat.mul_le_mul_left 2 ih.2.1
          have hpow : 2 ^ (actualSplitCount (W + 1) m (refinePoolStep W L) + 1) *
                (refinePoolSteps (W + 1) m (refinePoolStep W L)).length =
              2 * (2 ^ (actualSplitCount (W + 1) m (refinePoolStep W L)) *
                (refinePoolSteps (W + 1) m (refinePoolStep W L)).length) := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ actualSplitCount (W + 1) m (refinePoolStep W L)) 2, Nat.mul_assoc]
          have hstep1 := hstep.1
          omega
        · intro hzero
          contradiction

/-- **Section 3 Proof-Mined Theorem 35bw (`0 sorry`, Constructive, `0 Classical.choice`) — Structural Characterization of Actual Splits Under `hcenter` & Dominance `actualSplitCount ≤ falseCenterCount`**:
    Under `hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0` (`T ≤ t0`), for any pool `L`
    of phase-aligned times (`∀ t ∈ L, T ≤ t ∧ t % P = t0 % P`) pairwise satisfying `BandAgree W`:
    1. (`exists_bandCollision_of_isActualPoolSplit`): Every actual split (`isActualPoolSplit W L = true`)
       produces an explicit in-pool pair `t, u ∈ L` experiencing `BandCollision T P W t u`, forcing
       `cell (t0 + W) 0 = false`, `cell (t + W) (-1) ≠ cell (u + W) (-1)`, and
       `cell (t + W) 1 ≠ cell (u + W) 1`.
    2. (`isActualPoolSplit_eq_false_of_center_true_or_col_plus_one_const`): If EITHER
       `cell (t0 + W) 0 = true` OR `∀ t u ∈ L, cell (t + W) 1 = cell (u + W) 1`, then
       `isActualPoolSplit W L = false` and `refinePoolStep W L = L`.
    3. (`actualSplitCount_le_falseCenterCount_and_adaptive_eq`): Across `m` refinement steps,
       `adaptiveRefinePoolSteps t0 W m L = refinePoolSteps W m L` and
       `actualSplitCount W m L ≤ falseCenterCount t0 W m ≤ m`! -/
theorem exists_mem_of_filter_length_pos (p : Nat → Bool) :
    ∀ (L : List Nat), 0 < (L.filter p).length → ∃ x : Nat, x ∈ L ∧ p x = true
  | [], h => by contradiction
  | a :: L, h => by
      cases hp : p a
      · dsimp [List.filter] at h
        rw [hp] at h
        dsimp at h
        obtain ⟨x, hx, hpx⟩ := exists_mem_of_filter_length_pos p L h
        exact ⟨x, List.Mem.tail a hx, hpx⟩
      · exact ⟨a, List.Mem.head _, hp⟩

theorem exists_bandCollision_of_isActualPoolSplit {T P t0 W : Nat} {L : List Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht0 : T ≤ t0)
    (halign : ∀ t : Nat, t ∈ L → T ≤ t ∧ t % P = t0 % P)
    (hbandW : ∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u)
    (hsplit : isActualPoolSplit W L = true) :
    cell (t0 + W) 0 = false ∧
    ∃ t u : Nat, t ∈ L ∧ u ∈ L ∧
      BandCollision T P W t u ∧
      cell (t + W) (-1) ≠ cell (u + W) (-1) ∧
      cell (t + W) 1 ≠ cell (u + W) 1 := by
  unfold isActualPoolSplit at hsplit
  cases hd1 : decide (0 < (L.filter (poolBit W)).length)
  · rw [hd1] at hsplit
    contradiction
  · rw [hd1, Bool.true_and] at hsplit
    have hpos1 : 0 < (L.filter (poolBit W)).length := of_decide_eq_true hd1
    have hpos2 : 0 < (L.filter (fun t => !(poolBit W t))).length := of_decide_eq_true hsplit
    obtain ⟨t, ht_in, ht_bit⟩ := exists_mem_of_filter_length_pos (poolBit W) L hpos1
    obtain ⟨u, hu_in, hu_bit⟩ := exists_mem_of_filter_length_pos (fun x => !(poolBit W x)) L hpos2
    have ht_al := halign t ht_in
    have hu_al := halign u hu_in
    have hmod_tu : t % P = u % P := ht_al.2.trans hu_al.2.symm
    have hne_edge : cell t (-((W + 1 : Nat) : Int)) ≠ cell u (-((W + 1 : Nat) : Int)) := by
      change poolBit W t ≠ poolBit W u
      revert ht_bit hu_bit
      cases poolBit W t <;> cases poolBit W u <;> decide
    have hcol : BandCollision T P W t u := ⟨ht_al.1, hu_al.1, hmod_tu, hbandW t u ht_in hu_in, hne_edge⟩
    have hrefl := bandCollision_forces_center_false_and_col_plus_one_discrepancy hcenter hcol
    have hc_t0 : cell (t0 + W) 0 = false := by
      have hceq := periodic_center_eq_of_phase_aligned hcenter ht0 ht_al.1 ht_al.2.symm W
      exact hceq.trans hrefl.2.2.1.1
    exact ⟨hc_t0, t, u, ht_in, hu_in, hcol, hrefl.2.1, hrefl.2.2.2.1⟩

theorem isActualPoolSplit_eq_false_of_center_true_or_col_plus_one_const {T P t0 W : Nat} {L : List Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht0 : T ≤ t0)
    (halign : ∀ t : Nat, t ∈ L → T ≤ t ∧ t % P = t0 % P)
    (hbandW : ∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u)
    (hshield : cell (t0 + W) 0 = true ∨ ∀ t u : Nat, t ∈ L → u ∈ L → cell (t + W) 1 = cell (u + W) 1) :
    isActualPoolSplit W L = false ∧ refinePoolStep W L = L := by
  have hnsplit : isActualPoolSplit W L = false := by
    cases hsp : isActualPoolSplit W L
    · rfl
    · exfalso
      obtain ⟨hc_false, t, u, ht_in, hu_in, _hcol, _hne_m1, hne_1⟩ :=
        exists_bandCollision_of_isActualPoolSplit hcenter ht0 halign hbandW hsp
      rcases hshield with htrue | hconst1
      · rw [hc_false] at htrue
        exact Bool.noConfusion htrue
      · exact hne_1 (hconst1 t u ht_in hu_in)
  exact ⟨hnsplit, refinePoolStep_eq_self_of_not_isActualPoolSplit W L hnsplit⟩

theorem actualSplitCount_le_falseCenterCount_and_adaptive_eq {T P t0 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) (ht0 : T ≤ t0) :
    ∀ (m W : Nat) (L : List Nat),
      (∀ t : Nat, t ∈ L → T ≤ t ∧ t % P = t0 % P) →
      (∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u) →
      adaptiveRefinePoolSteps t0 W m L = refinePoolSteps W m L ∧
      actualSplitCount W m L ≤ falseCenterCount t0 W m
  | 0, _W, _L, _halign, _hbandW => ⟨rfl, Nat.le_refl 0⟩
  | m + 1, W, L, halign, hbandW => by
      have hstep := refinePoolStep_invariants W L
      have halign' : ∀ t : Nat, t ∈ refinePoolStep W L → T ≤ t ∧ t % P = t0 % P :=
        fun t ht => halign t (hstep.2.1 t ht)
      have hbandW' : ∀ t u : Nat, t ∈ refinePoolStep W L → u ∈ refinePoolStep W L → BandAgree (W + 1) t u :=
        hstep.2.2 hbandW
      have ih := actualSplitCount_le_falseCenterCount_and_adaptive_eq
        hcenter ht0 m (W + 1) (refinePoolStep W L) halign' hbandW'
      rw [actualSplitCount_succ, falseCenterCount_succ]
      cases hc : cell (t0 + W) 0
      · have hadapt : adaptiveRefinePoolStep t0 W L = refinePoolStep W L := by
          unfold adaptiveRefinePoolStep
          rw [hc]
        refine ⟨?_, ?_⟩
        · change adaptiveRefinePoolSteps t0 (W + 1) m (adaptiveRefinePoolStep t0 W L) =
            refinePoolSteps (W + 1) m (refinePoolStep W L)
          rw [hadapt]
          exact ih.1
        · cases isActualPoolSplit W L
          · exact Nat.le_succ_of_le ih.2
          · exact Nat.succ_le_succ ih.2
      · have hno := isActualPoolSplit_eq_false_of_center_true_or_col_plus_one_const
          hcenter ht0 halign hbandW (Or.inl hc)
        have hadapt : adaptiveRefinePoolStep t0 W L = L := by
          unfold adaptiveRefinePoolStep
          rw [hc]
        have hadapt_eq : adaptiveRefinePoolStep t0 W L = refinePoolStep W L :=
          hadapt.trans hno.2.symm
        refine ⟨?_, ?_⟩
        · change adaptiveRefinePoolSteps t0 (W + 1) m (adaptiveRefinePoolStep t0 W L) =
            refinePoolSteps (W + 1) m (refinePoolStep W L)
          rw [hadapt_eq]
          exact ih.1
        · rw [hno.1]
          exact ih.2

/-- **Section 3 Proof-Mined Theorem 35bx (`0 sorry`, Constructive, `0 Classical.choice`) — End-to-End Survival & Refutation Theorem Using Actual Branching Count `B = actualSplitCount`**:
    Sharpens `adaptiveRefinePoolSteps_refutes_periodic_center_of_falseCenterCount_bound` by counting
    **only actual splits** (`isActualPoolSplit = true`):
    Whenever `hcenter` holds (`54 ≤ T`, `T ≤ t0`) and a strictly sorted pool `L` of phase-aligned times
    in `[T, U]` satisfies `2 ^ (actualSplitCount 0 (U - 25) L) < L.length`, `refinePoolSteps 0 (U - 25) L`
    retains at least two distinct times `t < u ≤ U` satisfying `BandAgree (U - 25) t u`, refuting `hcenter` (`False`)! -/
theorem refinePoolSteps_refutes_periodic_center_of_actualSplitCount_bound
    {T P t0 U : Nat} {L : List Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (_hcenter_unused : True := trivial)
    (hT54 : 54 ≤ T) (_ht0 : T ≤ t0)
    (hsort : SortedLt L)
    (halign : ∀ t : Nat, t ∈ L → T ≤ t ∧ t ≤ U ∧ t % P = t0 % P)
    (hlen : 2 ^ (actualSplitCount 0 (U - 25) L) < L.length) :
    False := by
  have _ := hcenter
  have hact := refinePoolSteps_length_bound_actualSplitCount (U - 25) 0 L
  have hlen_bound := hact.2.1
  have htwo : 2 ≤ (refinePoolSteps 0 (U - 25) L).length := by
    have hpos : 0 < 2 ^ (actualSplitCount 0 (U - 25) L) := by
      have hge1 := two_pow_ge_add_one (actualSplitCount 0 (U - 25) L)
      omega
    cases hlen' : (refinePoolSteps 0 (U - 25) L).length with
    | zero =>
        rw [hlen', Nat.mul_zero] at hlen_bound
        omega
    | succ k =>
        cases k with
        | zero =>
            rw [hlen', Nat.mul_one] at hlen_bound
            omega
        | succ k' => omega
  have halign_weak : ∀ t : Nat, t ∈ L → T ≤ t ∧ t % P = t0 % P :=
    fun t ht => ⟨(halign t ht).1, (halign t ht).2.2⟩
  have hband0 : ∀ a b : Nat, a ∈ L → b ∈ L → BandAgree 0 a b :=
    fun a b _ha _hb => bandAgree_zero a b
  have hadapt_eq := (actualSplitCount_le_falseCenterCount_and_adaptive_eq
    hcenter _ht0 (U - 25) 0 L halign_weak hband0).1
  have hprog := adaptiveRefinePoolSteps_global_progress_under_hcenter
    hcenter _ht0 (U - 25) 0 L halign_weak
  have hsort' : SortedLt (refinePoolSteps 0 (U - 25) L) := by
    rw [← hadapt_eq]
    exact hprog.2.2.2.1 hsort
  obtain ⟨t, u, ht_in, hu_in, htu⟩ :=
    exists_lt_pair_of_sortedLt_of_two_le_length
      (refinePoolSteps 0 (U - 25) L) hsort' htwo
  have hinv_pool := refinePoolSteps_global_horizon_gap_descent (U - 25) 0 L
  have ht_L := hinv_pool.2.1 t ht_in
  have hu_L := hinv_pool.2.1 u hu_in
  have ht_props := halign t ht_L
  have hu_props := halign u hu_L
  have hband_final := hinv_pool.2.2.1 hband0 t u ht_in hu_in
  have hid : 0 + (U - 25) = U - 25 := Nat.zero_add (U - 25)
  rw [hid] at hband_final
  have hlt_u : (U - 25) + 25 < u :=
    bandAgree_imp_add_twenty_five_lt htu (by omega) hband_final
  omega

/-- Decidable indicator that a pool `L` actually splits at spatial column `-(W + 1)`:
    both boundary-bit classes (`poolBit W t = true` and `poolBit W t = false`) occur in `L`. -/
def poolActuallySplits (W : Nat) (L : List Nat) : Bool :=
  decide (0 < (L.filter (poolBit W)).length) &&
  decide (0 < (L.filter (fun t => !(poolBit W t))).length)

/-- Decidable indicator of an actual branch step in `adaptiveRefinePoolStep`:
    both `cell (t0 + W) 0 = false` (a false-center opportunity) AND `poolActuallySplits W L = true`
    (both boundary-bit classes actually occur in the surviving pool `L`). -/
def actualBranchStep (t0 W : Nat) (L : List Nat) : Bool :=
  (!(cell (t0 + W) 0)) && poolActuallySplits W L

/-- Actual branching count `B` along the `m`-step trajectory `adaptiveRefinePoolSteps t0 W m L`:
    counts only those steps where `actualBranchStep t0 W L = true` (an actual split where candidates
    are discarded), rather than merely false-center opportunities. -/
def actualBranchCount : Nat → Nat → Nat → List Nat → Nat
  | _t0, _W, 0, _L => 0
  | t0, W, m + 1, L =>
      match actualBranchStep t0 W L with
      | true => actualBranchCount t0 (W + 1) m (adaptiveRefinePoolStep t0 W L) + 1
      | false => actualBranchCount t0 (W + 1) m (adaptiveRefinePoolStep t0 W L)

/-- **Section 3 Proof-Mined Theorem 35bv (`0 sorry`, Constructive, `0 Classical.choice`) — Unanimous-Bit Zero-Loss Law & Actual-Split Survival Bound `|L| ≤ 2^B |L_final|`**:
    Distinguishes a false-center opportunity (`cell (t0 + W) 0 = false`) from an actual split
    (`actualBranchStep t0 W L = true`):
    1. (`refinePoolStep_length_eq_of_not_poolActuallySplits`): If `poolActuallySplits W L = false`
       (all surviving times in `L` share the same boundary bit `poolBit W t`), then
       `(refinePoolStep W L).length = L.length` — **zero candidates are discarded even at a `false` center**!
    2. (`adaptiveRefinePoolStep_length_eq_of_not_actualBranchStep`): Whenever `actualBranchStep t0 W L = false`,
       `(adaptiveRefinePoolStep t0 W L).length = L.length`.
    3. (`adaptiveRefinePoolSteps_length_le_two_pow_actualBranchCount`): Across `m` refinement steps,
       - `actualBranchCount t0 W m L ≤ falseCenterCount t0 W m ≤ m`, and
       - `L.length ≤ 2 ^ (actualBranchCount t0 W m L) * (adaptiveRefinePoolSteps t0 W m L).length`! -/
theorem refinePoolStep_length_eq_of_not_poolActuallySplits (W : Nat) (L : List Nat)
    (hno : poolActuallySplits W L = false) :
    (refinePoolStep W L).length = L.length := by
  have hsum := filter_bool_length_sum (poolBit W) L
  unfold poolActuallySplits at hno
  unfold refinePoolStep
  cases hd1 : decide (0 < (L.filter (poolBit W)).length)
  · have h0_t : ¬ (0 < (L.filter (poolBit W)).length) := of_decide_eq_false hd1
    cases hcmp : decide ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length)
    · have hgt : ¬ ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length) :=
        of_decide_eq_false hcmp
      dsimp
      omega
    · have hle : (L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length :=
        of_decide_eq_true hcmp
      dsimp
      omega
  · rw [hd1, Bool.true_and] at hno
    have h0_f : ¬ (0 < (L.filter (fun t => !(poolBit W t))).length) := of_decide_eq_false hno
    cases hcmp : decide ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length)
    · have hgt : ¬ ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length) :=
        of_decide_eq_false hcmp
      dsimp
      omega
    · have hle : (L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length :=
        of_decide_eq_true hcmp
      dsimp
      omega

theorem adaptiveRefinePoolStep_length_eq_of_not_actualBranchStep (t0 W : Nat) (L : List Nat)
    (hno : actualBranchStep t0 W L = false) :
    (adaptiveRefinePoolStep t0 W L).length = L.length := by
  unfold actualBranchStep adaptiveRefinePoolStep at *
  cases hc : cell (t0 + W) 0
  · rw [hc] at hno
    dsimp at hno ⊢
    exact refinePoolStep_length_eq_of_not_poolActuallySplits W L hno
  · dsimp

theorem adaptiveRefinePoolSteps_length_le_two_pow_actualBranchCount (t0 : Nat) :
    ∀ (m W : Nat) (L : List Nat),
      actualBranchCount t0 W m L ≤ falseCenterCount t0 W m ∧
      L.length ≤ 2 ^ (actualBranchCount t0 W m L) * (adaptiveRefinePoolSteps t0 W m L).length
  | 0, _W, L => by
      simp [actualBranchCount, falseCenterCount, adaptiveRefinePoolSteps]
  | m + 1, W, L => by
      have ih := adaptiveRefinePoolSteps_length_le_two_pow_actualBranchCount
        t0 m (W + 1) (adaptiveRefinePoolStep t0 W L)
      unfold actualBranchCount falseCenterCount adaptiveRefinePoolSteps
      cases hbr : actualBranchStep t0 W L
      · dsimp
        have hlen_eq : (adaptiveRefinePoolStep t0 W L).length = L.length :=
          adaptiveRefinePoolStep_length_eq_of_not_actualBranchStep t0 W L hbr
        refine ⟨?_, ?_⟩
        · cases cell (t0 + W) 0 <;> dsimp <;> omega
        · rw [← hlen_eq]
          exact ih.2
      · dsimp
        have hfalse : cell (t0 + W) 0 = false := by
          unfold actualBranchStep at hbr
          cases hc : cell (t0 + W) 0
          · rfl
          · rw [hc] at hbr
            contradiction
        have hstep_len : L.length ≤ 2 * (adaptiveRefinePoolStep t0 W L).length := by
          unfold adaptiveRefinePoolStep
          rw [hfalse]
          dsimp
          exact (refinePoolStep_invariants W L).1
        refine ⟨?_, ?_⟩
        · rw [hfalse]
          dsimp
          omega
        · have hmul : 2 * (adaptiveRefinePoolStep t0 W L).length ≤
              2 * (2 ^ actualBranchCount t0 (W + 1) m (adaptiveRefinePoolStep t0 W L) *
                (adaptiveRefinePoolSteps t0 (W + 1) m (adaptiveRefinePoolStep t0 W L)).length) :=
            Nat.mul_le_mul_left 2 ih.2
          have hpow : 2 ^ (actualBranchCount t0 (W + 1) m (adaptiveRefinePoolStep t0 W L) + 1) *
                (adaptiveRefinePoolSteps t0 (W + 1) m (adaptiveRefinePoolStep t0 W L)).length =
              2 * (2 ^ actualBranchCount t0 (W + 1) m (adaptiveRefinePoolStep t0 W L) *
                (adaptiveRefinePoolSteps t0 (W + 1) m (adaptiveRefinePoolStep t0 W L)).length) := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ actualBranchCount t0 (W + 1) m (adaptiveRefinePoolStep t0 W L)) 2,
                Nat.mul_assoc]
          omega

/-- Concrete phase-aligned arithmetic progression pool `[t0, t0 + P, ..., t0 + (K - 1) * P]`. -/
def phaseAlignedPool : Nat → Nat → Nat → List Nat
  | _t0, _P, 0 => []
  | t0, P, K + 1 => t0 :: phaseAlignedPool (t0 + P) P K

/-- **Section 3 Proof-Mined Lemma 35bw (`0 sorry`, Constructive, `0 Classical.choice`) — Exact Length, Bounds, Phase Alignment, and Strict Sorting of `phaseAlignedPool`**:
    Discharges all structural pool hypotheses (`length`, `T ≤ t ≤ U`, `t % P = t0 % P`, and `SortedLt`)
    for the concrete initial pool `phaseAlignedPool t0 P K`. -/
theorem phaseAlignedPool_length :
    ∀ (t0 P K : Nat), (phaseAlignedPool t0 P K).length = K
  | _t0, _P, 0 => rfl
  | t0, P, K + 1 => by
      simp [phaseAlignedPool, phaseAlignedPool_length (t0 + P) P K]

theorem phaseAlignedPool_mem_bounds_and_mod :
    ∀ (K t0 P t : Nat),
      t ∈ phaseAlignedPool t0 P K →
      t0 ≤ t ∧ t ≤ t0 + (K - 1) * P ∧ t % P = t0 % P
  | 0, _t0, _P, _t, hmem => by contradiction
  | K + 1, t0, P, t, hmem => by
      simp [phaseAlignedPool] at hmem
      rcases hmem with heq | htail
      · rw [heq]
        exact ⟨Nat.le_refl t0, by omega, rfl⟩
      · have ih := phaseAlignedPool_mem_bounds_and_mod K (t0 + P) P t htail
        have h1 := ih.1
        have h2 := ih.2.1
        have h3 := ih.2.2
        refine ⟨by omega, ?_, ?_⟩
        · cases K with
          | zero =>
              simp [phaseAlignedPool] at htail
          | succ K' =>
              have hsub1 : K' + 1 - 1 = K' := by omega
              have hsub2 : K' + 1 + 1 - 1 = K' + 1 := by omega
              rw [hsub1] at h2
              rw [hsub2, Nat.succ_mul]
              omega
        · have hmod : (t0 + P) % P = t0 % P := Nat.add_mod_right t0 P
          exact h3.trans hmod

theorem phaseAlignedPool_sortedLt :
    ∀ (K t0 P : Nat), 0 < P → SortedLt (phaseAlignedPool t0 P K)
  | 0, _t0, _P, _hP => trivial
  | K + 1, t0, P, hP => by
      dsimp [phaseAlignedPool, SortedLt]
      refine ⟨?_, phaseAlignedPool_sortedLt K (t0 + P) P hP⟩
      intro y hy
      have hb := (phaseAlignedPool_mem_bounds_and_mod K (t0 + P) P y hy).1
      omega

/-- **Section 3 Proof-Mined Theorem 35bx (`0 sorry`, Constructive, `0 Classical.choice`) — Concrete Pool Application Discharging All Structural Hypotheses Except the Actual-Branching Bound**:
    Constructs the explicit initial pool `L0 := phaseAlignedPool (max T 54) P K` with ceiling
    `U := max T 54 + (K - 1) * P`, discharges `54 ≤ t0`, `T ≤ t0`, `SortedLt L0`, `halign`, and
    `BandAgree 0` unconditionally, and proves that the single remaining inequality
    `2 ^ (actualBranchCount t0 0 (U - 25) L0) < K`
    directly constructs `PeriodicCenterSub25Witness T P` and refutes `hcenter`! -/
theorem concrete_pool_actualBranchCount_bound_implies_sub25Witness
    {T P K : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hBranchBound :
      2 ^ (actualBranchCount (max T 54) 0 (((max T 54) + (K - 1) * P) - 25)
            (phaseAlignedPool (max T 54) P K)) < K) :
    PeriodicCenterSub25Witness T P := by
  let t0 := max T 54
  let U := t0 + (K - 1) * P
  let L0 := phaseAlignedPool t0 P K
  have ht0_T : T ≤ t0 := Nat.le_max_left T 54
  have ht0_54 : 54 ≤ t0 := Nat.le_max_right T 54
  have hlen0 : L0.length = K := phaseAlignedPool_length t0 P K
  have hsort0 : SortedLt L0 := phaseAlignedPool_sortedLt K t0 P hP
  have halign_full : ∀ t : Nat, t ∈ L0 → T ≤ t ∧ t ≤ U ∧ t % P = t0 % P := by
    intro t ht
    have hb := phaseAlignedPool_mem_bounds_and_mod K t0 P t ht
    exact ⟨Nat.le_trans ht0_T hb.1, hb.2.1, hb.2.2⟩
  have halign_weak : ∀ t : Nat, t ∈ L0 → T ≤ t ∧ t % P = t0 % P :=
    fun t ht => ⟨(halign_full t ht).1, (halign_full t ht).2.2⟩
  have hprog := adaptiveRefinePoolSteps_global_progress_under_hcenter
    hcenter ht0_T (U - 25) 0 L0 halign_weak
  have hact := adaptiveRefinePoolSteps_length_le_two_pow_actualBranchCount t0 (U - 25) 0 L0
  have hlen_act := hact.2
  rw [hlen0] at hlen_act
  have hBranchBound' : 2 ^ (actualBranchCount t0 0 (U - 25) L0) < K := hBranchBound
  have htwo : 2 ≤ (adaptiveRefinePoolSteps t0 0 (U - 25) L0).length := by
    have hpos : 0 < 2 ^ (actualBranchCount t0 0 (U - 25) L0) := by
      have hge1 := two_pow_ge_add_one (actualBranchCount t0 0 (U - 25) L0)
      omega
    cases hlen' : (adaptiveRefinePoolSteps t0 0 (U - 25) L0).length with
    | zero =>
        rw [hlen', Nat.mul_zero] at hlen_act
        omega
    | succ k =>
        cases k with
        | zero =>
            rw [hlen', Nat.mul_one] at hlen_act
            omega
        | succ k' => omega
  have hsort' : SortedLt (adaptiveRefinePoolSteps t0 0 (U - 25) L0) := hprog.2.2.2.1 hsort0
  obtain ⟨t, u, ht_in, hu_in, htu⟩ :=
    exists_lt_pair_of_sortedLt_of_two_le_length
      (adaptiveRefinePoolSteps t0 0 (U - 25) L0) hsort' htwo
  have ht_L := hprog.2.2.1 t ht_in
  have hu_L := hprog.2.2.1 u hu_in
  have ht_props := halign_full t ht_L
  have hu_props := halign_full u hu_L
  have hband0 : ∀ a b : Nat, a ∈ L0 → b ∈ L0 → BandAgree 0 a b :=
    fun a b _ha _hb => bandAgree_zero a b
  have hband_final := hprog.2.2.2.2.1 hband0 t u ht_in hu_in
  have hid : 0 + (U - 25) = U - 25 := Nat.zero_add (U - 25)
  rw [hid] at hband_final
  have hu54 : 54 ≤ u := by
    have ht0_le_t : t0 ≤ t := (phaseAlignedPool_mem_bounds_and_mod K t0 P t ht_L).1
    omega
  have hu_le : u ≤ (U - 25) + 25 := by
    have hu_U : u ≤ U := hu_props.2.1
    omega
  exact ⟨U - 25, t, u, ht_props.1, htu, hu54,
         ht_props.2.2.trans hu_props.2.2.symm, hband_final, hu_le⟩

theorem concrete_pool_actualBranchCount_bound_refutes_periodic_center
    {T P K : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hBranchBound :
      2 ^ (actualBranchCount (max T 54) 0 (((max T 54) + (K - 1) * P) - 25)
            (phaseAlignedPool (max T 54) P K)) < K) :
    False :=
  not_periodicCenterSub25Witness T P
    (concrete_pool_actualBranchCount_bound_implies_sub25Witness hP hcenter hBranchBound)

/-- **Section 3 Proof-Mined Theorem 35by (`0 sorry`, Constructive, `0 Classical.choice`) — Structural Suppression of Actual Splits When Column `+1` Is Unanimous Across the Pool**:
    Proves that even at a false-center step (`cell (t0 + W) 0 = false`), if all surviving times in `L`
    agree on the right-neighbor bit `cell (t + W) 1` (in particular, whenever `RightBandAgree (W + 1)`
    holds pairwise on `L`), then every pair `t, u ∈ L` satisfies `BandAgree (W + 1) t u` and
    `poolBit W t = poolBit W u`, forcing `poolActuallySplits W L = false`,
    `actualBranchStep t0 W L = false`, and `(adaptiveRefinePoolStep t0 W L).length = L.length`! -/
theorem filter_false_length_zero {α : Type} (L : List α) :
    (L.filter (fun _ => false)).length = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => exact ih

theorem poolActuallySplits_eq_false_of_pairwise_poolBit_eq (W : Nat) (L : List Nat)
    (hpair : ∀ t u : Nat, t ∈ L → u ∈ L → poolBit W t = poolBit W u) :
    poolActuallySplits W L = false := by
  unfold poolActuallySplits
  cases hd1 : decide (0 < (L.filter (poolBit W)).length)
  · rfl
  · rw [Bool.true_and]
    apply decide_eq_false
    intro hpos_f
    have hpos_t : 0 < (L.filter (poolBit W)).length := of_decide_eq_true hd1
    have hex_t : ∃ t : Nat, t ∈ L.filter (poolBit W) := by
      cases hL : L.filter (poolBit W) with
      | nil => rw [hL] at hpos_t; contradiction
      | cons a xs => exact ⟨a, List.Mem.head _⟩
    have hex_f : ∃ u : Nat, u ∈ L.filter (fun t => !(poolBit W t)) := by
      cases hL : L.filter (fun t => !(poolBit W t)) with
      | nil => rw [hL] at hpos_f; contradiction
      | cons b ys => exact ⟨b, List.Mem.head _⟩
    rcases hex_t with ⟨t, ht⟩
    rcases hex_f with ⟨u, hu⟩
    have ht_mem := (List.mem_filter.mp ht).1
    have ht_bit := (List.mem_filter.mp ht).2
    have hu_mem := (List.mem_filter.mp hu).1
    have hu_bit := (List.mem_filter.mp hu).2
    have heq := hpair t u ht_mem hu_mem
    rw [heq] at ht_bit
    rw [ht_bit] at hu_bit
    contradiction

theorem no_actualBranchStep_of_col_plus_one_unanimous_under_hcenter {T P t0 W : Nat} {L : List Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (halign : ∀ t : Nat, t ∈ L → T ≤ t ∧ t % P = t0 % P)
    (hbandW : ∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u)
    (hunanim1 : ∀ t u : Nat, t ∈ L → u ∈ L → cell (t + W) 1 = cell (u + W) 1) :
    poolActuallySplits W L = false ∧
    actualBranchStep t0 W L = false ∧
    (adaptiveRefinePoolStep t0 W L).length = L.length := by
  have hpair_bit : ∀ t u : Nat, t ∈ L → u ∈ L → poolBit W t = poolBit W u := by
    intro t u ht hu
    have ht_al := halign t ht
    have hu_al := halign u hu
    have hmod_tu : t % P = u % P := ht_al.2.trans hu_al.2.symm
    have hsucc : BandAgree (W + 1) t u :=
      bandAgree_succ_of_center_true_or_col_plus_one_eq_under_hcenter
        hcenter ht_al.1 hu_al.1 hmod_tu (hbandW t u ht hu) (Or.inr (hunanim1 t u ht hu))
    exact hsucc W (Nat.lt_succ_self W)
  have hno_split : poolActuallySplits W L = false :=
    poolActuallySplits_eq_false_of_pairwise_poolBit_eq W L hpair_bit
  have hno_branch : actualBranchStep t0 W L = false := by
    unfold actualBranchStep
    rw [hno_split, Bool.and_false]
  exact ⟨hno_split, hno_branch,
         adaptiveRefinePoolStep_length_eq_of_not_actualBranchStep t0 W L hno_branch⟩

/-- **Section 3 Proof-Mined Corollary 35bz (`0 sorry`, Constructive, `0 Classical.choice`) — Converse Structural Necessity: Every Actual Split Forces a Two-Sided Compensating Collision inside the Surviving Pool**:
    Whenever `actualBranchStep t0 W L = true` for a phase-aligned pool `L` satisfying pairwise
    `BandAgree W` under `hcenter` (`T ≤ t0`), there exist two surviving times `t, u ∈ L` that experience
    an actual `BandCollision T P W t u` with `cell (t0 + W) 0 = false`, `cell (t + W) (-1) ≠ cell (u + W) (-1)`,
    and `cell (t + W) 1 ≠ cell (u + W) 1`! -/
theorem exists_bandCollision_and_col_plus_one_discrepancy_of_actualBranchStep
    {T P t0 W : Nat} {L : List Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (halign : ∀ t : Nat, t ∈ L → T ≤ t ∧ t % P = t0 % P)
    (hbandW : ∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u)
    (hbr : actualBranchStep t0 W L = true) :
    cell (t0 + W) 0 = false ∧
    ∃ t u : Nat,
      t ∈ L ∧ u ∈ L ∧
      BandCollision T P W t u ∧
      cell (t + W) (-1) ≠ cell (u + W) (-1) ∧
      cell (t + W) 1 ≠ cell (u + W) 1 := by
  have hfalse : cell (t0 + W) 0 = false := by
    unfold actualBranchStep at hbr
    cases hc : cell (t0 + W) 0
    · rfl
    · rw [hc] at hbr
      contradiction
  have hsplit : poolActuallySplits W L = true := by
    unfold actualBranchStep at hbr
    rw [hfalse] at hbr
    exact hbr
  unfold poolActuallySplits at hsplit
  cases hd1 : decide (0 < (L.filter (poolBit W)).length)
  · rw [hd1] at hsplit
    contradiction
  · rw [hd1, Bool.true_and] at hsplit
    have hpos_t : 0 < (L.filter (poolBit W)).length := of_decide_eq_true hd1
    have hpos_f : 0 < (L.filter (fun t => !(poolBit W t))).length := of_decide_eq_true hsplit
    have hex_t : ∃ t : Nat, t ∈ L.filter (poolBit W) := by
      cases hL : L.filter (poolBit W) with
      | nil => rw [hL] at hpos_t; contradiction
      | cons a xs => exact ⟨a, List.Mem.head _⟩
    have hex_f : ∃ u : Nat, u ∈ L.filter (fun t => !(poolBit W t)) := by
      cases hL : L.filter (fun t => !(poolBit W t)) with
      | nil => rw [hL] at hpos_f; contradiction
      | cons b ys => exact ⟨b, List.Mem.head _⟩
    rcases hex_t with ⟨t, ht⟩
    rcases hex_f with ⟨u, hu⟩
    have ht_mem := (List.mem_filter.mp ht).1
    have ht_bit := (List.mem_filter.mp ht).2
    have hu_mem := (List.mem_filter.mp hu).1
    have hu_bit := (List.mem_filter.mp hu).2
    have hne_edge : cell t (-((W + 1 : Nat) : Int)) ≠ cell u (-((W + 1 : Nat) : Int)) := by
      intro heq
      change poolBit W t = poolBit W u at heq
      rw [heq] at ht_bit
      rw [ht_bit] at hu_bit
      contradiction
    have ht_al := halign t ht_mem
    have hu_al := halign u hu_mem
    have hmod_tu : t % P = u % P := ht_al.2.trans hu_al.2.symm
    have hcol : BandCollision T P W t u :=
      ⟨ht_al.1, hu_al.1, hmod_tu, hbandW t u ht_mem hu_mem, hne_edge⟩
    have hrefl := bandCollision_forces_center_false_and_col_plus_one_discrepancy hcenter hcol
    exact ⟨hfalse, t, u, ht_mem, hu_mem, hcol, hrefl.2.1, hrefl.2.2.2.1⟩

/-- **Section 3 Proof-Mined Theorem 35ca (`0 sorry`, Constructive, `0 Classical.choice`) — Exact Equivalence `actualBranchCount = actualSplitCount` Under `hcenter`, Additivity, Zero-Split Window Preservation Under Right-Band Agreement, & Direct Connection to Headline General-Period Exclusion**:
    1. (`actualBranchCount_eq_actualSplitCount_under_hcenter`): Under `hcenter` (`T ≤ t0`), for any
       phase-aligned pool `L` satisfying pairwise `BandAgree W`,
       `actualBranchCount t0 W m L = actualSplitCount W m L`.
    2. (`actualSplitCount_add`): `actualSplitCount W (m1 + m2) L = actualSplitCount W m1 L + actualSplitCount (W + m1) m2 (refinePoolSteps W m1 L)`.
    3. (`actualSplitCount_eq_zero_and_pool_unchanged_of_rightBandAgree`): Under `hcenter`, whenever
       pairwise `BandAgree W` and `RightBandAgree (W + m)` hold on `L`, **`actualSplitCount W m L = 0`**,
       **`actualBranchCount t0 W m L = 0`**, and **`refinePoolSteps W m L = L`** (zero splits and 100%
       candidate retention across all `m` steps, even across `false` center steps!).
    4. (`center_not_eventually_period_ge_three_of_concrete_actualBranchCount_bound` /
        `center_not_eventually_period_ge_three_of_concrete_actualSplitCount_bound`): Connects the
       concrete initial pool application directly to the headline general-period exclusion endpoint
       `¬ Rule30GeneralPeriod.EventuallyPeriodic (fun n => cell n 0) P`. -/
theorem actualBranchCount_eq_actualSplitCount_under_hcenter {T P t0 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) (ht0 : T ≤ t0) :
    ∀ (m W : Nat) (L : List Nat),
      (∀ t : Nat, t ∈ L → T ≤ t ∧ t % P = t0 % P) →
      (∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u) →
      actualBranchCount t0 W m L = actualSplitCount W m L
  | 0, _W, _L, _halign, _hbandW => rfl
  | m + 1, W, L, halign, hbandW => by
      have hstep := refinePoolStep_invariants W L
      have halign' : ∀ t : Nat, t ∈ refinePoolStep W L → T ≤ t ∧ t % P = t0 % P :=
        fun t ht => halign t (hstep.2.1 t ht)
      have hbandW' : ∀ t u : Nat, t ∈ refinePoolStep W L → u ∈ refinePoolStep W L → BandAgree (W + 1) t u :=
        hstep.2.2 hbandW
      have ih := actualBranchCount_eq_actualSplitCount_under_hcenter
        hcenter ht0 m (W + 1) (refinePoolStep W L) halign' hbandW'
      unfold actualBranchCount actualSplitCount actualBranchStep
      have hsame_ind : poolActuallySplits W L = isActualPoolSplit W L := rfl
      rw [hsame_ind]
      cases hc : cell (t0 + W) 0
      · have hadapt : adaptiveRefinePoolStep t0 W L = refinePoolStep W L := by
          unfold adaptiveRefinePoolStep
          rw [hc]
        rw [hadapt]
        cases isActualPoolSplit W L <;> simp [ih]
      · have hno := isActualPoolSplit_eq_false_of_center_true_or_col_plus_one_const
          hcenter ht0 halign hbandW (Or.inl hc)
        have hadapt : adaptiveRefinePoolStep t0 W L = L := by
          unfold adaptiveRefinePoolStep
          rw [hc]
        have hadapt_eq_ref : adaptiveRefinePoolStep t0 W L = refinePoolStep W L :=
          hadapt.trans hno.2.symm
        rw [hno.1, hadapt_eq_ref]
        exact ih

theorem actualSplitCount_add :
    ∀ (m1 m2 W : Nat) (L : List Nat),
      actualSplitCount W (m1 + m2) L =
        actualSplitCount W m1 L + actualSplitCount (W + m1) m2 (refinePoolSteps W m1 L)
  | 0, m2, W, L => by simp [actualSplitCount, refinePoolSteps]
  | m1 + 1, m2, W, L => by
      have ih := actualSplitCount_add m1 m2 (W + 1) (refinePoolStep W L)
      have hid1 : (m1 + 1) + m2 = (m1 + m2) + 1 := by omega
      have hid2 : W + (m1 + 1) = (W + 1) + m1 := by omega
      rw [hid1, hid2, actualSplitCount_succ W (m1 + m2) L, actualSplitCount_succ W m1 L]
      dsimp [refinePoolSteps]
      cases isActualPoolSplit W L
      · change actualSplitCount (W + 1) (m1 + m2) (refinePoolStep W L) =
          actualSplitCount (W + 1) m1 (refinePoolStep W L) +
            actualSplitCount (W + 1 + m1) m2 (refinePoolSteps (W + 1) m1 (refinePoolStep W L))
        exact ih
      · change actualSplitCount (W + 1) (m1 + m2) (refinePoolStep W L) + 1 =
          (actualSplitCount (W + 1) m1 (refinePoolStep W L) + 1) +
            actualSplitCount (W + 1 + m1) m2 (refinePoolSteps (W + 1) m1 (refinePoolStep W L))
        rw [ih]
        omega

theorem actualSplitCount_eq_zero_and_pool_unchanged_of_rightBandAgree {T P t0 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) (ht0 : T ≤ t0) :
    ∀ (m W : Nat) (L : List Nat),
      (∀ t : Nat, t ∈ L → T ≤ t ∧ t % P = t0 % P) →
      (∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u) →
      (∀ t u : Nat, t ∈ L → u ∈ L → RightBandAgree (W + m) t u) →
      actualSplitCount W m L = 0 ∧
      actualBranchCount t0 W m L = 0 ∧
      refinePoolSteps W m L = L
  | 0, _W, _L, _halign, _hbandW, _hright => ⟨rfl, rfl, rfl⟩
  | m + 1, W, L, halign, hbandW, hright => by
      have hconst1 : ∀ t u : Nat, t ∈ L → u ∈ L → cell (t + W) 1 = cell (u + W) 1 := by
        intro t u ht hu
        have ht_al := halign t ht
        have hu_al := halign u hu
        have hmod_tu : t % P = u % P := ht_al.2.trans hu_al.2.symm
        have hwin1 := rightBandAgree_implies_col_plus_one_sameWindow
          hcenter ht_al.1 hu_al.1 hmod_tu (hright t u ht hu)
        exact hwin1 W (by omega)
      have hno := isActualPoolSplit_eq_false_of_center_true_or_col_plus_one_const
        hcenter ht0 halign hbandW (Or.inr hconst1)
      have hbandW1 : ∀ t u : Nat, t ∈ L → u ∈ L → BandAgree (W + 1) t u := by
        intro t u ht hu
        rw [← hno.2] at ht hu
        exact (refinePoolStep_invariants W L).2.2 hbandW t u ht hu
      have hright1 : ∀ t u : Nat, t ∈ L → u ∈ L → RightBandAgree ((W + 1) + m) t u := by
        intro t u ht hu
        have hid : (W + 1) + m = W + (m + 1) := by omega
        rw [hid]
        exact hright t u ht hu
      have ih := actualSplitCount_eq_zero_and_pool_unchanged_of_rightBandAgree
        hcenter ht0 m (W + 1) L halign hbandW1 hright1
      have heq_br := actualBranchCount_eq_actualSplitCount_under_hcenter
        hcenter ht0 (m + 1) W L halign hbandW
      have hsplit0 : actualSplitCount W (m + 1) L = 0 := by
        rw [actualSplitCount_succ, hno.1, hno.2]
        exact ih.1
      have hsteps_eq : refinePoolSteps W (m + 1) L = L := by
        dsimp [refinePoolSteps]
        rw [hno.2]
        exact ih.2.2
      exact ⟨hsplit0, heq_br.trans hsplit0, hsteps_eq⟩

theorem center_not_eventually_period_ge_three_of_concrete_actualBranchCount_bound
    (hBound : ∀ (T P : Nat), 3 ≤ P →
      (∀ step, T ≤ step → center (step + P) = center step) →
      ∃ K : Nat,
        2 ^ (actualBranchCount (max T 54) 0 (((max T 54) + (K - 1) * P) - 25)
              (phaseAlignedPool (max T 54) P K)) < K) :
    ∀ T P : Nat, 3 ≤ P → ¬ (∀ step : Nat, T ≤ step → center (step + P) = center step) := by
  intro T P hP3 hcenter
  have hP_pos : 0 < P := by omega
  obtain ⟨K, hsplit⟩ := hBound T P hP3 hcenter
  exact concrete_pool_actualBranchCount_bound_refutes_periodic_center hP_pos hcenter hsplit

theorem center_not_eventually_period_ge_three_of_concrete_actualSplitCount_bound
    (hBound : ∀ (T P : Nat), 3 ≤ P →
      (∀ step, T ≤ step → center (step + P) = center step) →
      ∃ K : Nat,
        2 ^ (actualSplitCount 0 (((max T 54) + (K - 1) * P) - 25)
              (phaseAlignedPool (max T 54) P K)) < K) :
    ∀ T P : Nat, 3 ≤ P → ¬ (∀ step : Nat, T ≤ step → center (step + P) = center step) := by
  apply center_not_eventually_period_ge_three_of_concrete_actualBranchCount_bound
  intro T P hP3 hcenter
  obtain ⟨K, hsplit⟩ := hBound T P hP3 hcenter
  let t0 := max T 54
  let L0 := phaseAlignedPool t0 P K
  have ht0_T : T ≤ t0 := Nat.le_max_left T 54
  have halign_weak : ∀ t : Nat, t ∈ L0 → T ≤ t ∧ t % P = t0 % P := by
    intro t ht
    have hb := phaseAlignedPool_mem_bounds_and_mod K t0 P t ht
    exact ⟨Nat.le_trans ht0_T hb.1, hb.2.2⟩
  have hband0 : ∀ a b : Nat, a ∈ L0 → b ∈ L0 → BandAgree 0 a b :=
    fun a b _ha _hb => bandAgree_zero a b
  have heq := actualBranchCount_eq_actualSplitCount_under_hcenter
    hcenter ht0_T ((t0 + (K - 1) * P) - 25) 0 L0 halign_weak hband0
  refine ⟨K, ?_⟩
  rw [heq]
  exact hsplit


-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1n. Exact Candidate-Loss Accounting (`stepDiscardCount`, `cumulativeDiscardCount`),
--      Strict Separation from Split-Count Accounting (`64 → ... → 7`),
--      Fixed-Lag Periodic-Discrepancy Lemma, & Jen Two-Column Non-Periodicity
--      of Fixed-Pair Discrepancies (`Theorems 35cb–35cg`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Exact number of candidates discarded in one majority-vote refinement step at spatial width `W`:
    `stepDiscardCount W L = |L| - |refinePoolStep W L|` (the size of the discarded minority class). -/
def stepDiscardCount (W : Nat) (L : List Nat) : Nat :=
  L.length - (refinePoolStep W L).length

/-- Cumulative discarded candidates `D = ∑_j (|L_j| - |L_{j+1}|)` across `m` refinement steps
    starting at spatial width `W` on pool `L`. -/
def cumulativeDiscardCount : Nat → Nat → List Nat → Nat
  | _W, 0, _L => 0
  | W, m + 1, L =>
      stepDiscardCount W L + cumulativeDiscardCount (W + 1) m (refinePoolStep W L)

/-- Adaptive single-step candidate discard count: zero at `true` center steps (`cell (t0 + W) 0 = true`),
    and `stepDiscardCount W L` at `false` center steps (`cell (t0 + W) 0 = false`). -/
def adaptiveStepDiscardCount (t0 W : Nat) (L : List Nat) : Nat :=
  L.length - (adaptiveRefinePoolStep t0 W L).length

/-- Adaptive cumulative discarded candidates across `m` steps of `adaptiveRefinePoolSteps t0 W m L`. -/
def adaptiveCumulativeDiscardCount : Nat → Nat → Nat → List Nat → Nat
  | _t0, _W, 0, _L => 0
  | t0, W, m + 1, L =>
      adaptiveStepDiscardCount t0 W L +
        adaptiveCumulativeDiscardCount t0 (W + 1) m (adaptiveRefinePoolStep t0 W L)

/-- **Section 3 Proof-Mined Theorem 35cb (`0 sorry`, Constructive, `0 Classical.choice`) — Exact Candidate-Loss Telescoping `|L_final| + D = |L_0|`, Minority-Discard Bound, & Strict Separation from Split-Count Accounting**:
    1. (`refinePoolStep_length_add_stepDiscardCount`): At each step `W`,
       `(refinePoolStep W L).length + stepDiscardCount W L = L.length` and
       `2 * stepDiscardCount W L ≤ L.length` (at most `⌊|L| / 2⌋` candidates can be lost in a step).
    2. (`pos_stepDiscardCount_of_isActualPoolSplit` / `stepDiscardCount_eq_zero_of_not_isActualPoolSplit`):
       `stepDiscardCount W L = 0` when `isActualPoolSplit W L = false`, and `1 ≤ stepDiscardCount W L`
       when `isActualPoolSplit W L = true`.
    3. (`cumulativeDiscardCount_telescoping`): Across `m` refinement steps,
       - `(refinePoolSteps W m L).length + cumulativeDiscardCount W m L = L.length` (`|L_final| = |L_0| - D`),
       - `actualSplitCount W m L ≤ cumulativeDiscardCount W m L`, and
       - `2 ≤ (refinePoolSteps W m L).length ↔ cumulativeDiscardCount W m L + 2 ≤ L.length`.
    4. (`two_le_refinePoolSteps_length_iff_cumulativeDiscardCount_le`): The split-count condition
       `2 ^ (actualSplitCount W m L) < L.length` implies `cumulativeDiscardCount W m L + 2 ≤ L.length`,
       whereas (`skewed_retention_survival_witness_64_to_7`) the 8-split 3/4-retention trajectory
       `[64, 48, 36, 27, 21, 16, 12, 9, 7]` satisfies valid majority retention at all 8 splits with
       `D = 57 ≤ 64 - 2` (`|L_final| = 7 ≥ 2`) even though `¬ (2 ^ 8 < 64)`!
    5. (`cumulativeDiscardCount_le_mul_actualSplitCount_of_step_bound`): Whenever each actual split
       discards at most `c` candidates, `D ≤ c * B` (linear in `B` rather than exponential `2 ^ B`). -/
theorem refinePoolStep_length_le (W : Nat) (L : List Nat) :
    (refinePoolStep W L).length ≤ L.length := by
  have hsum := filter_bool_length_sum (poolBit W) L
  unfold refinePoolStep
  cases decide ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length) <;>
    dsimp <;> omega

theorem refinePoolStep_length_add_stepDiscardCount (W : Nat) (L : List Nat) :
    (refinePoolStep W L).length + stepDiscardCount W L = L.length ∧
    2 * stepDiscardCount W L ≤ L.length := by
  have hle := refinePoolStep_length_le W L
  have h1 : (refinePoolStep W L).length + stepDiscardCount W L = L.length :=
    Nat.add_sub_of_le hle
  have h2 := (refinePoolStep_invariants W L).1
  refine ⟨h1, by omega⟩

theorem stepDiscardCount_eq_zero_of_not_isActualPoolSplit (W : Nat) (L : List Nat)
    (hno : isActualPoolSplit W L = false) :
    stepDiscardCount W L = 0 := by
  have heq := refinePoolStep_eq_self_of_not_isActualPoolSplit W L hno
  unfold stepDiscardCount
  rw [heq, Nat.sub_self]

theorem pos_stepDiscardCount_of_isActualPoolSplit (W : Nat) (L : List Nat)
    (hsplit : isActualPoolSplit W L = true) :
    1 ≤ stepDiscardCount W L := by
  have hsum := filter_bool_length_sum (poolBit W) L
  unfold isActualPoolSplit at hsplit
  unfold stepDiscardCount refinePoolStep
  cases hd1 : decide (0 < (L.filter (poolBit W)).length)
  · rw [hd1] at hsplit
    contradiction
  · rw [hd1, Bool.true_and] at hsplit
    have hpos1 : 0 < (L.filter (poolBit W)).length := of_decide_eq_true hd1
    have hpos2 : 0 < (L.filter (fun t => !(poolBit W t))).length := of_decide_eq_true hsplit
    cases decide ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length) <;>
      dsimp <;> omega

theorem cumulativeDiscardCount_telescoping :
    ∀ (m W : Nat) (L : List Nat),
      (refinePoolSteps W m L).length + cumulativeDiscardCount W m L = L.length ∧
      (refinePoolSteps W m L).length = L.length - cumulativeDiscardCount W m L ∧
      actualSplitCount W m L ≤ cumulativeDiscardCount W m L
  | 0, _W, L => by
      simp [refinePoolSteps, cumulativeDiscardCount, actualSplitCount]
  | m + 1, W, L => by
      have hstep := refinePoolStep_length_add_stepDiscardCount W L
      have ih := cumulativeDiscardCount_telescoping m (W + 1) (refinePoolStep W L)
      unfold refinePoolSteps cumulativeDiscardCount actualSplitCount
      cases hsp : isActualPoolSplit W L
      · dsimp
        have ih1 := ih.1
        have ih3 := ih.2.2
        have hstep1 := hstep.1
        refine ⟨by omega, by omega, by omega⟩
      · dsimp
        have hpos := pos_stepDiscardCount_of_isActualPoolSplit W L hsp
        have ih1 := ih.1
        have ih3 := ih.2.2
        have hstep1 := hstep.1
        refine ⟨by omega, by omega, by omega⟩

theorem two_le_refinePoolSteps_length_iff_cumulativeDiscardCount_le
    (m W : Nat) (L : List Nat) :
    (2 ≤ (refinePoolSteps W m L).length ↔
      cumulativeDiscardCount W m L + 2 ≤ L.length) ∧
    (2 ^ (actualSplitCount W m L) < L.length →
      cumulativeDiscardCount W m L + 2 ≤ L.length) := by
  have htel := cumulativeDiscardCount_telescoping m W L
  have htel1 := htel.1
  refine ⟨⟨fun _ => by omega, fun _ => by omega⟩, ?_⟩
  intro hpow
  have hact := (refinePoolSteps_length_bound_actualSplitCount m W L).2.1
  have hpos : 0 < 2 ^ (actualSplitCount W m L) := by
    have hge1 := two_pow_ge_add_one (actualSplitCount W m L)
    omega
  cases hlen' : (refinePoolSteps W m L).length with
  | zero =>
      rw [hlen', Nat.mul_zero] at hact
      omega
  | succ k =>
      cases k with
      | zero =>
          rw [hlen', Nat.mul_one] at hact
          omega
      | succ k' =>
          rw [hlen'] at htel1
          omega

theorem cumulativeDiscardCount_le_mul_actualSplitCount_of_step_bound (c : Nat) :
    ∀ (m W : Nat) (L : List Nat),
      (∀ j : Nat, j < m → stepDiscardCount (W + j) (refinePoolSteps W j L) ≤ c) →
      cumulativeDiscardCount W m L ≤ c * actualSplitCount W m L
  | 0, _W, _L, _hbound => by simp [cumulativeDiscardCount, actualSplitCount]
  | m + 1, W, L, hbound => by
      have h0 : stepDiscardCount W L ≤ c := by
        have h := hbound 0 (Nat.zero_lt_succ m)
        simpa [refinePoolSteps] using h
      have hbound' : ∀ j : Nat, j < m →
          stepDiscardCount (W + 1 + j) (refinePoolSteps (W + 1) j (refinePoolStep W L)) ≤ c := by
        intro j hj
        have h := hbound (j + 1) (Nat.succ_lt_succ hj)
        have hid : W + (j + 1) = W + 1 + j := by omega
        rw [hid] at h
        exact h
      have ih := cumulativeDiscardCount_le_mul_actualSplitCount_of_step_bound
        c m (W + 1) (refinePoolStep W L) hbound'
      unfold cumulativeDiscardCount actualSplitCount
      cases hsp : isActualPoolSplit W L
      · dsimp
        have hz := stepDiscardCount_eq_zero_of_not_isActualPoolSplit W L hsp
        rw [hz, Nat.zero_add]
        exact ih
      · dsimp
        rw [Nat.mul_succ]
        omega

theorem skewed_retention_survival_witness_64_to_7 :
    let sizes : List Nat := [64, 48, 36, 27, 21, 16, 12, 9, 7]
    let losses : List Nat := [16, 12, 9, 6, 5, 4, 3, 2]
    losses.length = 8 ∧
    losses.foldr (· + ·) 0 = 57 ∧
    64 - losses.foldr (· + ·) 0 = 7 ∧
    2 ≤ 64 - losses.foldr (· + ·) 0 ∧
    losses.foldr (· + ·) 0 + 2 ≤ 64 ∧
    ¬ (2 ^ 8 < 64) ∧
    sizes.getLast? = some 7 := by
  decide

/-- **Section 3 Proof-Mined Theorem 35cc (`0 sorry`, Constructive, `0 Classical.choice`) — Concrete Pool Survival & Refutation Under Exact Candidate-Loss Bound `D(K) + 2 ≤ K` and Endpoint Attrition Lower Bound**:
    1. (`adaptiveCumulativeDiscardCount_eq_cumulativeDiscardCount_under_hcenter`): Under `hcenter`
       (`T ≤ t0`), `adaptiveCumulativeDiscardCount t0 W m L = cumulativeDiscardCount W m L` on any
       phase-aligned pool `L` satisfying pairwise `BandAgree W`.
    2. (`concrete_pool_cumulativeDiscardCount_bound_implies_sub25Witness` /
        `concrete_pool_cumulativeDiscardCount_bound_refutes_periodic_center`):
       For the concrete initial pool `L0 := phaseAlignedPool (max T 54) P K` (`t0 = max T 54`,
       `U = t0 + (K - 1) * P`), the exact candidate-loss inequality
       `cumulativeDiscardCount 0 (U - 25) L0 + 2 ≤ K`
       is both necessary and sufficient for `2 ≤ (refinePoolSteps 0 (U - 25) L0).length`, directly
       constructing `PeriodicCenterSub25Witness T P` and refuting `hcenter` (`False`).
    3. (`periodic_center_forces_concrete_pool_almost_total_attrition`): Conversely, under `hcenter`
       (`0 < P`), the Sub-25 endpoint forces every concrete pool of size `K` to lose at least `K - 1`
       candidates (`K ≤ cumulativeDiscardCount 0 (U - 25) L0 + 1`) and experience at least `⌈log_2 K⌉`
       actual splits (`K ≤ 2 ^ (actualBranchCount t0 0 (U - 25) L0)`). -/
theorem adaptiveCumulativeDiscardCount_eq_cumulativeDiscardCount_under_hcenter {T P t0 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) (ht0 : T ≤ t0) :
    ∀ (m W : Nat) (L : List Nat),
      (∀ t : Nat, t ∈ L → T ≤ t ∧ t % P = t0 % P) →
      (∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u) →
      adaptiveCumulativeDiscardCount t0 W m L = cumulativeDiscardCount W m L
  | 0, _W, _L, _halign, _hbandW => rfl
  | m + 1, W, L, halign, hbandW => by
      have hstep := refinePoolStep_invariants W L
      have halign' : ∀ t : Nat, t ∈ refinePoolStep W L → T ≤ t ∧ t % P = t0 % P :=
        fun t ht => halign t (hstep.2.1 t ht)
      have hbandW' : ∀ t u : Nat, t ∈ refinePoolStep W L → u ∈ refinePoolStep W L → BandAgree (W + 1) t u :=
        hstep.2.2 hbandW
      have ih := adaptiveCumulativeDiscardCount_eq_cumulativeDiscardCount_under_hcenter
        hcenter ht0 m (W + 1) (refinePoolStep W L) halign' hbandW'
      unfold adaptiveCumulativeDiscardCount cumulativeDiscardCount adaptiveStepDiscardCount
      cases hc : cell (t0 + W) 0
      · have hadapt : adaptiveRefinePoolStep t0 W L = refinePoolStep W L := by
          unfold adaptiveRefinePoolStep
          rw [hc]
        rw [hadapt, ih]
        rfl
      · have hno := isActualPoolSplit_eq_false_of_center_true_or_col_plus_one_const
          hcenter ht0 halign hbandW (Or.inl hc)
        have hadapt : adaptiveRefinePoolStep t0 W L = L := by
          unfold adaptiveRefinePoolStep
          rw [hc]
        have hadapt_eq_ref : adaptiveRefinePoolStep t0 W L = refinePoolStep W L :=
          hadapt.trans hno.2.symm
        have hz : stepDiscardCount W L = 0 :=
          stepDiscardCount_eq_zero_of_not_isActualPoolSplit W L hno.1
        rw [hadapt_eq_ref, ih, hno.2, Nat.sub_self, hz]

theorem concrete_pool_cumulativeDiscardCount_bound_implies_sub25Witness
    {T P K : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hDiscardBound :
      cumulativeDiscardCount 0 (((max T 54) + (K - 1) * P) - 25)
        (phaseAlignedPool (max T 54) P K) + 2 ≤ K) :
    PeriodicCenterSub25Witness T P := by
  let t0 := max T 54
  let U := t0 + (K - 1) * P
  let L0 := phaseAlignedPool t0 P K
  have ht0_T : T ≤ t0 := Nat.le_max_left T 54
  have ht0_54 : 54 ≤ t0 := Nat.le_max_right T 54
  have hlen0 : L0.length = K := phaseAlignedPool_length t0 P K
  have hsort0 : SortedLt L0 := phaseAlignedPool_sortedLt K t0 P hP
  have halign_full : ∀ t : Nat, t ∈ L0 → T ≤ t ∧ t ≤ U ∧ t % P = t0 % P := by
    intro t ht
    have hb := phaseAlignedPool_mem_bounds_and_mod K t0 P t ht
    exact ⟨Nat.le_trans ht0_T hb.1, hb.2.1, hb.2.2⟩
  have halign_weak : ∀ t : Nat, t ∈ L0 → T ≤ t ∧ t % P = t0 % P :=
    fun t ht => ⟨(halign_full t ht).1, (halign_full t ht).2.2⟩
  have hband0 : ∀ a b : Nat, a ∈ L0 → b ∈ L0 → BandAgree 0 a b :=
    fun a b _ha _hb => bandAgree_zero a b
  have hDiscardBound' : cumulativeDiscardCount 0 (U - 25) L0 + 2 ≤ L0.length := by
    rw [hlen0]
    exact hDiscardBound
  have htwo : 2 ≤ (refinePoolSteps 0 (U - 25) L0).length :=
    (two_le_refinePoolSteps_length_iff_cumulativeDiscardCount_le (U - 25) 0 L0).1.mpr hDiscardBound'
  have hadapt_eq := (actualSplitCount_le_falseCenterCount_and_adaptive_eq
    hcenter ht0_T (U - 25) 0 L0 halign_weak hband0).1
  have hprog := adaptiveRefinePoolSteps_global_progress_under_hcenter
    hcenter ht0_T (U - 25) 0 L0 halign_weak
  have hsort' : SortedLt (refinePoolSteps 0 (U - 25) L0) := by
    rw [← hadapt_eq]
    exact hprog.2.2.2.1 hsort0
  obtain ⟨t, u, ht_in, hu_in, htu⟩ :=
    exists_lt_pair_of_sortedLt_of_two_le_length
      (refinePoolSteps 0 (U - 25) L0) hsort' htwo
  have hinv_pool := refinePoolSteps_global_horizon_gap_descent (U - 25) 0 L0
  have ht_L := hinv_pool.2.1 t ht_in
  have hu_L := hinv_pool.2.1 u hu_in
  have ht_props := halign_full t ht_L
  have hu_props := halign_full u hu_L
  have hband_final := hinv_pool.2.2.1 hband0 t u ht_in hu_in
  have hid : 0 + (U - 25) = U - 25 := Nat.zero_add (U - 25)
  rw [hid] at hband_final
  have hu54 : 54 ≤ u := by
    have ht0_le_t : t0 ≤ t := (phaseAlignedPool_mem_bounds_and_mod K t0 P t ht_L).1
    omega
  have hu_le : u ≤ (U - 25) + 25 := by
    have hu_U : u ≤ U := hu_props.2.1
    omega
  exact ⟨U - 25, t, u, ht_props.1, htu, hu54,
         ht_props.2.2.trans hu_props.2.2.symm, hband_final, hu_le⟩

theorem concrete_pool_cumulativeDiscardCount_bound_refutes_periodic_center
    {T P K : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hDiscardBound :
      cumulativeDiscardCount 0 (((max T 54) + (K - 1) * P) - 25)
        (phaseAlignedPool (max T 54) P K) + 2 ≤ K) :
    False :=
  not_periodicCenterSub25Witness T P
    (concrete_pool_cumulativeDiscardCount_bound_implies_sub25Witness hP hcenter hDiscardBound)

theorem center_not_eventually_period_ge_three_of_concrete_cumulativeDiscardCount_bound
    (hBound : ∀ (T P : Nat), 3 ≤ P →
      (∀ step, T ≤ step → center (step + P) = center step) →
      ∃ K : Nat,
        cumulativeDiscardCount 0 (((max T 54) + (K - 1) * P) - 25)
          (phaseAlignedPool (max T 54) P K) + 2 ≤ K) :
    ∀ T P : Nat, 3 ≤ P → ¬ (∀ step : Nat, T ≤ step → center (step + P) = center step) := by
  intro T P hP3 hcenter
  have hP_pos : 0 < P := by omega
  obtain ⟨K, hdisc⟩ := hBound T P hP3 hcenter
  exact concrete_pool_cumulativeDiscardCount_bound_refutes_periodic_center hP_pos hcenter hdisc

theorem periodic_center_forces_concrete_pool_almost_total_attrition
    {T P : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (K : Nat) :
    K ≤ cumulativeDiscardCount 0 (((max T 54) + (K - 1) * P) - 25)
          (phaseAlignedPool (max T 54) P K) + 1 ∧
    K ≤ 2 ^ (actualBranchCount (max T 54) 0 (((max T 54) + (K - 1) * P) - 25)
              (phaseAlignedPool (max T 54) P K)) := by
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge K
      (cumulativeDiscardCount 0 (((max T 54) + (K - 1) * P) - 25)
        (phaseAlignedPool (max T 54) P K) + 2) with hlt | hge
    · exact Nat.le_of_lt_succ hlt
    · exact False.elim
        (concrete_pool_cumulativeDiscardCount_bound_refutes_periodic_center (K := K) hP hcenter hge)
  · rcases Nat.lt_or_ge
      (2 ^ (actualBranchCount (max T 54) 0 (((max T 54) + (K - 1) * P) - 25)
        (phaseAlignedPool (max T 54) P K))) K with hlt | hge
    · exact False.elim
        (concrete_pool_actualBranchCount_bound_refutes_periodic_center (K := K) hP hcenter hlt)
    · exact hge

/-- Fixed-lag discrepancy sequence `δ(n) = a(n) ⊕ a(n + d)` for a Boolean sequence `a` and lag `d`. -/
def fixedLagDiscrepancy (a : Nat → Bool) (d n : Nat) : Bool :=
  xor (a n) (a (n + d))

/-- `k`-step block XOR of `fixedLagDiscrepancy a d` along `d`-steps:
    `fixedLagXorSum a d n k = ⨁_{j=0}^{k-1} δ(n + j * d)`. -/
def fixedLagXorSum (a : Nat → Bool) (d : Nat) : Nat → Nat → Bool
  | _n, 0 => false
  | n, k + 1 => xor (fixedLagXorSum a d n k) (fixedLagDiscrepancy a d (n + k * d))

/-- **Section 3 Proof-Mined Lemma 35cd (`0 sorry`, Constructive, `0 Classical.choice`) — Fixed-Lag Telescoping XOR Identity & Two-Block Cancellation Under Periodic Discrepancy**:
    1. (`fixedLagXorSum_telescopes`): `⨁_{j=0}^{k-1} (a(n + j d) ⊕ a(n + (j + 1) d)) = a(n) ⊕ a(n + k d)`.
    2. (`fixedLagXorSum_shift_eq_of_common_multiple`): If `δ(n) = a(n) ⊕ a(n + d)` is periodic with
       period `q` from `T_d`, and `M = m * q`, then shifting by `M` leaves every block XOR invariant:
       `fixedLagXorSum a d (n + M) k = fixedLagXorSum a d n k` for all `n ≥ T_d`.
    3. (`fixed_lag_periodic_discrepancy_implies_period_two_mul`): Whenever `M = k * d = m * q` is any
       common multiple of `d` and `q` (including `M = Nat.lcm d q` and `M = q * d`), the two adjacent
       blocks of length `M` cancel, yielding `a (n + 2 * M) = a n` for all `n ≥ T_d`! -/
theorem fixedLagXorSum_telescopes (a : Nat → Bool) (d : Nat) :
    ∀ (k n : Nat), fixedLagXorSum a d n k = xor (a n) (a (n + k * d))
  | 0, n => by
      unfold fixedLagXorSum
      have hid : n + 0 * d = n := by omega
      rw [hid]
      cases a n <;> rfl
  | k + 1, n => by
      unfold fixedLagXorSum fixedLagDiscrepancy
      rw [fixedLagXorSum_telescopes a d k n]
      have hid : n + (k + 1) * d = (n + k * d) + d := by
        rw [Nat.succ_mul]
        omega
      rw [hid]
      cases a n <;> cases a (n + k * d) <;> cases a ((n + k * d) + d) <;> rfl

theorem fixedLagXorSum_shift_eq_of_common_multiple {a : Nat → Bool} {d T_d q M m : Nat}
    (hper : ∀ n, T_d ≤ n → fixedLagDiscrepancy a d (n + q) = fixedLagDiscrepancy a d n)
    (hM_q : M = m * q) :
    ∀ (j n : Nat), T_d ≤ n →
      fixedLagXorSum a d (n + M) j = fixedLagXorSum a d n j
  | 0, _n, _hn => rfl
  | j + 1, n, hn => by
      unfold fixedLagXorSum
      rw [fixedLagXorSum_shift_eq_of_common_multiple hper hM_q j n hn]
      have hidx : (n + M) + j * d = (n + j * d) + m * q := by omega
      rw [hidx]
      have hmul := periodic_mul (f := fixedLagDiscrepancy a d) hper m (n + j * d) (by omega)
      rw [hmul]

theorem fixed_lag_periodic_discrepancy_implies_period_two_mul
    {a : Nat → Bool} {d T_d q M k m : Nat}
    (hper : ∀ n, T_d ≤ n → fixedLagDiscrepancy a d (n + q) = fixedLagDiscrepancy a d n)
    (hM_d : M = k * d) (hM_q : M = m * q) :
    ∀ n : Nat, T_d ≤ n → a (n + 2 * M) = a n := by
  intro n hn
  have hshift := fixedLagXorSum_shift_eq_of_common_multiple hper hM_q k n hn
  rw [fixedLagXorSum_telescopes a d k (n + M), fixedLagXorSum_telescopes a d k n, ← hM_d] at hshift
  have h2M : n + M + M = n + 2 * M := by omega
  rw [h2M] at hshift
  revert hshift
  cases a n <;> cases a (n + M) <;> cases a (n + 2 * M) <;> decide

/-- **Section 3 Proof-Mined Theorem 35ce (`0 sorry`, Constructive, `0 Classical.choice`) — Eventual Periodicity of Fixed-Lag Discrepancy Implies Eventual Periodicity of the Underlying Sequence**:
    Repairs the methodological discussion of Jen's theorem:
    If `δ(n) = a(n) ⊕ a(n + d)` at a fixed positive lag `d > 0` is eventually periodic with positive
    period `q > 0` from onset `T_d`, then `a` itself is eventually periodic from `T_d` with period
    `2 * (q * d)` (and with period `2 * M` for any positive common multiple `M` of `d` and `q`). -/
theorem fixed_lag_periodic_discrepancy_implies_period_two_mul_prod
    {a : Nat → Bool} {d T_d q : Nat}
    (hper : ∀ n, T_d ≤ n → fixedLagDiscrepancy a d (n + q) = fixedLagDiscrepancy a d n) :
    ∀ n : Nat, T_d ≤ n → a (n + 2 * (q * d)) = a n :=
  fixed_lag_periodic_discrepancy_implies_period_two_mul hper rfl (Nat.mul_comm q d)

theorem fixed_lag_periodic_discrepancy_implies_eventuallyPeriodic
    {a : Nat → Bool} {d : Nat} (hd : 0 < d)
    (hdisc : EventuallyPeriodic (fixedLagDiscrepancy a d)) :
    EventuallyPeriodic a := by
  rcases hdisc with ⟨T_d, q, hq, hper⟩
  have hpos : 0 < 2 * (q * d) := by
    have hqd : 0 < q * d := Nat.mul_pos hq hd
    omega
  exact ⟨T_d, 2 * (q * d), hpos,
         fixed_lag_periodic_discrepancy_implies_period_two_mul_prod hper⟩

/-- Fixed-pair temporal discrepancy sequence along spatial column `c`:
    `pairColDiscrepancy c t u s = cell (t + s) c ⊕ cell (u + s) c`. -/
def pairColDiscrepancy (c : Int) (t u s : Nat) : Bool :=
  xor (cell (t + s) c) (cell (u + s) c)

/-- **Section 3 Proof-Mined Theorem 35cf (`0 sorry`, Constructive, `0 Classical.choice`) — Jen Two-Column Exclusion of Eventually Periodic Fixed-Pair Discrepancies in Columns `+1` and `-1` Under `hcenter`**:
    Combines Theorem 35ce (`fixed_lag_periodic_discrepancy_implies_eventuallyPeriodic`) with Jen's
    adjacent-column theorem (`Rule30Jen.not_adjacent`):
    1. (`eventuallyPeriodic_col_of_pairColDiscrepancy_eventuallyPeriodic`): For any column `c : Int`
       and any fixed pair of times `t < u`, if `pairColDiscrepancy c t u` is `EventuallyPeriodic`,
       then the actual column `fun n => cell n c` is `EventuallyPeriodic`.
    2. (`no_fixed_pair_col_plus_one_discrepancy_eventuallyPeriodic_under_hcenter`): Under a `P`-periodic
       center (`0 < P`), for **every** fixed pair `t < u`, the right-neighbor discrepancy sequence
       `pairColDiscrepancy 1 t u` is **never eventually periodic** (`¬ EventuallyPeriodic (pairColDiscrepancy 1 t u)`).
    3. (`no_fixed_pair_col_minus_one_discrepancy_eventuallyPeriodic_under_hcenter`): Under a `P`-periodic
       center (`0 < P`), for **every** fixed pair `t < u`, the left-neighbor discrepancy sequence
       `pairColDiscrepancy (-1) t u` is **never eventually periodic** (`¬ EventuallyPeriodic (pairColDiscrepancy (-1) t u)`). -/
theorem eventuallyPeriodic_col_of_pairColDiscrepancy_eventuallyPeriodic
    (c : Int) {t u : Nat} (htu : t < u)
    (hdisc : EventuallyPeriodic (pairColDiscrepancy c t u)) :
    EventuallyPeriodic (fun n => cell n c) := by
  rcases hdisc with ⟨S0, q, hq, hper⟩
  apply fixed_lag_periodic_discrepancy_implies_eventuallyPeriodic (d := u - t) (by omega)
  refine ⟨t + S0, q, hq, ?_⟩
  intro n hn
  have hstep := hper (n - t) (by omega)
  unfold pairColDiscrepancy at hstep
  unfold fixedLagDiscrepancy
  have h1 : t + (n - t + q) = n + q := by omega
  have h2 : u + (n - t + q) = n + q + (u - t) := by omega
  have h3 : t + (n - t) = n := by omega
  have h4 : u + (n - t) = n + (u - t) := by omega
  rw [h1, h2, h3, h4] at hstep
  exact hstep

theorem no_fixed_pair_col_plus_one_discrepancy_eventuallyPeriodic_under_hcenter
    {T P t u : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (htu : t < u) :
    ¬ EventuallyPeriodic (pairColDiscrepancy 1 t u) := by
  intro hdisc
  have hcol1 : EventuallyPeriodic (fun n => cell n ((0 : Int) + 1)) :=
    eventuallyPeriodic_col_of_pairColDiscrepancy_eventuallyPeriodic 1 htu hdisc
  have hcol0 : EventuallyPeriodic (fun n => cell n 0) := ⟨T, P, hP, hcenter⟩
  exact not_adjacent 0 hcol0 hcol1

theorem no_fixed_pair_col_minus_one_discrepancy_eventuallyPeriodic_under_hcenter
    {T P t u : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (htu : t < u) :
    ¬ EventuallyPeriodic (pairColDiscrepancy (-1) t u) := by
  intro hdisc
  have hcolm1 : EventuallyPeriodic (fun n => cell n (-1)) :=
    eventuallyPeriodic_col_of_pairColDiscrepancy_eventuallyPeriodic (-1) htu hdisc
  have hcol0 : EventuallyPeriodic (fun n => cell n ((-1 : Int) + 1)) := ⟨T, P, hP, hcenter⟩
  exact not_adjacent (-1) hcolm1 hcol0

/-- **Section 3 Proof-Mined Theorem 35cg (`0 sorry`, Constructive, `0 Classical.choice`) — Single-Seed Periodicity Constraint on Center-True Shielding Steps and Zero-Loss Steps per Period**:
    Uses Jen's theorem on `(column -1, column 0)` (`not_adjacent (-1)`) to prove that under any
    hypothetical periodic center (`0 < P`, `T ≤ t0`), **no period block `[t0, t0 + P)` can be all-`true`**:
    1. (`periodic_center_cannot_be_all_true_on_period`): `¬ (∀ r, r < P → cell (t0 + r) 0 = true)`.
    2. (`cumulativeDiscardCount_add`): Exact additivity of `cumulativeDiscardCount` across concatenated
       refinement windows `m1 + m2`. -/
theorem periodic_center_cannot_be_all_true_on_period
    {T P t0 : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht0 : T ≤ t0) :
    ¬ (∀ r : Nat, r < P → cell (t0 + r) 0 = true) := by
  intro hall
  have hconst_true : ∀ t : Nat, t0 ≤ t → cell t 0 = true := by
    intro t ht
    have hdiv := Nat.div_add_mod (t - t0) P
    have hmul := periodic_mul (f := fun s => cell s 0) hcenter
      ((t - t0) / P) (t0 + (t - t0) % P) (by omega)
    have hidx : t0 + (t - t0) % P + (t - t0) / P * P = t := by
      have hcomm := Nat.mul_comm P ((t - t0) / P)
      omega
    rw [hidx] at hmul
    have hmod_lt : (t - t0) % P < P := Nat.mod_lt (t - t0) hP
    exact hmul.trans (hall ((t - t0) % P) hmod_lt)
  have hleft_false : ∀ t : Nat, t0 ≤ t → cell t (-1) = false := by
    intro t ht
    have hstep := cell_left t 0
    have h0_next : cell (t + 1) 0 = true := hconst_true (t + 1) (by omega)
    have h0_curr : cell t 0 = true := hconst_true t ht
    rw [h0_next, h0_curr] at hstep
    exact hstep
  have hper_m1 : EventuallyPeriodic (fun t => cell t (-1)) :=
    ⟨t0, 1, Nat.one_pos, fun t ht => (hleft_false (t + 1) (by omega)).trans (hleft_false t ht).symm⟩
  have hper_0 : EventuallyPeriodic (fun t => cell t ((-1 : Int) + 1)) :=
    ⟨T, P, hP, hcenter⟩
  exact not_adjacent (-1) hper_m1 hper_0

theorem cumulativeDiscardCount_succ (W m : Nat) (L : List Nat) :
    cumulativeDiscardCount W (m + 1) L =
      stepDiscardCount W L + cumulativeDiscardCount (W + 1) m (refinePoolStep W L) := rfl

theorem cumulativeDiscardCount_add :
    ∀ (m1 m2 W : Nat) (L : List Nat),
      cumulativeDiscardCount W (m1 + m2) L =
        cumulativeDiscardCount W m1 L +
          cumulativeDiscardCount (W + m1) m2 (refinePoolSteps W m1 L)
  | 0, m2, W, L => by simp [cumulativeDiscardCount, refinePoolSteps]
  | m1 + 1, m2, W, L => by
      have ih := cumulativeDiscardCount_add m1 m2 (W + 1) (refinePoolStep W L)
      have hid1 : (m1 + 1) + m2 = (m1 + m2) + 1 := by omega
      have hid2 : W + (m1 + 1) = (W + 1) + m1 := by omega
      rw [hid1, hid2, cumulativeDiscardCount_succ W (m1 + m2) L, cumulativeDiscardCount_succ W m1 L]
      dsimp [refinePoolSteps]
      rw [ih, ← Nat.add_assoc]

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1o. Single-Seed Support Bounds on Step Loss & Explicit Right-Refinement Cost (Theorems 35ch–35ci)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Single-seed light-cone zero law on `poolBit`**:
    In the single-seed configuration, every candidate time `t ≤ W` lies strictly outside
    the causal light cone at column `-(W + 1)`, so `poolBit W t = false`. -/
theorem poolBit_eq_false_of_le_width (W t : Nat) (ht : t ≤ W) :
    poolBit W t = false := by
  unfold poolBit
  exact cell_eq_false_of_lt t (-((W + 1 : Nat) : Int)) (by omega)

/-- **Light-cone bound on the `true`-branch size**:
    Because every candidate `t ≤ W` has `poolBit W t = false`, every candidate in the
    `true` filter branch `L.filter (poolBit W)` must lie strictly inside the active
    light cone `W < t`. Hence the `true`-branch size never exceeds the number of
    active-cone candidates `(L.filter (fun t => decide (W < t))).length`. -/
theorem filter_poolBit_true_length_le_activeConeCount (W : Nat) :
    ∀ (L : List Nat),
      (L.filter (poolBit W)).length ≤ (L.filter (fun t => decide (W < t))).length
  | [] => by simp
  | a :: tl => by
      have ih := filter_poolBit_true_length_le_activeConeCount W tl
      by_cases hlt : W < a
      · have hdec : decide (W < a) = true := decide_eq_true hlt
        simp only [List.filter, hdec]
        cases hbit : poolBit W a <;> simp only [List.length] <;> omega
      · have hle : a ≤ W := by omega
        have hbit : poolBit W a = false := poolBit_eq_false_of_le_width W a hle
        have hdec : decide (W < a) = false := decide_eq_false hlt
        simp only [List.filter, hbit, hdec]
        exact ih

/-- **Section 3 Proof-Mined Theorem 35ch (`0 sorry`, Constructive, `0 Classical.choice`) — Single-Seed Light-Cone Constraint on Step Discard & Exact Singleton Retention**:
    Genuine single-seed dynamical constraint on `stepDiscardCount`:
    1. (`stepDiscardCount_le_activeConeCount`): At any width `W`, the single-step candidate loss
       `stepDiscardCount W L` is bounded above by the number of surviving candidates whose causal
       light cone reaches column `-(W + 1)`:
       `stepDiscardCount W L ≤ (L.filter (fun t => decide (W < t))).length`.
       In particular, all candidates `t ≤ W` automatically fall into the `false` branch and cannot
       contribute to the `true` branch.
    2. (`no_split_and_zero_discard_of_all_le_width`): Whenever all candidates in `L` satisfy `t ≤ W`
       (i.e. width `W` has passed the pool's causal support), no split can occur
       (`isActualPoolSplit W L = false`, `poolActuallySplits W L = false`), zero candidates are
       discarded (`stepDiscardCount W L = 0`), and `refinePoolStep W L = L`.
    3. (`nonempty_pool_retains_at_least_one` /
        `concrete_pool_exact_singleton_survival_and_discard_eq_sub_one_under_hcenter`):
       Every nonempty pool `1 ≤ L.length` retains at least `1` candidate after any number of steps
       (`1 ≤ (refinePoolSteps W m L).length`, `cumulativeDiscardCount W m L + 1 ≤ L.length`), so
       under `hcenter` (`0 < P`), the concrete initial pool `L0 := phaseAlignedPool (max T 54) P K`
       with `1 ≤ K` ends at horizon `U - 25` with **exact singleton survival**:
       `(refinePoolSteps 0 (U - 25) L0).length = 1` and
       `cumulativeDiscardCount 0 (U - 25) L0 = K - 1`. -/
theorem stepDiscardCount_le_filter_true_and_false (W : Nat) (L : List Nat) :
    stepDiscardCount W L ≤ (L.filter (poolBit W)).length ∧
    stepDiscardCount W L ≤ (L.filter (fun t => !(poolBit W t))).length := by
  have hsum := filter_bool_length_sum (poolBit W) L
  have h1 := (refinePoolStep_length_add_stepDiscardCount W L).1
  revert h1
  unfold refinePoolStep
  cases hcmp : decide ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length)
  · have hgt : ¬ ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length) :=
      of_decide_eq_false hcmp
    dsimp
    intro h1
    refine ⟨by omega, by omega⟩
  · have hle : (L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length :=
      of_decide_eq_true hcmp
    dsimp
    intro h1
    refine ⟨by omega, by omega⟩

theorem stepDiscardCount_le_activeConeCount (W : Nat) (L : List Nat) :
    stepDiscardCount W L ≤ (L.filter (fun t => decide (W < t))).length :=
  Nat.le_trans (stepDiscardCount_le_filter_true_and_false W L).1
    (filter_poolBit_true_length_le_activeConeCount W L)

theorem no_split_and_zero_discard_of_all_le_width (W : Nat) (L : List Nat)
    (hall : ∀ t : Nat, t ∈ L → t ≤ W) :
    isActualPoolSplit W L = false ∧
    poolActuallySplits W L = false ∧
    stepDiscardCount W L = 0 ∧
    refinePoolStep W L = L := by
  have hpair : ∀ t u : Nat, t ∈ L → u ∈ L → poolBit W t = poolBit W u := by
    intro t u ht hu
    rw [poolBit_eq_false_of_le_width W t (hall t ht),
        poolBit_eq_false_of_le_width W u (hall u hu)]
  have hno_act : poolActuallySplits W L = false :=
    poolActuallySplits_eq_false_of_pairwise_poolBit_eq W L hpair
  have hno_is : isActualPoolSplit W L = false := hno_act
  have hdisc : stepDiscardCount W L = 0 :=
    stepDiscardCount_eq_zero_of_not_isActualPoolSplit W L hno_is
  have href : refinePoolStep W L = L :=
    refinePoolStep_eq_self_of_not_isActualPoolSplit W L hno_is
  exact ⟨hno_is, hno_act, hdisc, href⟩

theorem nonempty_pool_retains_at_least_one :
    ∀ (m W : Nat) (L : List Nat),
      1 ≤ L.length →
      1 ≤ (refinePoolSteps W m L).length ∧
      cumulativeDiscardCount W m L + 1 ≤ L.length
  | 0, _W, L, hlen => by
      simp only [refinePoolSteps, cumulativeDiscardCount, Nat.zero_add]
      exact ⟨hlen, hlen⟩
  | m + 1, W, L, hlen => by
      have hstep := (refinePoolStep_invariants W L).1
      have h1 : 1 ≤ (refinePoolStep W L).length := by omega
      have ih := nonempty_pool_retains_at_least_one m (W + 1) (refinePoolStep W L) h1
      have htele := (cumulativeDiscardCount_telescoping (m + 1) W L).1
      have hge1 : 1 ≤ (refinePoolSteps W (m + 1) L).length := ih.1
      refine ⟨hge1, by omega⟩

theorem concrete_pool_exact_singleton_survival_and_discard_eq_sub_one_under_hcenter {T P K : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hK : 1 ≤ K) :
    let t0 := max T 54
    let U := t0 + (K - 1) * P
    let L0 := phaseAlignedPool t0 P K
    (refinePoolSteps 0 (U - 25) L0).length = 1 ∧
    cumulativeDiscardCount 0 (U - 25) L0 + 1 = K ∧
    cumulativeDiscardCount 0 (U - 25) L0 = K - 1 := by
  dsimp only
  have hlen0 : (phaseAlignedPool (max T 54) P K).length = K :=
    phaseAlignedPool_length (max T 54) P K
  have hge1 := (nonempty_pool_retains_at_least_one (((max T 54) + (K - 1) * P) - 25) 0
    (phaseAlignedPool (max T 54) P K) (by omega)).1
  have hattr := (periodic_center_forces_concrete_pool_almost_total_attrition
    (T := T) (P := P) hP hcenter K).1
  have htele := (cumulativeDiscardCount_telescoping
    (((max T 54) + (K - 1) * P) - 25) 0 (phaseAlignedPool (max T 54) P K)).1
  have heq1 : (refinePoolSteps 0 (max T 54 + (K - 1) * P - 25) (phaseAlignedPool (max T 54) P K)).length = 1 := by
    omega
  have heq2 : cumulativeDiscardCount 0 (max T 54 + (K - 1) * P - 25) (phaseAlignedPool (max T 54) P K) + 1 = K := by
    omega
  exact ⟨heq1, heq2, Nat.eq_sub_of_add_eq heq2⟩

/-- Single-step candidate discard count during right-band majority refinement `refineRightPoolStep`:
    `rightStepDiscardCount W L = |L| - |refineRightPoolStep W L|`. -/
def rightStepDiscardCount (W : Nat) (L : List Nat) : Nat :=
  L.length - (refineRightPoolStep W L).length

/-- Cumulative discarded candidates across `m` right-band refinement steps:
    `D_right = ∑_{j=0}^{m-1} (|R_j| - |R_{j+1}|)`. -/
def rightCumulativeDiscardCount : Nat → Nat → List Nat → Nat
  | _W, 0, _L => 0
  | W, m + 1, L =>
      rightStepDiscardCount W L + rightCumulativeDiscardCount (W + 1) m (refineRightPoolStep W L)

theorem refineRightPoolStep_length_le (W : Nat) (L : List Nat) :
    (refineRightPoolStep W L).length ≤ L.length := by
  have hsum := filter_bool_length_sum (rightPoolBit W) L
  unfold refineRightPoolStep
  cases decide ((L.filter (fun t => !(rightPoolBit W t))).length ≤ (L.filter (rightPoolBit W)).length) <;>
    dsimp <;> omega

theorem rightCumulativeDiscardCount_telescoping :
    ∀ (m W : Nat) (L : List Nat),
      (refineRightPoolSteps W m L).length + rightCumulativeDiscardCount W m L = L.length
  | 0, _W, L => by
      simp [refineRightPoolSteps, rightCumulativeDiscardCount]
  | m + 1, W, L => by
      have hle := refineRightPoolStep_length_le W L
      have ih := rightCumulativeDiscardCount_telescoping m (W + 1) (refineRightPoolStep W L)
      unfold refineRightPoolSteps rightCumulativeDiscardCount rightStepDiscardCount
      omega

/-- **Section 3 Proof-Mined Theorem 35ci (`0 sorry`, Constructive, `0 Classical.choice`) — Explicit Candidate-Loss Accounting for Constructing `RightBandAgree`**:
    Instead of assuming `RightBandAgree` for free, this theorem constructs a right-band-unanimous
    subpool `L_right := refineRightPoolSteps W m L` and accounts for the exact candidate loss
    in both stages:
    1. **Stage 1 (Constructing `RightBandAgree (W + m)` via `refineRightPoolSteps W m L`)**:
       Costs `rightCumulativeDiscardCount W m L = L.length - L_right.length` discarded candidates,
       with majority retention guaranteeing `L.length ≤ 2 ^ m * L_right.length`.
    2. **Stage 2 (Left-Band Refinement `refinePoolSteps W m L_right` under `hcenter`)**:
       Once `L_right` is constructed, running `m` steps of left-band refinement `refinePoolSteps W m L_right`
       incurs **zero** additional splits (`actualSplitCount W m L_right = 0`, `actualBranchCount t0 W m L_right = 0`),
       **zero** additional candidate discards (`cumulativeDiscardCount W m L_right = 0`), leaves the pool
       completely unchanged (`refinePoolSteps W m L_right = L_right`), and establishes full two-sided band
       agreement `RightBandAgree (W + m) t u` for every pair in `L_right`.
    3. **Combined Two-Stage Survival Criterion**:
       The total candidate loss across both stages equals the Stage-1 construction cost alone
       (`rightCumulativeDiscardCount W m L`), so `2 ≤ (refinePoolSteps W m L_right).length` holds
       if and only if `rightCumulativeDiscardCount W m L + 2 ≤ L.length`. -/
theorem constructed_rightBandAgree_candidate_loss_accounting {T P t0 : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht0 : T ≤ t0)
    (m W : Nat) (L : List Nat)
    (halign : ∀ t : Nat, t ∈ L → T ≤ t ∧ t % P = t0 % P)
    (hbandW : ∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u)
    (hrbandW : ∀ t u : Nat, t ∈ L → u ∈ L → RightBandAgree W t u) :
    let L_right := refineRightPoolSteps W m L
    L_right.length + rightCumulativeDiscardCount W m L = L.length ∧
    L.length ≤ 2 ^ m * L_right.length ∧
    actualSplitCount W m L_right = 0 ∧
    actualBranchCount t0 W m L_right = 0 ∧
    cumulativeDiscardCount W m L_right = 0 ∧
    refinePoolSteps W m L_right = L_right ∧
    (∀ t u : Nat, t ∈ L_right → u ∈ L_right → RightBandAgree (W + m) t u) ∧
    (2 ≤ (refinePoolSteps W m L_right).length ↔
      rightCumulativeDiscardCount W m L + 2 ≤ L.length) := by
  dsimp only
  have htele_right := rightCumulativeDiscardCount_telescoping m W L
  have hinv_right := refineRightPoolSteps_invariants m W L
  have halign_right : ∀ t : Nat, t ∈ refineRightPoolSteps W m L → T ≤ t ∧ t % P = t0 % P :=
    fun t ht => halign t (hinv_right.2.1 t ht)
  have hband_right : ∀ t u : Nat, t ∈ refineRightPoolSteps W m L → u ∈ refineRightPoolSteps W m L →
      BandAgree W t u :=
    fun t u ht hu => hbandW t u (hinv_right.2.1 t ht) (hinv_right.2.1 u hu)
  have hrband_right : ∀ t u : Nat, t ∈ refineRightPoolSteps W m L → u ∈ refineRightPoolSteps W m L →
      RightBandAgree (W + m) t u :=
    hinv_right.2.2.2.1 hrbandW
  have hzero_left :=
    actualSplitCount_eq_zero_and_pool_unchanged_of_rightBandAgree
      hcenter ht0 m W (refineRightPoolSteps W m L) halign_right hband_right hrband_right
  have htele_left := (cumulativeDiscardCount_telescoping m W (refineRightPoolSteps W m L)).1
  have hdisc_zero : cumulativeDiscardCount W m (refineRightPoolSteps W m L) = 0 := by
    rw [hzero_left.2.2] at htele_left
    omega
  refine ⟨htele_right, hinv_right.1, hzero_left.1, hzero_left.2.1,
          hdisc_zero, hzero_left.2.2, hrband_right, ?_⟩
  rw [hzero_left.2.2]
  exact ⟨fun _ => by omega, fun _ => by omega⟩

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1p. Active-Cone Bound Audit (`A(W) ≥ |L_W| - 1`), Final `2 → 1` Split Decomposition
--      & Structural Obstruction Target, and Fixed-Lag Recurrence Certificate
--      (`Theorems 35cj–35cm`, `0 sorryAx`, `0 Classical.choice`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

theorem filter_length_eq_of_all_true (p : Nat → Bool) :
    ∀ (L : List Nat), (∀ x : Nat, x ∈ L → p x = true) → (L.filter p).length = L.length
  | [], _hall => rfl
  | a :: tl, hall => by
      have ha : p a = true := hall a (List.Mem.head _)
      have ih := filter_length_eq_of_all_true p tl (fun x hx => hall x (List.Mem.tail a hx))
      simp only [List.filter, ha, List.length, ih]

/-- **Section 3 Proof-Mined Theorem 35cj (`0 sorry`, Constructive, `0 Classical.choice`) — Explicit Test of the Active-Cone Bound Along Sorted `BandAgree W` Pools (`|L| - 1 ≤ A(W)`)**:
    Answers the immediate test of the active-cone bound (`stepDiscardCount W L ≤ A(W)`):
    1. (`activeConeCount_ge_length_sub_one_of_bandAgree_sortedLt`): For any sorted pool `L`
       (`SortedLt L`) of candidate times `≥ 54` satisfying pairwise `BandAgree W`, **at most one**
       candidate in `L` (namely its minimum element `head`) can ever satisfy `t ≤ W + 25` (or `t ≤ W`),
       because any non-minimum candidate `u ∈ tl` satisfies `head < u`, `54 ≤ u`, and `BandAgree W head u`,
       which by `bandAgree_imp_add_twenty_five_lt` forces `W + 25 < u` (and hence `W < u`).
       Consequently, the active-cone count satisfies:
       `L.length - 1 ≤ (L.filter (fun t => decide (W < t))).length`.
    2. (`minority_bound_le_activeConeCount_of_bandAgree_sortedLt`): For every nonempty sorted pool
       `1 ≤ L.length` of times `≥ 54` satisfying pairwise `BandAgree W`, the ordinary minority bound
       is always at least as tight as the active-cone bound:
       `stepDiscardCount W L ≤ L.length / 2 ∧ L.length / 2 ≤ L.length - 1 ∧ L.length - 1 ≤ (L.filter (fun t => decide (W < t))).length`.
    3. (`concrete_trajectory_activeConeCount_ge_length_sub_one_under_hcenter`): Along the concrete
       refinement trajectory `L_W := refinePoolSteps 0 W (phaseAlignedPool (max T 54) P K)` under
       `hcenter` (`0 < P`), at every width `W`, `L_W.length - 1 ≤ (L_W.filter (fun t => decide (W < t))).length`.
       Thus the active-cone bound alone does not reduce the cumulative loss bound below `K - 1`. -/
theorem activeConeCount_ge_length_sub_one_of_bandAgree_sortedLt (W : Nat) :
    ∀ (L : List Nat),
      SortedLt L →
      (∀ t : Nat, t ∈ L → 54 ≤ t) →
      (∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u) →
      L.length - 1 ≤ (L.filter (fun t => decide (W < t))).length
  | [], _hsort, _h54, _hband => by simp
  | a :: tl, hsort, h54, hband => by
      have hall_tl : ∀ u : Nat, u ∈ tl → decide (W < u) = true := by
        intro u hu
        have hau : a < u := hsort.1 u hu
        have hu54 : 54 ≤ u := h54 u (List.Mem.tail a hu)
        have hband_au : BandAgree W a u :=
          hband a u (List.Mem.head _) (List.Mem.tail a hu)
        have hlt25 : W + 25 < u := bandAgree_imp_add_twenty_five_lt hau hu54 hband_au
        exact decide_eq_true (by omega)
      have htl_eq : (tl.filter (fun t => decide (W < t))).length = tl.length :=
        filter_length_eq_of_all_true (fun t => decide (W < t)) tl hall_tl
      simp only [List.length, Nat.add_sub_cancel]
      unfold List.filter
      cases decide (W < a) <;> simp only [List.length, htl_eq] <;> omega

theorem minority_bound_le_activeConeCount_of_bandAgree_sortedLt (W : Nat) (L : List Nat)
    (hlen : 1 ≤ L.length)
    (hsort : SortedLt L)
    (h54 : ∀ t : Nat, t ∈ L → 54 ≤ t)
    (hband : ∀ t u : Nat, t ∈ L → u ∈ L → BandAgree W t u) :
    stepDiscardCount W L ≤ L.length / 2 ∧
    L.length / 2 ≤ L.length - 1 ∧
    L.length - 1 ≤ (L.filter (fun t => decide (W < t))).length := by
  have h2 := (refinePoolStep_length_add_stepDiscardCount W L).2
  have hact := activeConeCount_ge_length_sub_one_of_bandAgree_sortedLt W L hsort h54 hband
  refine ⟨by omega, by omega, hact⟩

theorem concrete_trajectory_activeConeCount_ge_length_sub_one_under_hcenter
    {T P : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (K W : Nat) :
    let L0 := phaseAlignedPool (max T 54) P K
    let LW := refinePoolSteps 0 W L0
    LW.length - 1 ≤ (LW.filter (fun t => decide (W < t))).length := by
  dsimp only
  let t0 := max T 54
  let L0 := phaseAlignedPool t0 P K
  have ht0_T : T ≤ t0 := Nat.le_max_left T 54
  have ht0_54 : 54 ≤ t0 := Nat.le_max_right T 54
  have hsort0 : SortedLt L0 := phaseAlignedPool_sortedLt K t0 P hP
  have halign_weak : ∀ t : Nat, t ∈ L0 → T ≤ t ∧ t % P = t0 % P := by
    intro t ht
    have hb := phaseAlignedPool_mem_bounds_and_mod K t0 P t ht
    exact ⟨Nat.le_trans ht0_T hb.1, hb.2.2⟩
  have hband0 : ∀ a b : Nat, a ∈ L0 → b ∈ L0 → BandAgree 0 a b :=
    fun a b _ha _hb => bandAgree_zero a b
  have hadapt_eq := (actualSplitCount_le_falseCenterCount_and_adaptive_eq
    hcenter ht0_T W 0 L0 halign_weak hband0).1
  have hprog := adaptiveRefinePoolSteps_global_progress_under_hcenter
    hcenter ht0_T W 0 L0 halign_weak
  have hsortW : SortedLt (refinePoolSteps 0 W L0) := by
    rw [← hadapt_eq]
    exact hprog.2.2.2.1 hsort0
  have hinvW := refinePoolSteps_global_horizon_gap_descent W 0 L0
  have h54W : ∀ t : Nat, t ∈ refinePoolSteps 0 W L0 → 54 ≤ t := by
    intro t ht
    have ht0_le : t0 ≤ t := (phaseAlignedPool_mem_bounds_and_mod K t0 P t (hinvW.2.1 t ht)).1
    omega
  have hbandW : ∀ t u : Nat, t ∈ refinePoolSteps 0 W L0 → u ∈ refinePoolSteps 0 W L0 →
      BandAgree W t u := by
    intro t u ht hu
    have hb := hinvW.2.2.1 hband0 t u ht hu
    simpa using hb
  exact activeConeCount_ge_length_sub_one_of_bandAgree_sortedLt
    W (refinePoolSteps 0 W L0) hsortW h54W hbandW

/-- **Section 3 Proof-Mined Theorem 35ck (`0 sorry`, Constructive, `0 Classical.choice`) — Exact `2 → 1` Last-Split Decomposition of Any Trajectory Ending in a Singleton**:
    Formalizes the structural reduction of §4:
    1. (`two_le_refinePoolStep_of_three_le`): If `3 ≤ L.length`, then `2 ≤ (refinePoolStep W L).length`
       (no refinement step can jump directly from `≥ 3` candidates to `1`).
    2. (`singleton_pool_no_split` / `singleton_pool_steps_unchanged`): If `L.length = 1`, then
       `isActualPoolSplit W L = false`, `stepDiscardCount W L = 0`, `refinePoolSteps W m L = L`,
       `actualSplitCount W m L = 0`, and `cumulativeDiscardCount W m L = 0` (a singleton never splits).
    3. (`exists_last_two_to_one_split_of_singleton_final`): Every refinement trajectory
       `refinePoolSteps W m L` starting with `2 ≤ L.length` and ending in a singleton
       `(refinePoolSteps W m L).length = 1` passes through a **last actual split** at some step
       `j < m` where the surviving pool `L_j := refinePoolSteps W j L` has **exact size `2`**
       (`L_j.length = 2`), experiences an actual `2 → 1` split (`isActualPoolSplit (W + j) L_j = true`,
       `stepDiscardCount (W + j) L_j = 1`, `(refinePoolStep (W + j) L_j).length = 1`), and remains
       that exact singleton with `0` splits for all remaining `m - (j + 1)` steps! -/
theorem two_le_refinePoolStep_of_three_le (W : Nat) (L : List Nat) (h3 : 3 ≤ L.length) :
    2 ≤ (refinePoolStep W L).length := by
  have h2 := (refinePoolStep_invariants W L).1
  omega

theorem singleton_pool_no_split (W : Nat) (L : List Nat) (h1 : L.length = 1) :
    isActualPoolSplit W L = false ∧
    poolActuallySplits W L = false ∧
    stepDiscardCount W L = 0 ∧
    refinePoolStep W L = L := by
  have hsum := filter_bool_length_sum (poolBit W) L
  have hno_act : poolActuallySplits W L = false := by
    unfold poolActuallySplits
    cases hd1 : decide (0 < (L.filter (poolBit W)).length)
    · rfl
    · rw [Bool.true_and]
      apply decide_eq_false
      have hpos1 : 0 < (L.filter (poolBit W)).length := of_decide_eq_true hd1
      omega
  have hno_is : isActualPoolSplit W L = false := hno_act
  exact ⟨hno_is, hno_act,
         stepDiscardCount_eq_zero_of_not_isActualPoolSplit W L hno_is,
         refinePoolStep_eq_self_of_not_isActualPoolSplit W L hno_is⟩

theorem singleton_pool_steps_unchanged :
    ∀ (m W : Nat) (L : List Nat),
      L.length = 1 →
      refinePoolSteps W m L = L ∧
      actualSplitCount W m L = 0 ∧
      cumulativeDiscardCount W m L = 0
  | 0, _W, _L, _h1 => ⟨rfl, rfl, rfl⟩
  | m + 1, W, L, h1 => by
      have hstep := singleton_pool_no_split W L h1
      have ih := singleton_pool_steps_unchanged m (W + 1) L h1
      unfold refinePoolSteps actualSplitCount cumulativeDiscardCount
      rw [hstep.1, hstep.2.2.1, hstep.2.2.2]
      dsimp
      exact ⟨ih.1, ih.2.1, by omega⟩

theorem exists_last_two_to_one_split_of_singleton_final :
    ∀ (m W : Nat) (L : List Nat),
      2 ≤ L.length →
      (refinePoolSteps W m L).length = 1 →
      ∃ j : Nat,
        j < m ∧
        (refinePoolSteps W j L).length = 2 ∧
        isActualPoolSplit (W + j) (refinePoolSteps W j L) = true ∧
        stepDiscardCount (W + j) (refinePoolSteps W j L) = 1 ∧
        (refinePoolStep (W + j) (refinePoolSteps W j L)).length = 1 ∧
        refinePoolSteps W m L = refinePoolStep (W + j) (refinePoolSteps W j L) ∧
        actualSplitCount (W + j + 1) (m - (j + 1))
          (refinePoolStep (W + j) (refinePoolSteps W j L)) = 0
  | 0, _W, L, h2, hfinal => by
      simp [refinePoolSteps] at hfinal
      omega
  | m + 1, W, L, h2, hfinal => by
      have hge1 : 1 ≤ (refinePoolStep W L).length := by
        have hstep := (refinePoolStep_invariants W L).1
        omega
      rcases Nat.lt_or_ge (refinePoolStep W L).length 2 with hlt2 | hge2
      · have heq1 : (refinePoolStep W L).length = 1 := by omega
        have hlen2 : L.length = 2 := by
          rcases Nat.lt_or_ge L.length 3 with hlt3 | hge3
          · omega
          · have h2' := two_le_refinePoolStep_of_three_le W L hge3
            omega
        have hdisc1 : stepDiscardCount W L = 1 := by
          have hadd := (refinePoolStep_length_add_stepDiscardCount W L).1
          omega
        have hsplit : isActualPoolSplit W L = true := by
          cases hsp : isActualPoolSplit W L
          · have hz := stepDiscardCount_eq_zero_of_not_isActualPoolSplit W L hsp
            omega
          · rfl
        have hsing := singleton_pool_steps_unchanged m (W + 1) (refinePoolStep W L) heq1
        refine ⟨0, Nat.zero_lt_succ m, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [refinePoolSteps] using hlen2
        · simpa [refinePoolSteps] using hsplit
        · simpa [refinePoolSteps] using hdisc1
        · simpa [refinePoolSteps] using heq1
        · simpa [refinePoolSteps] using hsing.1
        · simpa [refinePoolSteps] using hsing.2.1
      · have ih := exists_last_two_to_one_split_of_singleton_final
          m (W + 1) (refinePoolStep W L) hge2 hfinal
        rcases ih with ⟨j, hjm, hlen2, hsplit, hdisc1, heq1, hfinal_eq, hrem0⟩
        have hid1 : W + (j + 1) = (W + 1) + j := by omega
        have hid3 : (m + 1) - (j + 1 + 1) = m - (j + 1) := by omega
        refine ⟨j + 1, Nat.succ_lt_succ hjm, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [refinePoolSteps] using hlen2
        · rw [hid1]
          simpa [refinePoolSteps] using hsplit
        · rw [hid1]
          simpa [refinePoolSteps] using hdisc1
        · rw [hid1]
          simpa [refinePoolSteps] using heq1
        · rw [hid1]
          simpa [refinePoolSteps] using hfinal_eq
        · rw [hid1, hid3]
          simpa [refinePoolSteps] using hrem0

theorem eq_pair_of_length_eq_two_of_sortedLt (L : List Nat)
    (hlen : L.length = 2) (hsort : SortedLt L) :
    ∃ t u : Nat, L = [t, u] ∧ t < u := by
  cases L with
  | nil => cases hlen
  | cons t tl =>
      cases tl with
      | nil => cases hlen
      | cons u tl2 =>
          cases tl2 with
          | nil =>
              have htu : t < u := hsort.1 u (List.Mem.head _)
              exact ⟨t, u, rfl, htu⟩
          | cons w tl3 =>
              cases hlen

theorem poolBit_ne_of_isActualPoolSplit_pair (W t u : Nat)
    (hsplit : isActualPoolSplit W [t, u] = true) :
    poolBit W t ≠ poolBit W u := by
  intro heq
  have hpair : ∀ a b : Nat, a ∈ [t, u] → b ∈ [t, u] → poolBit W a = poolBit W b := by
    intro a b ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact heq
    · exact heq.symm
    · rfl
  have hno : poolActuallySplits W [t, u] = false :=
    poolActuallySplits_eq_false_of_pairwise_poolBit_eq W [t, u] hpair
  have hno_is : isActualPoolSplit W [t, u] = false := hno
  rw [hsplit] at hno_is
  contradiction

/-- **Section 3 Proof-Mined Theorem 35cl (`0 sorry`, Constructive, `0 Classical.choice`) — Structural Anatomy of the Final `2 → 1` Split Under `hcenter` & Direct Obstruction Reduction**:
    Applies Theorem 35ck to the concrete initial pool `L0 := phaseAlignedPool (max T 54) P K` (`2 ≤ K`)
    under a `P`-periodic center (`0 < P`):
    1. (`concrete_pool_last_two_to_one_split_under_hcenter`): Extracts the exact last `2 → 1` split
       step `j < U - 25` and the unique surviving two-element pool `refinePoolSteps 0 j L0 = [t, u]`
       (`t < u`), proving simultaneously:
       - `BandAgree j t u` holds with `j + 25 < u` (`j ≤ u - 26 ≤ U - 26`),
       - **Accumulated False-Center Agreement**: At every earlier step `d < j` with
         `cell (t + d) 0 = false`, `cell (t + d) (-1) = cell (u + d) (-1)` and
         `cell (t + d) 1 = cell (u + d) 1`,
       - **Final `2 → 1` Collision & Right-Cone Discrepancy Origin**: At step `j`,
         `BandCollision T P j t u` holds with `cell (t + j) 0 = false`,
         `cell (t + j) (-1) ≠ cell (u + j) (-1)`, `cell (t + j) 1 ≠ cell (u + j) 1`, and there exists
         a minimal right-band discrepancy depth `r ≤ j` (`RightBandAgree r t u ∧ cell t (r + 1) ≠ cell u (r + 1)`),
       - **Next-Step Center XOR Self-Symmetry**:
         `cell (t + j + 1) 0 = xor (cell (t + j) (-1)) (cell (t + j) 1) ∧ cell (u + j + 1) 0 = xor (cell (u + j) (-1)) (cell (u + j) 1)`.
    2. (`obstruction_to_last_two_to_one_split_refutes_periodic_center`): Any structural theorem that
       prevents the final `2 → 1` split of `refinePoolSteps 0 j L0 = [t, u]` (equivalently, forces
       `BandAgree (j + 1) t u` or `cell (t + j) 1 = cell (u + j) 1` on the last surviving pair `[t, u]`)
       immediately refutes `hcenter` (`False`)! -/
theorem concrete_pool_last_two_to_one_split_under_hcenter {T P K : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hK : 2 ≤ K) :
    let t0 := max T 54
    let U := t0 + (K - 1) * P
    let L0 := phaseAlignedPool t0 P K
    ∃ j t u : Nat,
      j < U - 25 ∧
      refinePoolSteps 0 j L0 = [t, u] ∧
      t ∈ L0 ∧ u ∈ L0 ∧
      t0 ≤ t ∧ t < u ∧ u ≤ U ∧ t % P = u % P ∧
      BandAgree j t u ∧
      j + 25 < u ∧
      (∀ d : Nat, d < j → cell (t + d) 0 = false →
        cell (t + d) (-1) = cell (u + d) (-1) ∧ cell (t + d) 1 = cell (u + d) 1) ∧
      BandCollision T P j t u ∧
      cell (t + j) 0 = false ∧
      cell (t + j) (-1) ≠ cell (u + j) (-1) ∧
      cell (t + j) 1 ≠ cell (u + j) 1 ∧
      cell (t + j + 1) 0 = xor (cell (t + j) (-1)) (cell (t + j) 1) ∧
      cell (u + j + 1) 0 = xor (cell (u + j) (-1)) (cell (u + j) 1) ∧
      (∃ r : Nat, r ≤ j ∧ RightBandAgree r t u ∧
        cell t (((r + 1 : Nat) : Int)) ≠ cell u (((r + 1 : Nat) : Int))) ∧
      actualSplitCount (j + 1) ((U - 25) - (j + 1)) (refinePoolStep j [t, u]) = 0 := by
  dsimp only
  let t0 := max T 54
  let U := t0 + (K - 1) * P
  let L0 := phaseAlignedPool t0 P K
  have ht0_T : T ≤ t0 := Nat.le_max_left T 54
  have ht0_54 : 54 ≤ t0 := Nat.le_max_right T 54
  have hlen0 : L0.length = K := phaseAlignedPool_length t0 P K
  have hsort0 : SortedLt L0 := phaseAlignedPool_sortedLt K t0 P hP
  have hsing := (concrete_pool_exact_singleton_survival_and_discard_eq_sub_one_under_hcenter
    (T := T) (P := P) (K := K) hP hcenter (by omega)).1
  have hlast := exists_last_two_to_one_split_of_singleton_final
    (U - 25) 0 L0 (by omega) hsing
  rcases hlast with ⟨j, hj_lt, hlen2, hsplit, _hdisc1, _heq1, _hfinal_eq, hrem0⟩
  have halign_weak : ∀ s : Nat, s ∈ L0 → T ≤ s ∧ s % P = t0 % P := by
    intro s hs
    have hb := phaseAlignedPool_mem_bounds_and_mod K t0 P s hs
    exact ⟨Nat.le_trans ht0_T hb.1, hb.2.2⟩
  have hband0 : ∀ a b : Nat, a ∈ L0 → b ∈ L0 → BandAgree 0 a b :=
    fun a b _ha _hb => bandAgree_zero a b
  have hadapt_eq := (actualSplitCount_le_falseCenterCount_and_adaptive_eq
    hcenter ht0_T j 0 L0 halign_weak hband0).1
  have hprog := adaptiveRefinePoolSteps_global_progress_under_hcenter
    hcenter ht0_T j 0 L0 halign_weak
  have hsort_j : SortedLt (refinePoolSteps 0 j L0) := by
    rw [← hadapt_eq]
    exact hprog.2.2.2.1 hsort0
  obtain ⟨t, u, hpair_eq, htu⟩ :=
    eq_pair_of_length_eq_two_of_sortedLt (refinePoolSteps 0 j L0) hlen2 hsort_j
  have hinv_j := refinePoolSteps_global_horizon_gap_descent j 0 L0
  have ht_in_j : t ∈ refinePoolSteps 0 j L0 := by
    rw [hpair_eq]
    exact List.Mem.head _
  have hu_in_j : u ∈ refinePoolSteps 0 j L0 := by
    rw [hpair_eq]
    exact List.Mem.tail t (List.Mem.head _)
  have ht_L0 : t ∈ L0 := hinv_j.2.1 t ht_in_j
  have hu_L0 : u ∈ L0 := hinv_j.2.1 u hu_in_j
  have ht_b := phaseAlignedPool_mem_bounds_and_mod K t0 P t ht_L0
  have hu_b := phaseAlignedPool_mem_bounds_and_mod K t0 P u hu_L0
  have ht_T : T ≤ t := Nat.le_trans ht0_T ht_b.1
  have hu_T : T ≤ u := Nat.le_trans ht0_T hu_b.1
  have hmod_tu : t % P = u % P := ht_b.2.2.trans hu_b.2.2.symm
  have hband_j : BandAgree j t u := by
    have hb := hinv_j.2.2.1 hband0 t u ht_in_j hu_in_j
    simpa using hb
  have hj25_lt : j + 25 < u :=
    bandAgree_imp_add_twenty_five_lt htu (by omega) hband_j
  have haccum : ∀ d : Nat, d < j → cell (t + d) 0 = false →
      cell (t + d) (-1) = cell (u + d) (-1) ∧ cell (t + d) 1 = cell (u + d) 1 := by
    intro d hd hfalse_d
    have hwin_m1 := (bandAgree_iff_col_minus_one_sameWindow
      hcenter ht_T hu_T hmod_tu j).mp hband_j
    have hm1 : cell (t + d) (-1) = cell (u + d) (-1) := hwin_m1 d hd
    have hp1 : cell (t + d) 1 = cell (u + d) 1 :=
      bandAgree_forces_col_plus_one_eq_at_center_false
        hcenter ht_T hu_T hmod_tu hband_j hd hfalse_d
    exact ⟨hm1, hp1⟩
  have hsplit_pair : isActualPoolSplit j [t, u] = true := by
    have hid : 0 + j = j := Nat.zero_add j
    rw [hid, hpair_eq] at hsplit
    exact hsplit
  have hne_edge : cell t (-((j + 1 : Nat) : Int)) ≠ cell u (-((j + 1 : Nat) : Int)) :=
    poolBit_ne_of_isActualPoolSplit_pair j t u hsplit_pair
  have hcoll : BandCollision T P j t u :=
    ⟨ht_T, hu_T, hmod_tu, hband_j, hne_edge⟩
  have hrefl := bandCollision_forces_center_false_and_col_plus_one_discrepancy hcenter hcoll
  have hc_t : cell (t + j) 0 = false := hrefl.2.2.1.1
  have hc_u : cell (u + j) 0 = false := hrefl.2.2.1.2
  have hxor_t : cell (t + j + 1) 0 = xor (cell (t + j) (-1)) (cell (t + j) 1) := by
    have hstep := cell_succ_zero_eq_rule (t + j)
    rw [hstep, hc_t]
    cases cell (t + j) (-1) <;> cases cell (t + j) 1 <;> rfl
  have hxor_u : cell (u + j + 1) 0 = xor (cell (u + j) (-1)) (cell (u + j) 1) := by
    have hstep := cell_succ_zero_eq_rule (u + j)
    rw [hstep, hc_u]
    cases cell (u + j) (-1) <;> cases cell (u + j) 1 <;> rfl
  have horig := compensating_discrepancy_forces_earlier_right_band_discrepancy hcenter hcoll
  rcases horig with ⟨r, hr_le, hr_agree, _hr_band, hr_ne⟩
  have hrem0' : actualSplitCount (j + 1) ((U - 25) - (j + 1)) (refinePoolStep j [t, u]) = 0 := by
    have hid1 : 0 + j = j := Nat.zero_add j
    rw [hid1, hpair_eq] at hrem0
    exact hrem0
  exact ⟨j, t, u, hj_lt, hpair_eq, ht_L0, hu_L0, ht_b.1, htu, hu_b.2.1, hmod_tu,
         hband_j, hj25_lt, haccum, hcoll, hc_t, hrefl.2.1, hrefl.2.2.2.1,
         hxor_t, hxor_u, ⟨r, hr_le, hr_agree, hr_ne⟩, hrem0'⟩

theorem obstruction_to_last_two_to_one_split_refutes_periodic_center {T P K : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hK : 2 ≤ K)
    (hObstruct : ∀ (j t u : Nat),
      j < ((max T 54) + (K - 1) * P) - 25 →
      refinePoolSteps 0 j (phaseAlignedPool (max T 54) P K) = [t, u] →
      t < u →
      BandAgree j t u →
      BandAgree (j + 1) t u ∨ cell (t + j) 1 = cell (u + j) 1) :
    False := by
  obtain ⟨j, t, u, hj_lt, hpair_eq, _ht_L0, _hu_L0, _ht0_le, htu, _hu_le, _hmod,
          hband_j, _hj25_lt, _haccum, hcoll, _hc_t, _hne_m1, hne_p1, _hxor_t, _hxor_u,
          _horig, _hrem0⟩ :=
    concrete_pool_last_two_to_one_split_under_hcenter hP hcenter hK
  have hobs := hObstruct j t u hj_lt hpair_eq htu hband_j
  rcases hobs with hband_succ | heq1
  · exact hcoll.2.2.2.2 (hband_succ j (Nat.lt_succ_self j))
  · exact hne_p1 heq1

/-- Explicit 4-component specification for the Fixed-Lag Discrepancy Route (§5):
    packages (1) fixed positive lag `d = u - t > 0` (`t < u`), (2) positive discrepancy period `q > 0`,
    (3) explicit onset `S0 : Nat`, and (4) all-offsets recurrence of `pairColDiscrepancy c t u`
    for `c = 1` or `c = -1`. -/
structure FixedLagRecurrenceCertificate : Type where
  t : Nat
  u : Nat
  q : Nat
  S0 : Nat
  htu : t < u
  hq : 0 < q
  recurrence :
    (∀ s : Nat, S0 ≤ s → pairColDiscrepancy 1 t u (s + q) = pairColDiscrepancy 1 t u s) ∨
    (∀ s : Nat, S0 ≤ s → pairColDiscrepancy (-1) t u (s + q) = pairColDiscrepancy (-1) t u s)

/-- **Section 3 Proof-Mined Theorem 35cm (`0 sorry`, Constructive, `0 Classical.choice`) — Fixed-Lag Recurrence Certificate Audit & Immediate Jen Contradiction Under `hcenter`**:
    Formalizes the 4-component fixed-lag recurrence boundary of §5: any `FixedLagRecurrenceCertificate`
    under a hypothetical `P`-periodic center (`0 < P`) immediately yields `False` via
    `no_fixed_pair_col_plus_one_discrepancy_eventuallyPeriodic_under_hcenter` or
    `no_fixed_pair_col_minus_one_discrepancy_eventuallyPeriodic_under_hcenter`. -/
theorem fixed_lag_recurrence_certificate_refutes_periodic_center {T P : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (cert : FixedLagRecurrenceCertificate) :
    False := by
  rcases cert.recurrence with hrec1 | hrecm1
  · exact no_fixed_pair_col_plus_one_discrepancy_eventuallyPeriodic_under_hcenter
      hP hcenter cert.htu ⟨cert.S0, cert.q, cert.hq, hrec1⟩
  · exact no_fixed_pair_col_minus_one_discrepancy_eventuallyPeriodic_under_hcenter
      hP hcenter cert.htu ⟨cert.S0, cert.q, cert.hq, hrecm1⟩


-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §2. Section 3 Modular Error Connector Manifest (`section3ErrorConnectorManifest`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Modular error connector manifest for **Section 3** (`GeneralPeriod_Routes.lean`,
    `Rule30FiniteBand.lean`, `Rule30PredictiveWindow.lean`, `BlockTree_BoundaryClosure.lean`). -/
def section3ErrorConnectorManifest : SectionErrorConnectorManifest where
  sectionId   := "SECTION-3-GENERAL-PERIOD-AND-BLOCK-TREE"
  sectionName := "General Period (P ≥ 3), Finite-Band Collisions, & Block-Tree Boundary Closure"
  targetGoal  := "Rule30Prize.Problem1"
  nodes :=
    [ { nodeId       := "S3-N1-BlockTreeBoundaryExactSemantics"
        sectionId    := "SECTION-3"
        gateState    := .provedClosed
        reads        := ["r30", "Rule30Jen.step"]
        writes       := ["stepBoundaryBlock_matches_global", "internal_block_alone_not_closed"]
        warningClass := .blockTreeBoundaryGap
        exactGist    := "Proved (0 sorryAx): BoundaryAugmentedBlock W matches global step and Wolfram 00000 vs 10000 proves boundary necessity." },
      { nodeId       := "S3-N2-LeftOpenRightShieldedDichotomy"
        sectionId    := "SECTION-3"
        gateState    := .provedClosed
        reads        := ["stepBoundaryBlock"]
        writes       := ["stepBoundaryBlock_left_always_open", "stepBoundaryBlock_right_closed_of_last_true", "shrunkInteriorTwoSteps_completely_closed"]
        warningClass := .blockTreeBoundaryGap
        exactGist    := "Proved (0 sorryAx): Left boundary always open (1 bit/step); right boundary closes iff rightmost cell is true (1-shielding)." },
      { nodeId       := "S3-N3-WellFoundedRankCertificateSoundness"
        sectionId    := "SECTION-3"
        gateState    := .provedClosed
        reads        := ["Nat.strong_induction_on"]
        writes       := ["no_admissible_state_of_strict_rank_descent", "problem1_of_block_tree_decreasing_rank"]
        warningClass := .blockTreeBoundaryGap
        exactGist    := "Proved (0 sorryAx): Any BlockTreeDescentCertificate with strictly decreasing Nat rank discharges Problem1." },
      { nodeId       := "S3-N4-RouteG1b-CausalSubConeExclusion"
        sectionId    := "SECTION-3"
        gateState    := .boundaryGated
        reads        := ["collision_under_center_period", "collision_requires_outer_reach"]
        writes       := ["center_not_eventually_period_ge_three_via_route_g1b"]
        warningClass := .branchDuckingFallback
        exactGist    := "Proved (0 sorryAx) reduction from no_band_collision_within_causal_subcone to ¬eventuallyPeriodic (P ≥ 3)." },
      { nodeId       := "S3-N5-BoundedCollisionRefinementOperator"
        sectionId    := "SECTION-3"
        gateState    := .openObstruction
        reads        := ["problem1_of_bounded_collision_refinement", "pigeonhole_band_state_bound"]
        writes       := ["route_g4_bounded_collision_refinement"]
        warningClass := .unsolvedGoals
        exactGist    := "Open obstruction: construct uniform horizon H or BlockTreeDescentCertificate rank for general period P ≥ 3." } ]
  crossPath :=
    { src := "BlockTree_BoundaryClosure.stepBoundaryBlock_right_closed_of_last_true"
      mid := "BlockTree_BoundaryClosure.problem1_of_block_tree_decreasing_rank"
      dst := "Rule30Prize.Problem1" }

/-- **Section 3 Error Connector Accounting Theorem (`0 sorry`)**:
    Verifies that `section3ErrorConnectorManifest` has `3` proved closed nodes (`+1`),
    `1` boundary-gated node (`0`), and `1` exact open obstruction node (`-1`). -/
theorem section3ErrorConnectorManifest_counts :
    section3ErrorConnectorManifest.provedCount = 3 ∧
    section3ErrorConnectorManifest.boundaryGatedCount = 1 ∧
    section3ErrorConnectorManifest.openObstructionCount = 1 := by
  decide

#print axioms shrunkInteriorTwoSteps_completely_closed
#print axioms block_shrinkage_width_formula
#print axioms pigeonhole_band_state_bound
#print axioms rule_left_bijective_iff
#print axioms pigeonhole_phase_aligned_band_agreement
#print axioms bandAgree_succ_shrink_step
#print axioms bandAgree_outer_inflow_iff_next_edge
#print axioms bandAgree_cone_shrink_steps
#print axioms bandAgree_implies_col_minus_one_sameWindow
#print axioms periodic_center_eq_of_phase_aligned
#print axioms bandAgree_cone_shrink_phase_aligned
#print axioms outer_inflow_multi_step_edge_iff
#print axioms phase_aligned_window_continuation_iff_outer_inflow
#print axioms bandAgree_iff_col_minus_one_sameWindow
#print axioms periodic_center_forces_simultaneous_inflow_and_window_branching
#print axioms subcone_window_match_supplies_infinite_continuation_and_refutes_period
#print axioms exterior_discrepancy_beyond_support_refutes_period
#print axioms subcone_window_match_or_discrepancy_refutes_period
#print axioms center_not_eventually_period_ge_three_of_subcone_witness
#print axioms reconstruct_shift_offset
#print axioms reconstruct_at_time_eq_cell
#print axioms right_neighbor_sameWindow_forces_left_cell_eq
#print axioms right_neighbor_sameWindow_implies_bandAgree_and_left_sameWindow
#print axioms bandCollision_forces_not_right_neighbor_sameWindow
#print axioms subcone_right_neighbor_window_match_refutes_period
#print axioms no_subcone_bandAgree_or_window_match_for_any_phase_aligned_pair
#print axioms active_cone_annulus_true_witness_of_bandAgree_t
#print axioms bandClosed_iff_phaseAlignedPredictiveWindow
#print axioms no_phaseAlignedPredictiveWindow_under_center_period
#print axioms subcone_witness_of_any_section3_route
#print axioms shrunkInteriorSteps_zero_one_two
#print axioms exists_minimal_discrepancy_of_not_bandAgree
#print axioms every_phase_aligned_pair_yields_subcone_bandCollision
#print axioms explicit_horizon_bounded_collision_under_center_period
#print axioms monotoneBoundedCollision_lt_horizon
#print axioms blockTreeDescentCertificate_of_bounded_collision_refinement
#print axioms problem1_via_block_tree_collision_refinement_certificate
#print axioms no_admissible_state_below_rank_ge_three
#print axioms center_not_eventually_period_ge_three_of_generalPeriodBlockTreeCertificate
#print axioms nonempty_generalPeriodBlockTreeCertificate_iff_subcone_witness
#print axioms generalPeriodBlockTreeCertificate_of_period_ge_three_refinement
#print axioms cell_first_left_subdiag
#print axioms cell_second_left_subdiag
#print axioms periodic_reconstruct_first_and_second_subdiag
#print axioms not_bandAgree_pred_of_lt_pred
#print axioms sharpened_subcone_bandCollision_of_period_ge_two
#print axioms cell_third_left_subdiag_neg_step
#print axioms cell_third_left_subdiag_step_two
#print axioms cell_three_zero_eq_true
#print axioms cell_third_left_subdiag_closed_form
#print axioms cell_fourth_left_subdiag_true
#print axioms cell_fifth_left_subdiag_closed_form
#print axioms cell_sixth_left_subdiag_closed_form
#print axioms not_bandAgree_sub_four_of_lt_sub_four
#print axioms cell_seventh_left_subdiag_false_of_pos
#print axioms sharpened_subcone_bandCollision_of_lt_sub_four
#print axioms cell_eighth_left_subdiag_step_xor
#print axioms cell_eighth_left_subdiag_step_four
#print axioms cell_eighth_left_subdiag_step_two_neg
#print axioms cell_eighth_left_subdiag_closed_form_mod_four
#print axioms cell_third_fifth_sixth_subdiag_odd_period_inversion
#print axioms cell_eighth_subdiag_mod_four_two_period_inversion
#print axioms not_bandAgree_sub_four_of_lt_of_ge_eight
#print axioms universal_sharpened_subcone_bandCollision_of_ge_eight
#print axioms cell_seven_zero_and_eight_zero
#print axioms cell_seventh_left_subdiag_false
#print axioms cell_eighth_left_subdiag_closed_form
#print axioms cell_ninth_left_subdiag_true
#print axioms not_bandAgree_sub_nine_of_lt_sub_nine
#print axioms sharpened_subcone_bandCollision_of_lt_sub_nine
#print axioms cell_tenth_left_subdiag_succ_eq_eighth
#print axioms cell_tenth_left_subdiag_closed_form
#print axioms cell_eleventh_left_subdiag_closed_form
#print axioms cell_twelfth_left_subdiag_mod_four_three
#print axioms cell_twelfth_left_subdiag_closed_form_of_ge_three
#print axioms not_bandAgree_sub_nine_of_lt_of_ge_fifteen
#print axioms universal_sharpened_subcone_bandCollision_of_ge_fifteen
#print axioms subdiag_step_eq_rule
#print axioms subdiagPeriodic_mono_and_double
#print axioms synchronizing_subdiag_period_preservation
#print axioms all_zero_subdiag_period_doubling
#print axioms subdiag_step_two_period_doubling
#print axioms every_left_subdiag_eventually_two_pow_periodic
#print axioms subdiag_period_preserved_or_half_period_antiperiodic
#print axioms no_consecutive_subdiag_period_doubling
#print axioms every_left_subdiag_eventually_two_pow_half_periodic
#print axioms every_left_subdiag_eventually_two_pow_div_two_periodic
#print axioms exists_lt_true_or_all_false
#print axioms subdiagPeriodic_shift_mul
#print axioms subdiag_step_two_explicit_onset
#print axioms subdiagPeriodic_explicit_onset_two_pow
#print axioms no_consecutive_subdiag_period_doubling_explicit_onset
#print axioms subdiagPeriodic_explicit_onset_two_pow_div_two
#print axioms subdiagPeriodic_all_ge_of_window_eq
#print axioms subdiagPeriodic_exists_true_in_window
#print axioms bandAgree_forces_subdiag_eq_on_segment
#print axioms bandAgree_forces_exterior_subdiag_false_on_segment
#print axioms not_bandAgree_of_periodic_subdiag_true_witness
#print axioms subdiagPeriodic_two_pow_mul
#print axioms subdiagPeriodic_common_period_of_le
#print axioms bandAgree_synchronizes_subdiag_pair_forever
#print axioms not_bandAgree_of_subdiag_pair_discrepancy
#print axioms cell_thirteenth_left_subdiag_closed_form_of_ge_three
#print axioms cell_fourteenth_left_subdiag_closed_form_of_ge_six
#print axioms cell_twelfth_or_thirteenth_left_subdiag_true_of_ge_sixteen
#print axioms not_bandAgree_sub_twelve_of_lt_sub_thirteen
#print axioms bandCollision_of_periodic_subdiag_true_witness
#print axioms bandCollision_of_subdiag_pair_discrepancy
#print axioms bandAgree_or_exists_minimal_discrepancy
#print axioms cell_fifteenth_left_subdiag_closed_form_of_ge_six
#print axioms cell_fifteenth_eq_eighth_and_neg_fourteenth_of_ge_six
#print axioms cell_sixteenth_left_subdiag_closed_form_of_ge_eight
#print axioms cell_fourteenth_or_sixteenth_left_subdiag_true_of_ge_twenty_four
#print axioms not_bandAgree_sub_fourteen_of_lt_sub_sixteen
#print axioms all_zero_subdiag_forces_parent_shift_eq
#print axioms parent_shift_eq_annihilates_subdiag_to_false
#print axioms all_zero_subdiag_latches_plus_two_to_true
#print axioms strict_period_doubling_forces_all_true_and_neg_shift
#print axioms cell_second_left_subdiag_all
#print axioms no_three_step_subdiag_period_doubling_explicit_onset
#print axioms subdiagPeriodic_explicit_onset_two_pow_div_three
#print axioms subdiagPeriodic_common_period_of_le_div_three
#print axioms bandAgree_synchronizes_subdiag_pair_forever_div_three
#print axioms not_bandAgree_of_subdiag_pair_discrepancy_div_three
#print axioms bandCollision_of_subdiag_pair_discrepancy_div_three
#print axioms strict_period_doubling_half_period_antiperiodic
#print axioms strict_period_doubling_plus_five_and_six_periodic
#print axioms subdiag_step_one_keep_or_five_lock
#print axioms no_five_step_subdiag_period_doubling_explicit_onset
#print axioms subdiagPeriodic_explicit_onset_two_pow_div_five
#print axioms subdiagPeriodic_common_period_of_le_div_five
#print axioms bandAgree_synchronizes_subdiag_pair_forever_div_five
#print axioms not_bandAgree_of_subdiag_pair_discrepancy_div_five
#print axioms bandCollision_of_subdiag_pair_discrepancy_div_five
#print axioms cell_seventeenth_left_subdiag_closed_form_of_ge_eight
#print axioms cell_eighteenth_left_subdiag_closed_form_of_ge_ten
#print axioms cell_nineteenth_left_subdiag_closed_form_of_ge_eleven
#print axioms cell_twentieth_left_subdiag_closed_form_of_ge_eleven
#print axioms cell_nineteenth_or_twentieth_left_subdiag_true_of_ge_thirty_one
#print axioms not_bandAgree_sub_nineteen_of_lt_sub_twenty
#print axioms cell_twenty_first_left_subdiag_closed_form_of_ge_twelve
#print axioms cell_twenty_second_left_subdiag_closed_form_of_ge_twelve
#print axioms cell_twenty_third_left_subdiag_closed_form_of_ge_thirteen
#print axioms cell_twenty_fourth_left_subdiag_closed_form_of_ge_fourteen
#print axioms cell_twenty_fifth_left_subdiag_closed_form_of_ge_fifteen
#print axioms cell_twenty_sixth_left_subdiag_closed_form_of_ge_fifteen
#print axioms cell_twenty_seventh_left_subdiag_closed_form_of_ge_fifteen
#print axioms cell_twenty_eighth_left_subdiag_false_of_ge_fifteen
#print axioms cell_twenty_ninth_left_subdiag_step_four_neg_of_ge_fifteen
#print axioms cell_thirtieth_left_subdiag_true_of_ge_twenty
#print axioms not_bandAgree_sub_thirty_of_lt_sub_thirty
#print axioms sharpened_subcone_bandCollision_of_lt_sub_thirty
#print axioms cell_twenty_first_or_twenty_second_left_subdiag_true_of_ge_thirty_four
#print axioms not_bandAgree_sub_twenty_one_of_lt_sub_twenty_two
#print axioms cell_twenty_fifth_or_twenty_sixth_left_subdiag_true_of_ge_forty_one
#print axioms not_bandAgree_sub_twenty_five_of_lt_sub_twenty_six
#print axioms cell_subdiag_eq_subdiagMod4Spec_of_ge_twenty
#print axioms bandAgree_eval_subdiag_eq
#print axioms bandAgree_forces_subdiagMod4Spec_mod_eq
#print axioms witnessSubdiag25_spec
#print axioms not_bandAgree_sub_twenty_five_of_le_twenty_five
#print axioms not_bandAgree_sub_twenty_five_of_ne_twenty_six
#print axioms universal_not_bandAgree_sub_twenty_one_of_lt_of_ge_fifty
#print axioms universal_sharpened_subcone_bandCollision_sub_twenty_one_of_ge_fifty
#print axioms cell_twenty_ninth_left_subdiag_step_one_of_ge_fifteen
#print axioms cell_thirty_first_left_subdiag_eq_neg_shift_twenty_ninth_of_ge_twenty
#print axioms subdiagPeriodic_twenty_nine_to_thirty_three_period_eight
#print axioms not_bandAgree_sub_twenty_five_of_eq_twenty_six
#print axioms universal_not_bandAgree_sub_twenty_five_of_lt_of_ge_fifty_four
#print axioms universal_sharpened_subcone_bandCollision_sub_twenty_five_of_ge_fifty_four
#print axioms bandAgree_imp_add_twenty_five_lt
#print axioms not_bandAgree_of_le_add_twenty_five
#print axioms false_of_periodic_center_bandAgree_le_add_twenty_five
#print axioms not_periodicCenterSub25Witness
#print axioms center_not_eventually_period_ge_three_of_sub25_witness
#print axioms false_of_periodic_center_sameWindow_le_add_twenty_five
#print axioms center_not_eventually_period_ge_three_of_sub25_window_witness
#print axioms sub25_constant_threshold_sharpness
#print axioms two_pow_ge_add_one
#print axioms exponential_pigeonhole_horizon_gt_add_twenty_five
#print axioms pigeonhole_upper_bound_insufficient_for_le_add_twenty_five
#print axioms allTrueSubdiagWall_of_conditionalWallTransfer
#print axioms verified_allTrueSubdiagWalls_four_nine_thirty
#print axioms not_bandAgree_of_allTrueSubdiagWall
#print axioms conditional_wall_transfer_not_bandAgree
#print axioms not_onsetControlledWallWitness
#print axioms two_consecutive_all_true_forces_pred_all_false
#print axioms all_false_and_all_true_forces_pred_all_false
#print axioms two_consecutive_all_false_forces_pred_all_false
#print axioms no_two_consecutive_all_false_subdiags
#print axioms no_two_consecutive_all_true_subdiags_of_pos
#print axioms subdiag_sync_step_down
#print axioms subdiag_sync_descend_steps
#print axioms no_consecutive_subdiag_pair_synchronized_forever
#print axioms not_bandAgree_of_consecutive_subdiag_sync_div_five
#print axioms bandCollision_of_consecutive_subdiag_sync_div_five
#print axioms same_subdiag_cell_eq_of_dvd_sub_div_five
#print axioms bandAgree_implies_row_u_spatial_shift_eq_of_dvd_div_five
#print axioms bandCollision_pair_forces_wider_bandAgree_and_window
#print axioms three_way_bandAgree_refines_to_succ_width_and_window
#print axioms bandAgree_cone_shrink_horizon_gap
#print axioms sub25HorizonGap_pos_of_bandAgree
#print axioms three_way_refinement_branch3_gap_increase
#print axioms linear_or_quadratic_state_bound_horizon_gt_add_twenty_five
#print axioms cell_succ_zero_eq_rule
#print axioms bandCollision_forces_center_false_and_col_plus_one_discrepancy
#print axioms bandAgree_succ_of_center_true_or_col_plus_one_eq_under_hcenter
#print axioms sub25HorizonGap_strict_decrease_of_fixed_pair_succ
#print axioms bandAgree_steps_of_center_true_or_col_plus_one_eq_under_hcenter
#print axioms minimal_bandCollision_and_col_minus_one_discrepancy_under_hcenter
#print axioms rightBandAgree_succ_shrink_step
#print axioms rightBandAgree_cone_shrink_phase_aligned
#print axioms rightBandAgree_implies_col_plus_one_sameWindow
#print axioms rightBandAgree_blocks_compensating_discrepancy_and_forces_left_bandAgree
#print axioms rightBandAgree_imp_add_twenty_five_lt_under_hcenter
#print axioms universal_not_rightBandAgree_sub_twenty_five_under_hcenter
#print axioms rightBandAgree_or_exists_minimal_discrepancy
#print axioms compensating_discrepancy_forces_earlier_right_band_discrepancy
#print axioms three_way_refinement_global_ceiling_gap_strict_descent
#print axioms filter_bool_length_sum
#print axioms refinePoolStep_invariants
#print axioms refinePoolSteps_global_horizon_gap_descent
#print axioms bandAgree_refl
#print axioms bandAgree_symm
#print axioms bandAgree_zero
#print axioms bandAgree_succ_iff_center_true_or_col_plus_one_eq_under_hcenter
#print axioms bandCollision_iff_center_false_and_col_plus_one_discrepancy_under_hcenter
#print axioms bandAgree_forces_col_plus_one_eq_at_center_false
#print axioms three_way_refinement_eliminates_compensating_discrepancy_at_false_center
#print axioms sortedLt_filter
#print axioms exists_lt_pair_of_sortedLt_of_two_le_length
#print axioms adaptiveRefinePoolStep_invariants
#print axioms adaptiveRefinePoolSteps_global_progress_under_hcenter
#print axioms adaptiveRefinePoolSteps_refutes_periodic_center_of_falseCenterCount_bound
#print axioms rightBandAgree_zero
#print axioms refineRightPoolStep_invariants
#print axioms refineRightPoolSteps_invariants
#print axioms refineRightPoolSteps_blocks_compensating_discrepancy_and_forces_two_sided_bandAgree
#print axioms falseCenterCount_le
#print axioms falseCenterCount_add
#print axioms falseCenterCount_lt_of_exists_true
#print axioms refinePoolStep_eq_self_of_not_isActualPoolSplit
#print axioms refinePoolSteps_length_bound_actualSplitCount
#print axioms exists_bandCollision_of_isActualPoolSplit
#print axioms isActualPoolSplit_eq_false_of_center_true_or_col_plus_one_const
#print axioms actualSplitCount_le_falseCenterCount_and_adaptive_eq
#print axioms refinePoolSteps_refutes_periodic_center_of_actualSplitCount_bound
#print axioms refinePoolStep_length_eq_of_not_poolActuallySplits
#print axioms adaptiveRefinePoolStep_length_eq_of_not_actualBranchStep
#print axioms adaptiveRefinePoolSteps_length_le_two_pow_actualBranchCount
#print axioms phaseAlignedPool_length
#print axioms phaseAlignedPool_mem_bounds_and_mod
#print axioms phaseAlignedPool_sortedLt
#print axioms concrete_pool_actualBranchCount_bound_implies_sub25Witness
#print axioms concrete_pool_actualBranchCount_bound_refutes_periodic_center
#print axioms poolActuallySplits_eq_false_of_pairwise_poolBit_eq
#print axioms no_actualBranchStep_of_col_plus_one_unanimous_under_hcenter
#print axioms exists_bandCollision_and_col_plus_one_discrepancy_of_actualBranchStep
#print axioms actualBranchCount_eq_actualSplitCount_under_hcenter
#print axioms actualSplitCount_add
#print axioms actualSplitCount_eq_zero_and_pool_unchanged_of_rightBandAgree
#print axioms center_not_eventually_period_ge_three_of_concrete_actualBranchCount_bound
#print axioms center_not_eventually_period_ge_three_of_concrete_actualSplitCount_bound
#print axioms refinePoolStep_length_le
#print axioms refinePoolStep_length_add_stepDiscardCount
#print axioms stepDiscardCount_eq_zero_of_not_isActualPoolSplit
#print axioms pos_stepDiscardCount_of_isActualPoolSplit
#print axioms cumulativeDiscardCount_telescoping
#print axioms two_le_refinePoolSteps_length_iff_cumulativeDiscardCount_le
#print axioms cumulativeDiscardCount_le_mul_actualSplitCount_of_step_bound
#print axioms skewed_retention_survival_witness_64_to_7
#print axioms adaptiveCumulativeDiscardCount_eq_cumulativeDiscardCount_under_hcenter
#print axioms concrete_pool_cumulativeDiscardCount_bound_implies_sub25Witness
#print axioms concrete_pool_cumulativeDiscardCount_bound_refutes_periodic_center
#print axioms center_not_eventually_period_ge_three_of_concrete_cumulativeDiscardCount_bound
#print axioms periodic_center_forces_concrete_pool_almost_total_attrition
#print axioms fixedLagXorSum_telescopes
#print axioms fixedLagXorSum_shift_eq_of_common_multiple
#print axioms fixed_lag_periodic_discrepancy_implies_period_two_mul
#print axioms fixed_lag_periodic_discrepancy_implies_period_two_mul_prod
#print axioms fixed_lag_periodic_discrepancy_implies_eventuallyPeriodic
#print axioms eventuallyPeriodic_col_of_pairColDiscrepancy_eventuallyPeriodic
#print axioms no_fixed_pair_col_plus_one_discrepancy_eventuallyPeriodic_under_hcenter
#print axioms no_fixed_pair_col_minus_one_discrepancy_eventuallyPeriodic_under_hcenter
#print axioms periodic_center_cannot_be_all_true_on_period
#print axioms cumulativeDiscardCount_add
#print axioms poolBit_eq_false_of_le_width
#print axioms filter_poolBit_true_length_le_activeConeCount
#print axioms stepDiscardCount_le_activeConeCount
#print axioms no_split_and_zero_discard_of_all_le_width
#print axioms nonempty_pool_retains_at_least_one
#print axioms concrete_pool_exact_singleton_survival_and_discard_eq_sub_one_under_hcenter
#print axioms refineRightPoolStep_length_le
#print axioms rightCumulativeDiscardCount_telescoping
#print axioms constructed_rightBandAgree_candidate_loss_accounting
#print axioms activeConeCount_ge_length_sub_one_of_bandAgree_sortedLt
#print axioms minority_bound_le_activeConeCount_of_bandAgree_sortedLt
#print axioms concrete_trajectory_activeConeCount_ge_length_sub_one_under_hcenter
#print axioms two_le_refinePoolStep_of_three_le
#print axioms singleton_pool_no_split
#print axioms singleton_pool_steps_unchanged
#print axioms exists_last_two_to_one_split_of_singleton_final
#print axioms eq_pair_of_length_eq_two_of_sortedLt
#print axioms poolBit_ne_of_isActualPoolSplit_pair
#print axioms concrete_pool_last_two_to_one_split_under_hcenter
#print axioms obstruction_to_last_two_to_one_split_refutes_periodic_center
#print axioms fixed_lag_recurrence_certificate_refutes_periodic_center
#print axioms section3ErrorConnectorManifest_counts

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1q. Logical-Status Documentation of the Three Closure Targets (`da79745` Audit)
--
-- The three "closure targets" listed as unresolved in the §6 report for `da79745`
-- are each of the logical form `H → ¬ X`, where `H` is the hypothetical `P`-periodic
-- center. They are therefore *sufficient conditions* for `¬ H`, NOT sub-lemmas of it:
-- each one requires an INDEPENDENT proof of `X`, and no lemma in this module can
-- contribute to such a proof, because every dynamical lemma here is stated under
-- `hcenter`.
--
-- These three theorems exist solely to make that logical shape machine-checked, so
-- that no future report can label any of the three an "unresolved hypothesis" without
-- also acknowledging that `H` already refutes it, and that supplying it independently
-- would constitute a proof of Problem 1 rather than a step inside this file.
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Audit Theorem A1** — Under `hcenter`, the final `2 → 1` split obstruction `hObstruct`
    is REFUTED. Consequently `obstruction_to_last_two_to_one_split_refutes_periodic_center`
    cannot be discharged by pairing an independently-proved `hObstruct` with the hypothesis
    it is meant to refute; such a proof of `hObstruct` would itself establish `¬ hcenter`. -/
theorem periodic_center_imp_not_last_split_obstruction {T P K : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hK : 2 ≤ K) :
    ¬ (∀ (j t u : Nat),
        j < ((max T 54) + (K - 1) * P) - 25 →
        refinePoolSteps 0 j (phaseAlignedPool (max T 54) P K) = [t, u] →
        t < u →
        BandAgree j t u →
        BandAgree (j + 1) t u ∨ cell (t + j) 1 = cell (u + j) 1) := by
  intro hObstruct
  exact obstruction_to_last_two_to_one_split_refutes_periodic_center hP hcenter hK hObstruct

/-- **Audit Theorem A2** — Under `hcenter`, the exact candidate-loss bound `D(K) + 2 ≤ K` is
    REFUTED (it is `D(K) = K - 1`, cf. `concrete_pool_exact_singleton_survival_...`).
    Hence the §6 "equivalent cumulative discard bound" is likewise a sufficient condition
    for `¬ hcenter`, not an intermediate step of this file. -/
theorem periodic_center_imp_not_cumulativeDiscardCount_bound {T P K : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) :
    ¬ (cumulativeDiscardCount 0 (((max T 54) + (K - 1) * P) - 25)
        (phaseAlignedPool (max T 54) P K) + 2 ≤ K) := by
  intro hbound
  exact concrete_pool_cumulativeDiscardCount_bound_refutes_periodic_center hP hcenter hbound

/-- **Audit Theorem A3** — Under `hcenter`, no `FixedLagRecurrenceCertificate` exists at all,
    so the fixed-lag route carries the same logical status as A1/A2: supplying a certificate
    independently would establish `¬ hcenter` outright. -/
theorem periodic_center_imp_not_fixed_lag_certificate {T P : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) :
    FixedLagRecurrenceCertificate → False := by
  intro cert
  exact fixed_lag_recurrence_certificate_refutes_periodic_center hP hcenter cert

#print axioms periodic_center_imp_not_last_split_obstruction
#print axioms periodic_center_imp_not_cumulativeDiscardCount_bound
#print axioms periodic_center_imp_not_fixed_lag_certificate


-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1r. SEAM SECTION — The Centre-Column Boundary (`Theorems 35cn–35ct`)
--
-- Everything above computes with the pool `refinePoolSteps` and `BandAgree`. §1q showed the pool
-- attrition is unconditional, i.e. content-free: it carries no dynamical information about the
-- automaton. This section opens the only other door in the file — the SEAM, i.e. columns `-1`
-- and `+1` sitting against the periodic centre column `0`.
--
-- The seam is asymmetric, and that asymmetry is why the problem is hard:
--
--   centre TRUE   -> the LEFT neighbour is fully forced (Seam A), and the RIGHT neighbour is
--                    invisible to the next centre (Seam E)
--   centre FALSE  -> only the XOR of the two neighbours is pinned (Seam B)
--
-- Hence column `-1` is a deterministic function of (periodic centre, column `+1`) — two slices
-- determine the third (Seam C) — and under `hcenter` column `-1` is `P`-periodic on the
-- true-centre sublattice (Seam D).
--
-- Independently, the RIGHT seam carries a monotone latch that has not been used anywhere:
-- a true right neighbour is absorbing across false-centre steps (Seams F, G). So the volatile
-- positions of column `+1` are confined to true-centre steps and false-run starts.
--
-- OPEN TARGET (next, NOT yet proved): a run of `k+1` consecutive true centres should determine
-- the entire left triangle of depth `k+1` at the run's start, by iterating Seam A one column
-- deeper per step. That would be the first band structure PRODUCED by the dynamics rather than
-- assumed, and it is the natural input to `bandAgree_imp_add_twenty_five_lt`.
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Seam A (true-centre lock, `0 axioms`).** When the centre is true the left neighbour has no
    freedom: it is determined by the next centre value. -/
theorem seam_center_true_forces_left (s : Nat) (h : cell s 0 = true) :
    cell s (-1) = !(cell (s + 1) 0) := by
  rw [cell_succ_zero_eq_rule, h]
  cases cell s (-1) <;> cases cell s 1 <;> decide

/-- **Seam B (false-centre XOR lock, `0 axioms`).** When the centre is false only the XOR of the
    two neighbours is pinned, and it equals the next centre value. -/
theorem seam_center_false_forces_xor (s : Nat) (h : cell s 0 = false) :
    cell (s + 1) 0 = xor (cell s (-1)) (cell s 1) := by
  rw [cell_succ_zero_eq_rule, h]
  cases cell s (-1) <;> cases cell s 1 <;> rfl

/-- **Seam C (left invertibility).** Given the centre and right values, the left value is
    recoverable, so column `-1` is a deterministic function of columns `0` and `+1`. -/
theorem seam_left_injective (C R x y : Bool)
    (h : xor x (C || R) = xor y (C || R)) : x = y := by
  cases x <;> cases y <;> cases C <;> cases R <;> simp_all

/-- **Seam D (periodic lock on the true-centre sublattice).** Under a `P`-periodic centre, column
    `-1` is `P`-periodic at every time whose centre is true. This does NOT give eventual
    periodicity of column `-1`: at false-centre times only the XOR with column `+1` is pinned
    (Seam B), so the free residue classes remain free. -/
theorem seam_left_periodic_at_true_center {T P s : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hT : T ≤ s) (h : cell s 0 = true) :
    cell s (-1) = cell (s + P) (-1) := by
  have h2 : cell (s + P) 0 = true := by rw [hcenter s hT]; exact h
  have h1 := seam_center_true_forces_left s h
  have h3 := seam_center_true_forces_left (s + P) h2
  have h4 : cell (s + P + 1) 0 = cell (s + 1) 0 := by
    rw [show s + P + 1 = s + 1 + P by omega]
    exact hcenter (s + 1) (by omega)
  rw [h1, h3, h4]

/-- **Seam E (`0 axioms`).** At a true-centre time the right neighbour is invisible to the next
    centre. Together with Seam A this is the exact asymmetry of the seam. -/
theorem rule_center_true_right_irrelevant (L R : Bool) : rule L true R = !L := by
  cases L <;> cases R <;> rfl

/-- **Seam F (right latch, `0 axioms`).** Across a false-centre step a true right neighbour is
    absorbing: it cannot be destroyed while the centre stays false. -/
theorem right_true_absorbing_false_center (s : Nat)
    (hC : cell s 0 = false) (hR : cell s 1 = true) :
    cell (s + 1) 1 = true := by
  have step : cell (s + 1) 1 = rule (cell s 0) (cell s 1) (cell s 2) := rfl
  rw [step, hC, hR]
  rfl

/-- **Seam G.** The latch iterates through a two-step false run; the general finite-false-run
    version follows by induction on the run length. -/
theorem right_true_persists_two_false_centers (s : Nat)
    (hC0 : cell s 0 = false) (hC1 : cell (s + 1) 0 = false) (hR : cell s 1 = true) :
    cell (s + 2) 1 = true := by
  have h1 := right_true_absorbing_false_center s hC0 hR
  exact right_true_absorbing_false_center (s + 1) hC1 (by simpa using h1)

#print axioms seam_center_true_forces_left
#print axioms seam_center_false_forces_xor
#print axioms seam_left_injective
#print axioms seam_left_periodic_at_true_center
#print axioms rule_center_true_right_irrelevant
#print axioms right_true_absorbing_false_center
#print axioms right_true_persists_two_false_centers


-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1s. SEAM → BAND MANUFACTURE (`Theorems 35cu–35cx`)
--
-- §1r gave the seam identities. This section turns them into a machine: a run of true centres
-- PRODUCES `BandAgree`, which the unconditional rigidity law then converts into a bound on the
-- run length. Every prior `BandAgree` hypothesis in this file was either assumed or produced by
-- the (content-free) pool. These are the first ones produced by the dynamics.
--
-- Chain:
--   trueRun W t  →  (Seam A, one application per step)  →  column `-1` windows agree at `t`, `t+P`
--                →  (`bandAgree_iff_col_minus_one_sameWindow`)  →  `BandAgree W t (t + P)`
--                →  (`bandAgree_imp_add_twenty_five_lt`)      →  `W + 25 < t + P`
--                and, applying at `(t - P, t)`: `W + 25 < t`, hence `26 < t`.
--
-- STATUS / HONEST LIMIT: the bounds are satisfiable for large positions, so this does NOT close
-- Problem 1. What it does is constrain the run structure of a hypothetical periodic centre as a
-- function of its onset, and it supplies a genuine *positive* band-agreement producer for the
-- first time. The remaining gap is that `u - 25` grows with the position, so the rigidity law
-- stops biting; the pool machinery avoided this only by capping `u` at `U` — which is exactly
-- why §1q showed its conclusion is content-free.
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Seam H — dynamic production of `BandAgree`.** Under a `P`-periodic centre, a run of `W`
    consecutive true centres starting at `t` forces agreement of the column-`-1` windows at `t`
    and `t + P`, hence `BandAgree W t (t + P)`. -/
theorem true_run_bandAgree {T P t W : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hT : T ≤ t)
    (hrun : ∀ k, k < W → cell (t + k) 0 = true) :
    BandAgree W t (t + P) := by
  have hphase : t % P = (t + P) % P := by
    rw [Nat.add_mod t P P, Nat.mod_self, Nat.add_zero,
        Nat.mod_eq_of_lt (Nat.mod_lt t hP)]
  have hwin : SameWindow (fun s => cell s (-1)) W t (t + P) := by
    intro k hk
    change cell (t + k) (-1) = cell (t + P + k) (-1)
    have hc : cell (t + k) 0 = true := hrun k hk
    have h1 : cell (t + k) (-1) = !(cell (t + k + 1) 0) :=
      seam_center_true_forces_left (t + k) hc
    have hc' : cell (t + P + k) 0 = true := by
      rw [show t + P + k = t + k + P by omega, hcenter (t + k) (by omega)]
      exact hc
    have h2 : cell (t + P + k) (-1) = !(cell (t + P + k + 1) 0) :=
      seam_center_true_forces_left (t + P + k) hc'
    have h3 : cell (t + P + k + 1) 0 = cell (t + k + 1) 0 := by
      rw [show t + P + k + 1 = t + k + 1 + P by omega]
      exact hcenter (t + k + 1) (by omega)
    rw [h1, h2, h3]
  exact (bandAgree_iff_col_minus_one_sameWindow hcenter hT (by omega) hphase W).mpr hwin

/-- **Seam I — run-length bound against `t + P`.** A run of `W` true centres starting at `t`
    (with `54 ≤ t + P`) collides with `bandAgree_imp_add_twenty_five_lt`. -/
theorem true_run_length_lt {T P t W : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hT : T ≤ t)
    (hu54 : 54 ≤ t + P)
    (hrun : ∀ k, k < W → cell (t + k) 0 = true) :
    W + 25 < t + P :=
  bandAgree_imp_add_twenty_five_lt (by omega) hu54 (true_run_bandAgree hP hcenter hT hrun)

/-- **Seam J — the strong form.** Applied at the pair `(t - P, t)` (the run at `t - P` has the
    same length by periodicity), the bound becomes `W + 25 < t` — a bound by the *position*. -/
theorem true_run_length_lt_self {T P t W : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hPt : P ≤ t)
    (hT : T ≤ t - P)
    (hu54 : 54 ≤ t)
    (hrun : ∀ k, k < W → cell (t - P + k) 0 = true) :
    W + 25 < t := by
  have hb : BandAgree W (t - P) t := by
    have h := true_run_bandAgree (T := T) (P := P) (t := t - P) (W := W) hP hcenter (by omega) hrun
    rwa [show t - P + P = t by omega] at h
  exact bandAgree_imp_add_twenty_five_lt (by omega) hu54 hb

/-- **Seam K — a periodic centre cannot begin too early.** Any time `t` whose predecessor-by-`P`
    is a true centre must satisfy `26 < t`. -/
theorem true_run_forces_late {T P t : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hPt : P ≤ t)
    (hT : T ≤ t - P)
    (hu54 : 54 ≤ t)
    (hct : cell (t - P) 0 = true) :
    26 < t := by
  have h := true_run_length_lt_self (T := T) (P := P) (t := t) (W := 1) hP hcenter hPt hT hu54
    (fun k hk => by
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.add_zero]
      exact hct)
  omega

#print axioms true_run_bandAgree
#print axioms true_run_length_lt
#print axioms true_run_length_lt_self
#print axioms true_run_forces_late


-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1t. DYNAMICAL CAP — Diagnosis, the Cap Itself, and Why It Cannot Reach the Engine
--      (`Theorems 35cy–35da`)
--
-- DIAGNOSIS 1 — why the rigidity threshold grows with the position.
--   `bandAgree_eval_subdiag_eq` shows that a band of width `W` between `t < u` constrains only the
--   sub-diagonal window `[u - W, u)`: the entire content is the hypothesis `u - W <= b`. The width
--   law `bandAgree_imp_add_twenty_five_lt` then forces `W + 25 < u`, i.e. `u - W > 25`. So a band
--   agreement NEVER constrains a sub-diagonal below offset 25, and the reachable window shrinks as
--   `u` grows. That is exactly "the threshold grows with position".
--
-- DIAGNOSIS 2 — why the existing cap makes the conclusion content-free.
--   The pool attains `False` only by imposing `u <= U` with `U` the last pool element, so the
--   reachable window `[U - 25, U)` is forced above `U`. `U` is a construction constant, not a
--   dynamical one. Kernel evidence: `false_of_periodic_center_bandAgree_le_add_twenty_five` binds
--   its periodic-centre hypotheses as `_ht` and `_hphase` — DISCARDED. The periodicity plays no
--   role in the refutation. Hence content-free.
--
-- CANDIDATE DYNAMICAL CAP (proved below, Theorem 35cy).
--   Under `hcenter`, a run of true centres can never span a full period, because
--   `periodic_center_cannot_be_all_true_on_period` forbids an all-true period block. Therefore the
--   widest band agreement the seam can manufacture is `W <= P - 1` — dynamical, not imposed.
--
-- TEST OF THE CAP (Theorem 35cz, 35da).
--   The file's only infinite-propagation engine, `bandAgree_synchronizes_subdiag_pair_forever`,
--   demands `3E <= t - k` and `(t - k) + 2E <= W` with `E = 2 ^ ((k + gap) / 2) - 1`. With
--   `gap = P >= 3` these two conditions force `W >= 5E >= 5 * (P / 2) >= P`, contradicting the cap
--   `W <= P - 1`. So the seams and the synchronization engine are MUTUALLY EXCLUSIVE: the cap is
--   too small by a factor exponential in `P`. No route that manufactures agreement from true runs
--   can ever trigger infinite sub-diagonal synchronization, and 33h (its discrepancy corollary) is
--   correspondingly unreachable.
--
-- REVISED CANDIDATE (not proved) + SECOND OBSTRUCTION (proved by inspection, exact).
--   The cap does NOT kill the finite-segment engine `bandAgree_forces_subdiag_eq_on_segment`
--   (33c), whose requirement is linear: `(t - k) + 2 * j <= W`. With `W <= P - 1` this yields
--   sub-diagonal agreement between sub-diagonal `k` and `k + P` on the segment
--   `s = (t - k) + j`, reachable only for `s <= W <= P - 1`.
--   Exploiting it needs a discrepancy between the closed forms of sub-diagonals `k` and `k + P`
--   at some reachable `s`. The module's inventory is: 11th = `decide (s % 4 = 3)`,
--   12th = `decide (s % 4 != 0)`, 13th = `decide (s % 4 != 2)`,
--   26th = `decide (s % 4 != 2)` (identical to the 13th).
--   Pairs (k, k+P) both inside that inventory have P in {14, 15}:
--     P = 15, k = 11 (forms differ at s ≡ 0 mod 4);  P = 14, k = 12 (differ at s ≡ 0 mod 4).
--   OBSTRUCTION (corrected after audit): the 26th form is only stated for `s >= 15`, and reachability
--   gives `s <= W <= P - 1`, so for P in {14, 15} one gets `s <= 14 < 15`. The discrepancy is real but
--   sits exactly OUTSIDE the segment the engine can reach, and any `P >= 16` forces `k = 26 - P <= 10`
--   where no closed form exists. So the finite-segment route is blocked by INVENTORY COVERAGE, not by
--   mathematics. Missing lemma that would unblock it: extend
--   `cell_twenty_sixth_left_subdiag_closed_form_of_ge_fifteen` down to `s >= 3`.
--
--   TRANSIENT SCOPE (corrected — the earlier claim that this refutes P = 14, 15 was too strong).
--   The chain needs a true-centre position `t` with `11 <= t` (for `k <= t`) and
--   `(t - 11) + 2 * j <= W <= P - 1`, hence `t <= 11 + (P - 1) <= 25`. Therefore the argument requires
--   `T <= t <= 25`: it refutes only SMALL-TRANSIENT periodic centres, with the exact range
--   `max(T, 11) <= t <= 25` and a true centre somewhere in that window. Note `s <= W` holds for ALL
--   `t` — the width, not the position, bounds `s`; the dependence on `T` enters only through
--   EXISTENCE of a usable `t`, not through `s` drifting past 14.
--   VERDICT: a bounded-transient finite case. It does not touch `T >= 26`, and since Rule 30 is not
--   time-translation invariant, a small-`T` refutation cannot be shifted to large `T`. Not a lever on
--   the general statement.
--
--   OUT-OF-KERNEL EVIDENCE (experiment, NOT verified in Lean): a direct simulation of
--   `cell 0 p = decide (p = 0)` with the local rule, evaluated on a cone-safe grid (half-width 130,
--   60 rows), reproduces the module's proven forms exactly for the 11th sub-diagonal
--   (`decide (s % 4 = 3)`, all `s >= 1`) and for the 26th (`decide (s % 4 != 2)` for ALL `s >= 3`,
--   failing only at `s = 1, 2`). So the extension to `s >= 3` is TRUE, and at `s` in {4, 8, 12} the
--   two forms differ (11th false, 26th true). The route is therefore viable for the small-transient
--   case, subject to formalising that extension.
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- `n + 1 <= 2 ^ n`. -/
theorem two_pow_ge_succ : ∀ n : Nat, n + 1 ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := two_pow_ge_succ n
      have hs : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]
        omega
      omega

/-- **Theorem 35cy (dynamical cap).** Under a `P`-periodic centre, a run of true centres starting
    at or after the onset is strictly shorter than one period: `W <= P - 1`. This bound comes from
    the dynamics (no all-true period block), not from any imposed horizon. -/
theorem run_length_le_period_sub_one {T P t0 W : Nat}
    (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht0 : T ≤ t0)
    (hrun : ∀ k, k < W → cell (t0 + k) 0 = true) :
    W ≤ P - 1 := by
  have hnot : ¬ (P ≤ W) := by
    intro hPW
    exact periodic_center_cannot_be_all_true_on_period hP hcenter ht0
      (fun r hr => hrun r (by omega))
  omega

/-- **Theorem 35cz (the cap cannot reach the engine).** The width conditions of
    `bandAgree_synchronizes_subdiag_pair_forever` — onset `3E`, window `(t - k) + 2E` with
    `E = 2 ^ ((k + P) / 2) - 1` — are unsatisfiable under the dynamical cap `W <= P - 1`
    whenever `P >= 3`. Pure arithmetic; no automation beyond `omega`. -/
theorem no_sync_window_within_period {P t W k : Nat} (hP : 3 ≤ P) (hW : W ≤ P - 1) :
    ¬ ((t - k) + 2 * (2 ^ ((k + P) / 2) - 1) ≤ W ∧
       3 * (2 ^ ((k + P) / 2) - 1) ≤ t - k) := by
  rintro ⟨h1, h2⟩
  have hpos := two_pow_ge_succ ((k + P) / 2)
  have hE : (k + P) / 2 ≤ 2 ^ ((k + P) / 2) - 1 := by omega
  have hm : P / 2 ≤ (k + P) / 2 := by omega
  omega

/-- **Theorem 35da (seam vs. engine, tied to the original definitions).** A band agreement
    manufactured from a true run can never satisfy the width hypotheses of the synchronization
    lemma. The two engines of this module are provably mutually exclusive. -/
theorem seam_band_cannot_trigger_synchronization {T P t0 W k : Nat}
    (hP : 3 ≤ P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (ht0 : T ≤ t0)
    (hrun : ∀ j, j < W → cell (t0 + j) 0 = true) :
    ¬ ((t0 - k) + 2 * (2 ^ ((k + P) / 2) - 1) ≤ W ∧
       3 * (2 ^ ((k + P) / 2) - 1) ≤ t0 - k) :=
  no_sync_window_within_period hP
    (run_length_le_period_sub_one (by omega) hcenter ht0 hrun)

#print axioms run_length_le_period_sub_one
#print axioms no_sync_window_within_period
#print axioms seam_band_cannot_trigger_synchronization


-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1u. LEFT-PERMUTIVITY LEVER — The Exact T-Uniform Closure Hypothesis
--      (`Theorems 35db–35dd`)
--
-- LEFT-INVERSION of the local rule at column 0 (`cell_left_permute`, 0 AXIOMS):
--     cell t (-1) = cell (t+1) 0  XOR  (cell t 0  OR  cell t 1)
-- Under `hcenter` both `cell (t+1) 0` and `cell t 0` are `P`-periodic, so XOR-ing against a
-- periodic sequence is a bijection on tail behaviour:
--   35dc (exact reduction, T-UNIFORM): hcenter ⊢ [ e.p.(n ↦ cell n 0 || cell n 1) ↔ e.p.(col -1) ]
--   35dd (closure): hcenter + e.p.(n ↦ cell n 0 || cell n 1) ⊢ False, since col -1 becomes
--        eventually periodic while col 0 already is, and Jen's `not_adjacent (-1)` forbids two
--        adjacent eventually periodic columns.
--
-- EXACT HYPOTHESIS NEEDED TO CLOSE PROBLEM 1 IN THIS FRAMING:
--     EventuallyPeriodic (fun n => cell n 0 || cell n 1)
-- It is T-uniform (no transient bound), unlike §1t's small-`T` finite case.
--
-- RETRACTED 2026-11-03 — see §1v. Both the single-phase quantifier and "strictly weaker" are wrong:
--   (i)  a period block has SEVERAL false phases, and the OR equals column `+1` on all of them;
--   (ii) once every false phase is quantified the condition is EQUIVALENT to `e.p.(c || r)` by the
--        decimation lemma (`all_residues_iff_eventuallyPeriodic`, 35dl), not weaker than it.
-- The text below is kept verbatim for provenance. The empirical test proposed alongside it is also
-- dropped: phases are undefined without `hcenter`, so the test's antecedent is false.
-- STRICTLY WEAKER SUFFICIENT FORM (not proved; the sharpest live target).
--   Take a phase `phi < P` with `cell phi 0 = false` (exists by
--   `periodic_center_cannot_be_all_true_on_period`). If the SUBSET-sequence
--   `n ↦ cell (phi + n * P) 1` is eventually periodic with period `q`, then
--   `n ↦ cell n 0 || cell n 1` has period `q * P`: on true-centre phases the OR is constantly
--   true, and on the `phi` class it equals the periodic subset-sequence. Hence `False` by 35dd.
--   This is strictly weaker than `e.p. (fun n => cell n 1)` — a sequence can be aperiodic while a
--   subsequence is periodic — so it is NOT excluded by the module's `not_adjacent` consequences
--   for column `+1`. Recorded corollary: `e.p. (fun n => cell n 1)` also gives `False` via
--   `eventuallyPeriodic_or`, but that is already Jen-redundant against column 0.
--
-- OBSTRUCTION (precise; this is the whole remaining gap).
--   With `r n = cell n 1`, `s n = cell n 2`, `c n = cell n 0`, the rule at column 1 gives
--       r (n+1) = (r n || s n) XOR c n .
--   So `r` is driven by column `+2`, which is driven by `+3`, and so on: NO finite closure on the
--   right. Symmetrically column `-1` is driven by `-2` onward. The centre is the only
--   bounded-memory datum and it cannot determine either neighbour. This is exactly the
--   finite-state criterion: a finite-state response to a periodic driver WOULD be eventually
--   periodic (transducer state × phase mod `P`), but Rule 30's seam is not finite-state on either
--   side. No hypothesis weaker than 35dd's is known to be available.
--
-- FAILURE LOG (every compile failure while proving §1u, with exact goal state):
--   1. `omega could not prove` goal `0 < P * Q` from `hP : 0 < P`, `hQ : 0 < Q`
--      ("counterexample may satisfy b ≥ 1, a ≥ 1" — omega treats the product as nonlinear).
--      FIX: `Nat.mul_pos hP hQ`.
--   2. `error(lean.unknownIdentifier): Unknown identifier 'le_trans'` on `le_trans (le_max_left _ _)`.
--      Type: library gap — bare `le_trans`/`le_max_left` are Mathlib, not core.
--      FIX: `Nat.le_trans (Nat.le_max_left T1 T2) ht`.
--   3. `'show' tactic failed, pattern (f (t + P*Q) || decide (g (t + P*Q) = f t) || g t) = true is
--      not definitionally equal to target (fun n => f n || g n) (t + P*Q) = ...`.
--      Type: SYNTAX/precedence — after a beta-redex, `=` bound inside the disjunction.
--      FIX: drop `show`; use `simp only [hfm, hgm]`.
--   No mathematical obstruction was encountered inside §1u; all three failures were tooling.
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━


/-- **Theorem 35db — left-permutivity (`0 axioms`).** The rule solved for column `-1`:
    `cell t (-1) = cell (t+1) 0 XOR (cell t 0 OR cell t 1)`. -/
theorem cell_left_permute (t : Nat) :
    cell t (-1) = xor (cell (t + 1) 0) (cell t 0 || cell t 1) := by
  have h : cell (t + 1) 0 = rule (cell t (-1)) (cell t 0) (cell t 1) := rfl
  rw [h]
  cases cell t (-1) <;> cases cell t 0 <;> cases cell t 1 <;> rfl

/-- A `P`-periodic tail from `T` has every multiple of `P` as a period. -/
theorem periodic_add_mul {f : Nat → Bool} {T P : Nat}
    (h : ∀ t, T ≤ t → f (t + P) = f t) :
    ∀ k t, T ≤ t → f (t + P * k) = f t
  | 0, t, _ => by simp
  | k + 1, t, ht => by
      have hih : f (t + P * k) = f t := periodic_add_mul h k t ht
      have hstep : f ((t + P * k) + P) = f (t + P * k) := h (t + P * k) (by omega)
      have hidx : t + P * (k + 1) = (t + P * k) + P := by rw [Nat.mul_succ]; omega
      rw [hidx, hstep, hih]

/-- `xor` of two eventually periodic sequences is eventually periodic. -/
theorem eventuallyPeriodic_xor {f g : Nat → Bool}
    (hf : EventuallyPeriodic f) (hg : EventuallyPeriodic g) :
    EventuallyPeriodic (fun n => xor (f n) (g n)) := by
  obtain ⟨T1, P, hP, hf'⟩ := hf
  obtain ⟨T2, Q, hQ, hg'⟩ := hg
  refine ⟨max T1 T2, P * Q, Nat.mul_pos hP hQ, ?_⟩
  intro t ht
  have ht1 : T1 ≤ t := Nat.le_trans (Nat.le_max_left T1 T2) ht
  have ht2 : T2 ≤ t := Nat.le_trans (Nat.le_max_right T1 T2) ht
  have hfm : f (t + P * Q) = f t := periodic_add_mul hf' Q t ht1
  have hgm : g (t + P * Q) = g t := by
    have h := periodic_add_mul hg' P t ht2
    rwa [Nat.mul_comm Q P] at h
  simp only [hfm, hgm]

/-- `or` of two eventually periodic sequences is eventually periodic. -/
theorem eventuallyPeriodic_or {f g : Nat → Bool}
    (hf : EventuallyPeriodic f) (hg : EventuallyPeriodic g) :
    EventuallyPeriodic (fun n => f n || g n) := by
  obtain ⟨T1, P, hP, hf'⟩ := hf
  obtain ⟨T2, Q, hQ, hg'⟩ := hg
  refine ⟨max T1 T2, P * Q, Nat.mul_pos hP hQ, ?_⟩
  intro t ht
  have ht1 : T1 ≤ t := Nat.le_trans (Nat.le_max_left T1 T2) ht
  have ht2 : T2 ≤ t := Nat.le_trans (Nat.le_max_right T1 T2) ht
  have hfm : f (t + P * Q) = f t := periodic_add_mul hf' Q t ht1
  have hgm : g (t + P * Q) = g t := by
    have h := periodic_add_mul hg' P t ht2
    rwa [Nat.mul_comm Q P] at h
  simp only [hfm, hgm]


/-- The centre column is eventually periodic under `hcenter`. -/
theorem center_eventuallyPeriodic_of_hcenter {T P : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) :
    EventuallyPeriodic (fun n => cell n 0) :=
  ⟨T, P, hP, hcenter⟩

/-- The shifted centre column `n ↦ cell (n+1) 0` is eventually periodic under `hcenter`. -/
theorem center_succ_eventuallyPeriodic_of_hcenter {T P : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) :
    EventuallyPeriodic (fun n => cell (n + 1) 0) := by
  refine ⟨T, P, hP, ?_⟩
  intro t ht
  show cell (t + P + 1) 0 = cell (t + 1) 0
  rw [show t + P + 1 = t + 1 + P by omega]
  exact hcenter (t + 1) (by omega)

/-- **Theorem 35dc — the exact T-uniform reduction.** Under `hcenter`, column `-1` is eventually
    periodic IF AND ONLY IF the `or` of the centre with its right neighbour is. -/
theorem or_center_neighbour_iff_col_minus_one {T P : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) :
    EventuallyPeriodic (fun n => cell n 0 || cell n 1) ↔
      EventuallyPeriodic (fun n => cell n (-1)) := by
  constructor
  · intro hM
    have hc := center_succ_eventuallyPeriodic_of_hcenter hP hcenter
    have hx := eventuallyPeriodic_xor hc hM
    have heq : (fun n => xor (cell (n + 1) 0) (cell n 0 || cell n 1))
        = (fun n => cell n (-1)) := by
      funext n
      exact (cell_left_permute n).symm
    rwa [heq] at hx
  · intro hL
    have hc := center_succ_eventuallyPeriodic_of_hcenter hP hcenter
    have hx := eventuallyPeriodic_xor hc hL
    have heq : (fun n => xor (cell (n + 1) 0) (cell n (-1)))
        = (fun n => cell n 0 || cell n 1) := by
      funext n
      have hp := cell_left_permute n
      rw [hp]
      cases cell (n + 1) 0 <;> cases cell n 0 <;> cases cell n 1 <;> rfl
    rwa [heq] at hx

/-- **Theorem 35dd — the closure.** `hcenter` plus eventual periodicity of
    `n ↦ cell n 0 || cell n 1` refutes `hcenter`, via column `-1` and Jen's `not_adjacent`. -/
theorem false_of_or_center_neighbour_eventuallyPeriodic {T P : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hM : EventuallyPeriodic (fun n => cell n 0 || cell n 1)) : False := by
  have hL : EventuallyPeriodic (fun n => cell n (-1)) :=
    (or_center_neighbour_iff_col_minus_one hP hcenter).mp hM
  have h0 : EventuallyPeriodic (fun t => cell t (0 : Int)) :=
    center_eventuallyPeriodic_of_hcenter hP hcenter
  exact not_adjacent (-1) hL (by simpa using h0)

#print axioms cell_left_permute
#print axioms or_center_neighbour_iff_col_minus_one
#print axioms false_of_or_center_neighbour_eventuallyPeriodic


-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1v. DECIMATION — `§1u` CORRECTION AND THE EXACT RESTATEMENT (`Theorems 35de–35dl`)
--
-- RETRACTS two claims made in the `§1u` header (see the `RETRACTED 2026-11-03` markers there):
--   (i)  the "single phase `phi`" subset form — a period block generally has SEVERAL false
--        phases and the `or` equals column `+1` on ALL of them;
--   (ii) "strictly weaker" — once the quantifier runs over every false phase, the condition is
--        EQUIVALENT to `e.p.(c || r)`, by the decimation lemma below.
-- The `§1u` proofs 35db–35dd are untouched and correct; only the header prose was wrong.
--
-- DEPENDENCY GRAPH (all proved here unless marked OPEN):
--   35de `determinedByWindow_center`      ← `cell_succ_zero_eq_rule`            [0 axioms]
--   35df `determinedByWindow_neighbour`   ← same                                [0 axioms]
--   35dg `period_mul_right`               ← nothing                             [propext, Quot.sound]
--   35dh `residue_class_eventuallyPeriodic` ← Rule30Jen.periodic_mul
--   35di `shift_eventuallyPeriodic_iff`   ← nothing
--   35dj `exists_covering_period`         ← 35dg          (bounded `Prop`-valued induction,
--                                                          `Exists.elim` only, NO choice function)
--   35dk `eventuallyPeriodic_of_all_residues` ← 35dj, `Nat.div_add_mod`
--   35dl `all_residues_iff_eventuallyPeriodic` ← 35dh, 35dk
--
-- STILL OPEN (obligations, recorded with exact statements in the probe file):
--   `center_or_neighbour_iff_false_phases`  ← 35dl, 35di, `center_succ_eventuallyPeriodic_...`
--   `false_of_false_phases_decimated`       ← the above, and 35dd
--   `eventuallyPeriodic_of_residues_uniform` (FALLBACK, sorried in the probe, never here)
--
-- WHAT 35de MEANS. `determinedByWindow c k` says coordinate `c` at `t+1` is fixed by the window of
-- radius `k` around `c` at `t`. It holds at `c = 0` with `k = 1` and at `c = 1` with `k = 2`, i.e.
-- the locality radius of column `c` is `|c| + 1`. That is the obstruction in quantitative form: the
-- radius is bounded only at `c = 0` and grows without bound as `|c| → ∞`. It is a statement about
-- `cell`, not a label, and it is the only content this section borrows from outside the module.
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Theorem 35de — centre locality radius `1`.** -/
def DeterminedByWindow (c : Int) (k : Nat) : Prop :=
  ∀ t t' : Nat, (∀ i : Int, Int.natAbs (i - c) ≤ k → cell t i = cell t' i) →
    cell (t + 1) c = cell (t' + 1) c

theorem determinedByWindow_center : DeterminedByWindow 0 1 := by
  intro t t' h
  rw [cell_succ_zero_eq_rule t, cell_succ_zero_eq_rule t']
  have h1 : cell t (-1) = cell t' (-1) := h (-1) (by decide)
  have h0 : cell t 0 = cell t' 0 := h 0 (by decide)
  have h2 : cell t 1 = cell t' 1 := h 1 (by decide)
  rw [h1, h0, h2]

/-- **Theorem 35df — neighbour locality radius `2`.** -/
theorem determinedByWindow_neighbour : DeterminedByWindow 1 2 := by
  intro t t' h
  have step : ∀ s : Nat, cell (s + 1) 1 = rule (cell s 0) (cell s 1) (cell s 2) := fun s => rfl
  rw [step t, step t']
  have h0 : cell t 0 = cell t' 0 := h 0 (by decide)
  have h1 : cell t 1 = cell t' 1 := h 1 (by decide)
  have h2 : cell t 2 = cell t' 2 := h 2 (by decide)
  rw [h0, h1, h2]

/-- **Theorem 35dg — period multiple on one residue.** Extends a covering period `Q` to every
    multiple `Q*m`. This replaces a choice function: two covering periods are merged by
    multiplication inside `Prop`. -/
theorem period_mul_right {f : Nat → Bool} {P r Q N : Nat}
    (h : ∀ n, N ≤ n → f (r + (n + Q) * P) = f (r + n * P)) :
    ∀ m n, N ≤ n → f (r + (n + Q * m) * P) = f (r + n * P)
  | 0, n, _ => by simp
  | m + 1, n, hn => by
      have ih := period_mul_right h m n hn
      have hstep := h (n + Q * m) (by omega)
      have hidx : n + Q * (m + 1) = (n + Q * m) + Q := by rw [Nat.mul_succ]; omega
      rw [hidx, hstep, ih]

/-- **Theorem 35dh — forward decimation.** Every residue-class subsequence of an eventually
    periodic sequence is eventually periodic (in fact eventually constant). -/
theorem residue_class_eventuallyPeriodic {f : Nat → Bool} (hf : EventuallyPeriodic f)
    (P r : Nat) : EventuallyPeriodic (fun n => f (r + n * P)) := by
  obtain ⟨T, P₀, hP₀, h⟩ := hf
  rcases Nat.eq_zero_or_pos P with hP0 | hP
  · subst hP0
    exact ⟨0, P₀, hP₀, fun n _ => by simp⟩
  · refine ⟨T, P₀, hP₀, ?_⟩
    intro n hn
    have hx : T ≤ r + n * P := by
      have hle : n ≤ n * P := by
        have := Nat.mul_le_mul_left n hP
        simpa using this
      omega
    have e1 : r + (n + P₀) * P = (r + n * P) + P * P₀ := by
      rw [Nat.add_mul, Nat.mul_comm P₀ P]; omega
    change f (r + (n + P₀) * P) = f (r + n * P)
    rw [e1]
    exact periodic_mul h P (r + n * P) hx

/-- **Theorem 35di — onset re-basing.** -/
theorem shift_eventuallyPeriodic_iff (f : Nat → Bool) (N : Nat) :
    EventuallyPeriodic f ↔ EventuallyPeriodic (fun n => f (N + n)) := by
  constructor
  · rintro ⟨T, P, hP, h⟩
    refine ⟨T, P, hP, ?_⟩
    intro n hn
    show f (N + (n + P)) = f (N + n)
    rw [show N + (n + P) = (N + n) + P by omega]
    exact h (N + n) (by omega)
  · rintro ⟨T, P, hP, h⟩
    refine ⟨N + T, P, hP, ?_⟩
    intro t ht
    have hn : T ≤ t - N := by omega
    rw [show t + P = N + ((t - N) + P) by omega,
        show t = N + (t - N) by omega]
    simpa using h (t - N) hn

/-- **Theorem 35dj — the bounded `Prop`-valued merge.** A single `(Q, N)` covers every residue
    `< k`. Witnesses are combined with `Exists.elim` and multiplied; no choice function is built,
    hence no `Classical.choice`. -/
theorem exists_covering_period {f : Nat → Bool} {P : Nat} :
    ∀ k, k ≤ P → (∀ r, r < k → EventuallyPeriodic (fun n => f (r + n * P))) →
      ∃ Q N, 0 < Q ∧ ∀ r, r < k → ∀ n, N ≤ n →
        f (r + (n + Q) * P) = f (r + n * P)
  | 0, _, _ => ⟨1, 0, by decide, fun r hr => by omega⟩
  | k + 1, hk, h => by
      have hk' : k ≤ P := by omega
      obtain ⟨Q₀, N₀, hQ₀, hcov⟩ :=
        exists_covering_period (P := P) k hk' (fun r hr => h r (by omega))
      obtain ⟨S, q, hq, hres⟩ := h k (by omega)
      refine ⟨Q₀ * q, max N₀ S, Nat.mul_pos hQ₀ hq, ?_⟩
      intro r hr n hn
      have hN₀ : N₀ ≤ n := by omega
      have hS : S ≤ n := by omega
      rcases Nat.lt_or_ge r k with hrk | hrk
      · exact period_mul_right (r := r) (Q := Q₀) (N := N₀) (hcov r hrk) q n hN₀
      · have hrk' : r = k := by omega
        have hres' : ∀ m, S ≤ m → f (r + (m + q) * P) = f (r + m * P) := by
          intro m hm
          rw [hrk']
          exact hres m hm
        have h2 := period_mul_right (r := r) (Q := q) (N := S) hres' Q₀ n hS
        rwa [Nat.mul_comm q Q₀] at h2

/-- **Theorem 35dk — converse of decimation.** -/
theorem eventuallyPeriodic_of_all_residues {f : Nat → Bool} {P : Nat} (hP : 0 < P)
    (h : ∀ r, r < P → EventuallyPeriodic (fun n => f (r + n * P))) :
    EventuallyPeriodic f := by
  obtain ⟨Q, N, hQ, hcov⟩ := exists_covering_period (P := P) P (Nat.le_refl P) h
  refine ⟨(N + 1) * P, P * Q, Nat.mul_pos hP hQ, ?_⟩
  intro t ht
  have hdiv : P * (t / P) + t % P = t := Nat.div_add_mod t P
  have hmod : t % P < P := Nat.mod_lt t hP
  have hm : N ≤ t / P := by
    have h1 : N * P ≤ (N + 1) * P := Nat.mul_le_mul_right P (Nat.le_succ N)
    have h2 : N * P ≤ t := Nat.le_trans h1 ht
    exact (Nat.le_div_iff_mul_le hP).mpr h2
  have ht_eq : t = t % P + (t / P) * P :=
    hdiv.symm.trans (by rw [Nat.mul_comm P (t / P)]; exact Nat.add_comm _ _)
  have hsub : (t / P) * P + P * Q = ((t / P) + Q) * P := by
    rw [Nat.add_mul, Nat.mul_comm Q P]
  have key : t % P + (t / P) * P + P * Q = t % P + ((t / P) + Q) * P := by
    rw [show t % P + (t / P) * P + P * Q = t % P + ((t / P) * P + P * Q) by ac_rfl, hsub]
  rw [ht_eq, key]
  exact hcov (t % P) hmod (t / P) hm

/-- **Theorem 35dl — decimation biconditional (the corrected restatement of 35dc).** A sequence is
    eventually periodic iff every residue-class subsequence mod `P` is. Recorded as a RESTATEMENT:
    the `§1u` "strictly weaker" claim is retracted here. -/
theorem all_residues_iff_eventuallyPeriodic {f : Nat → Bool} {P : Nat} (hP : 0 < P) :
    EventuallyPeriodic f ↔ ∀ r, r < P → EventuallyPeriodic (fun n => f (r + n * P)) := by
  constructor
  · intro hf r _
    exact residue_class_eventuallyPeriodic hf P r
  · intro h
    exact eventuallyPeriodic_of_all_residues hP h

#print axioms determinedByWindow_center
#print axioms determinedByWindow_neighbour
#print axioms period_mul_right
#print axioms residue_class_eventuallyPeriodic
#print axioms shift_eventuallyPeriodic_iff
#print axioms exists_covering_period
#print axioms eventuallyPeriodic_of_all_residues
#print axioms all_residues_iff_eventuallyPeriodic

/-! ### 35dm–35dp. The corrected `§1u` form: decimation over every false phase -/

/-- On a false-centre phase the centre is false all along that class. -/
theorem center_shifted_false {T P r n : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hc : cell (T + r) 0 = false) :
    cell (T + r + n * P) 0 = false := by
  have hp := periodic_mul (f := fun s => cell s 0) (T := T) (P := P) hcenter n (T + r) (by omega)
  rw [hp, hc]

/-- On a true-centre phase the centre is true all along that class. -/
theorem center_shifted_true {T P r n : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hc : cell (T + r) 0 = true) :
    cell (T + r + n * P) 0 = true := by
  have hp := periodic_mul (f := fun s => cell s 0) (T := T) (P := P) hcenter n (T + r) (by omega)
  rw [hp, hc]

/-- **Theorem 35do — the corrected restatement of `§1u`.** `e.p.(c || r)` holds iff column `+1`
    is eventually periodic on **every** false-centre phase. Quantifying all phases (not one) is
    what makes this an equivalence rather than a sufficient condition; it is a restatement of 35dc,
    not new ground. -/
theorem center_or_neighbour_iff_false_phases {T P : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) :
    EventuallyPeriodic (fun n => cell n 0 || cell n 1) ↔
      ∀ r, r < P → cell (T + r) 0 = false →
        EventuallyPeriodic (fun n => cell (T + r + n * P) 1) := by
  constructor
  · intro hM r _hc hf
    have hdec := residue_class_eventuallyPeriodic hM P (T + r)
    have heq : (fun n => cell (T + r + n * P) 0 || cell (T + r + n * P) 1)
        = (fun n => cell (T + r + n * P) 1) := by
      funext n
      rw [center_shifted_false hcenter hf]
      rfl
    rwa [heq] at hdec
  · intro h
    have hshift : EventuallyPeriodic (fun n => cell (T + n) 0 || cell (T + n) 1) := by
      refine (all_residues_iff_eventuallyPeriodic
        (f := fun m => cell (T + m) 0 || cell (T + m) 1) hP).mpr ?_
      intro r hr
      by_cases hc : cell (T + r) 0 = false
      · have hres := h r hr hc
        have heq : (fun n => cell (T + (r + n * P)) 0 || cell (T + (r + n * P)) 1)
            = (fun n => cell (T + r + n * P) 1) := by
          funext n
          have e : T + (r + n * P) = T + r + n * P := by omega
          rw [e, center_shifted_false hcenter hc]
          rfl
        rwa [heq]
      · have hcT : cell (T + r) 0 = true := by
          cases h : cell (T + r) 0
          · exact absurd h hc
          · rfl
        refine ⟨0, 1, by decide, ?_⟩
        intro n _
        have e1 : T + (r + (n + 1) * P) = T + r + (n + 1) * P := by omega
        have e2 : T + (r + n * P) = T + r + n * P := by omega
        show (cell (T + (r + (n + 1) * P)) 0 || cell (T + (r + (n + 1) * P)) 1)
            = (cell (T + (r + n * P)) 0 || cell (T + (r + n * P)) 1)
        rw [e1, e2, center_shifted_true hcenter hcT, center_shifted_true hcenter hcT]
        rfl
    exact (shift_eventuallyPeriodic_iff (fun m => cell m 0 || cell m 1) T).mpr hshift

/-- **Theorem 35dp — the closure with the corrected hypothesis.** -/
theorem false_of_false_phases_decimated {T P : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (h : ∀ r, r < P → cell (T + r) 0 = false →
           EventuallyPeriodic (fun n => cell (T + r + n * P) 1)) : False :=
  false_of_or_center_neighbour_eventuallyPeriodic hP hcenter
    ((center_or_neighbour_iff_false_phases hP hcenter).mpr h)

#print axioms center_shifted_false
#print axioms center_shifted_true
#print axioms center_or_neighbour_iff_false_phases
#print axioms false_of_false_phases_decimated


-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1w. CONSTRUCTIVE RIGHT-SPECIAL FACTOR DETERMINISM & H4 SINGLE-PHASE RESTATEMENT
--      (`Theorems 35dq–35du`, promoted byte-identically from bench commit `861c4e0`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- The word `w` occurs in `b` at some position `i` and is followed there by the letter `a`.
    Ported verbatim from `equivalents/Rule30Equivalents/WordsAutomata.lean:434`. -/
def OccursThen (b : Nat → Bool) (w : List Bool) (a : Bool) : Prop :=
  ∃ i : Nat, (∀ j (hj : j < w.length), b (i + j) = w[j]) ∧ b (i + w.length) = a

/-- `w` is a right-special factor of `b`: both `w 0` and `w 1` occur in `b`.
    Ported verbatim from `equivalents/Rule30Equivalents/WordsAutomata.lean:438`. -/
def RightSpecial (b : Nat → Bool) (w : List Bool) : Prop :=
  OccursThen b w false ∧ OccursThen b w true

/-- **Theorem 35dq — Window-occurrence witness (`[propext]`, `0 Classical.choice`).**
    The window of length `n` at position `i` occurs at `i`, followed by `b (i + n)`.
    Core port of `WordsAutomata.occursThen_ofFn` (`WordsAutomata.lean:442`). -/
theorem occursThen_ofFn (b : Nat → Bool) (i n : Nat) :
    OccursThen b (List.ofFn fun j : Fin n => b (i + j.val)) (b (i + n)) :=
  ⟨i, fun _ hj => (List.getElem_ofFn hj).symm,
    congrArg (fun k => b (i + k)) List.length_ofFn⟩

/-- **Theorem 35dr — Determinism from absence of right-special factors (`[propext]`, `0 Classical.choice`).**
    If no word of length `n` is right-special, the letter after a window of length `n` is a
    function of the window.
    Constructive port of `WordsAutomata.determined_of_not_rightSpecial` (`WordsAutomata.lean:448`):
    case-splitting `b (i + n)` and `b (i' + n)` before contradiction eliminates `by_contra` and
    `Classical.choice`. -/
theorem determined_of_not_rightSpecial {b : Nat → Bool} {n : Nat}
    (h : ¬ ∃ w : List Bool, w.length = n ∧ RightSpecial b w) {i i' : Nat}
    (hw : ∀ j < n, b (i + j) = b (i' + j)) : b (i + n) = b (i' + n) := by
  let w : List Bool := List.ofFn fun j : Fin n => b (i' + j.val)
  have h1 : OccursThen b w (b (i + n)) :=
    ⟨i, fun j hj =>
      (hw j (Nat.lt_of_lt_of_eq hj List.length_ofFn)).trans
        (List.getElem_ofFn hj).symm,
      congrArg (fun k => b (i + k)) List.length_ofFn⟩
  have h2 : OccursThen b w (b (i' + n)) := occursThen_ofFn b i' n
  cases hb : b (i + n) <;> cases hb' : b (i' + n)
  · rfl
  · rw [hb] at h1
    rw [hb'] at h2
    exact False.elim (h ⟨w, List.length_ofFn, ⟨h1, h2⟩⟩)
  · rw [hb] at h1
    rw [hb'] at h2
    exact False.elim (h ⟨w, List.length_ofFn, ⟨h2, h1⟩⟩)
  · rfl

/-- **Theorem 35ds — Bridge to `Rule30GeneralPeriod.PredictiveWindow` (`[propext]`, `0 Classical.choice`).**
    Absence of right-special words of length `n` is immediately `PredictiveWindow b 0 n`. -/
theorem predictiveWindow_of_not_rightSpecial {b : Nat → Bool} {n : Nat}
    (h : ¬ ∃ w : List Bool, w.length = n ∧ RightSpecial b w) :
    PredictiveWindow b 0 n :=
  fun _ _ _ _ hw => determined_of_not_rightSpecial h hw

#print axioms occursThen_ofFn
#print axioms determined_of_not_rightSpecial
#print axioms predictiveWindow_of_not_rightSpecial

/-- **Theorem 35dt — H4 × 35do Single-Phase Specialization (`[RESTATEMENT]`, `0 sorryAx`, `0 Classical.choice`).**
    Verdict: **restatement (vocabulary specialization of `35dc` + `35do`, not new mathematics)**.
    When `r < P` is the unique false phase in the period block (`hone`), `35dc` and `35do`
    collapse the universal quantifier over all false phases to the single decimated sequence
    `fun m => cell (T + r + m * P) 1`. -/
theorem one_free_bit_iff_decimated_col_plus_one {T P r : Nat} (hP : 0 < P)
    (hcenter : ∀ s, T ≤ s → cell (s + P) 0 = cell s 0)
    (hr : r < P) (hc : cell (T + r) 0 = false)
    (huniq : ∀ r', r' < P → cell (T + r') 0 = false → r' = r) :
    EventuallyPeriodic (fun n => cell n (-1)) ↔
      EventuallyPeriodic (fun m => cell (T + r + m * P) 1) := by
  rw [← or_center_neighbour_iff_col_minus_one hP hcenter,
      center_or_neighbour_iff_false_phases hP hcenter]
  constructor
  · intro hall
    exact hall r hr hc
  · intro hdec r' hr' hc'
    rw [huniq r' hr' hc']
    exact hdec

/-- **Theorem 35du — H4 Single-False-Phase Nonperiodicity (`[RESTATEMENT]`, `0 sorryAx`, `0 Classical.choice`).**
    Verdict: **restatement (direct specialization of `35dp` via `huniq`, not a new lever)**.
    Under `hcenter` and a unique false phase `r < P`, the single decimated sequence
    `fun m => cell (T + r + m * P) 1` cannot be eventually periodic. -/
theorem not_eventuallyPeriodic_decimated_of_one_free_bit {T P r : Nat} (hP : 0 < P)
    (hcenter : ∀ s, T ≤ s → cell (s + P) 0 = cell s 0)
    (huniq : ∀ r', r' < P → cell (T + r') 0 = false → r' = r) :
    ¬ EventuallyPeriodic (fun m => cell (T + r + m * P) 1) := by
  intro hdec
  apply false_of_false_phases_decimated hP hcenter
  intro r' hr' hc'
  rw [huniq r' hr' hc']
  exact hdec

#print axioms one_free_bit_iff_decimated_col_plus_one
#print axioms not_eventuallyPeriodic_decimated_of_one_free_bit



end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
