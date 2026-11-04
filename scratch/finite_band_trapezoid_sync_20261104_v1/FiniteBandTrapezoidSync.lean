import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Workstream 2: Finite-Band Trapezoid Synchronization (`1 + 29 * T_lo <= k <= T_hi + 1`) & Post-Synchronization Affine Defect Pivot

This module formalizes the core structural theorems governing finite temporal agreement bands
`T_lo <= t <= T_hi` in `Rule30ZeroBoundary.recon` with **0 `sorryAx`** and **0 `Classical.choice`**:

1. **Finite-Window Pair-Agreement Propagation (`recon_agree_of_pair_agree_window`)**:
   If `recon a K t = recon b K t`, `recon a (K + 1) t = recon b (K + 1) t`, and the upper driver row
   `t + 1` agrees on `K + 1 <= k <= K + L`, then row `t` agrees on the entire interval
   `K <= k <= K + L + 1`.
2. **Post-Synchronization Affine Defect Pivot (`recon_aff_after_pair_agree`)**:
   In the base package, `Rule30ZeroBoundary.recon_aff` (`Rule30ZeroBoundary.lean:593`) proves diagonal
   XOR propagation of the first discrepancy after a prefix starting at `k = 0`. For a **later band**
   `[T_lo, T_hi]` with `T_lo > 0`, `a` and `b` do not agree at `k = 0` on `0 <= t < T_lo`, but instead
   synchronize at depth `K`. `recon_aff_after_pair_agree` proves that once two trajectories agree
   at the horizontal pairs `(K + (d - 1 - s), K + (d - 1 - s) + 1)` along the causal diagonal
   `0 <= s < d`, any discrepancy at `(K + 1, t + d)` propagates bijectively via XOR down to
   `(K + d + 1, t)`:
   `xor (recon a (K + d + 1) t) (recon b (K + d + 1) t) = xor (recon a (K + 1) (t + d)) (recon b (K + 1) (t + d))`.
3. **Finite-Band Trapezoid Synchronization Theorem (`recon_zero_eq_of_temporal_band`)**:
   Combining `recon_local` on a finite temporal agreement band `T_lo <= t <= T_hi` with `T_lo`
   downward applications of a 29-step pair-synchronization law (`PairSync29 b`, certified for
   `b = aPer7` in `EmptyRightPeriod7Sync29.recon_sync29_pair_of_upper_agree`) guarantees agreement at
   `t = 0` on the trapezoid base:
   `1 + 29 * T_lo <= k <= T_hi + 1`.
-/

namespace Ruliology.FiniteBandTrapezoidSync

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary

/-- Step-by-step finite-window propagation: if `recon a · t` and `recon b · t` agree at `(K, K + 1)`
    and their upper rows `t + 1` agree on `[K + 1, K + L]`, then row `t` agrees on `[K, K + L + 1]`. -/
theorem recon_pair_agree_step (a b : Nat → Bool) (t K : Nat) :
    ∀ n : Nat,
      recon a K t = recon b K t →
      recon a (K + 1) t = recon b (K + 1) t →
      (∀ j : Nat, j < n → recon a (K + 1 + j) (t + 1) = recon b (K + 1 + j) (t + 1)) →
      recon a (K + n) t = recon b (K + n) t ∧
      recon a (K + n + 1) t = recon b (K + n + 1) t
  | 0, h0, h1, _ => by
      simpa using And.intro h0 h1
  | n + 1, h0, h1, hup => by
      have ih := recon_pair_agree_step a b t K n h0 h1 (fun j hj => hup j (by omega))
      rcases ih with ⟨hn0, hn1⟩
      refine ⟨hn1, ?_⟩
      have hstep_a : recon a (K + (n + 1) + 1) t =
          xor (recon a (K + n + 1) (t + 1)) (recon a (K + n + 1) t || recon a (K + n) t) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using recon_two a (K + n) t
      have hstep_b : recon b (K + (n + 1) + 1) t =
          xor (recon b (K + n + 1) (t + 1)) (recon b (K + n + 1) t || recon b (K + n) t) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using recon_two b (K + n) t
      have hup_n : recon a (K + n + 1) (t + 1) = recon b (K + n + 1) (t + 1) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hup n (by omega)
      rw [hstep_a, hstep_b, hup_n, hn1, hn0]

/-- Pointwise window corollary of `recon_pair_agree_step`: if `recon a · t` and `recon b · t`
    agree at `(K, K + 1)` and upper row `t + 1` agrees on `K + 1 <= k <= K + L`, then row `t`
    agrees for every `k` in `K <= k <= K + L + 1`. -/
theorem recon_agree_of_pair_agree_window (a b : Nat → Bool) (t K L : Nat)
    (h0 : recon a K t = recon b K t)
    (h1 : recon a (K + 1) t = recon b (K + 1) t)
    (hup : ∀ k : Nat, K + 1 ≤ k → k ≤ K + L → recon a k (t + 1) = recon b k (t + 1)) :
    ∀ k : Nat, K ≤ k → k ≤ K + L + 1 → recon a k t = recon b k t := by
  intro k hk_lo hk_hi
  by_cases hlast : k ≤ K + L
  · let n : Nat := k - K
    have hk_eq : k = K + n := by omega
    have hpair := recon_pair_agree_step a b t K n h0 h1 (fun j hj => hup (K + 1 + j) (by omega) (by omega))
    rw [hk_eq]
    exact hpair.1
  · have hk_eq : k = K + L + 1 := by omega
    have hpair := recon_pair_agree_step a b t K L h0 h1 (fun j hj => hup (K + 1 + j) (by omega) (by omega))
    rw [hk_eq]
    exact hpair.2

/-- Single-step XOR pivot at depth `K + 2`: if `recon a · t` and `recon b · t` agree at `(K, K + 1)`,
    then their XOR difference at `(K + 2, t)` equals their XOR difference at `(K + 1, t + 1)`. -/
theorem recon_xor_step_of_pair_agree (a b : Nat → Bool) (K t : Nat)
    (h0 : recon a K t = recon b K t)
    (h1 : recon a (K + 1) t = recon b (K + 1) t) :
    xor (recon a (K + 2) t) (recon b (K + 2) t) =
      xor (recon a (K + 1) (t + 1)) (recon b (K + 1) (t + 1)) := by
  rw [recon_two a K t, recon_two b K t, h0, h1]
  generalize recon a (K + 1) (t + 1) = x
  generalize recon b (K + 1) (t + 1) = y
  generalize (recon b (K + 1) t || recon b K t) = z
  cases x <;> cases y <;> cases z <;> rfl

/-- **Post-Synchronization Affine Defect Pivot (`recon_aff_after_pair_agree`)**:
    Generalizes `Rule30ZeroBoundary.recon_aff` (`Rule30ZeroBoundary.lean:593`) from prefix agreement
    at `k = 0` to pair agreement along a post-synchronization diagonal:
    if for every `0 <= s < d`, `recon a` and `recon b` agree at the horizontal pair
    `(K + (d - 1 - s), K + (d - 1 - s) + 1)` on row `t + s`, then the XOR discrepancy at
    `(K + 1, t + d)` propagates unattenuated to `(K + d + 1, t)`. -/
theorem recon_aff_after_pair_agree (a b : Nat → Bool) (K : Nat) :
    ∀ (d t : Nat),
      (∀ s : Nat, s < d →
        recon a (K + (d - 1 - s)) (t + s) = recon b (K + (d - 1 - s)) (t + s) ∧
        recon a (K + (d - 1 - s) + 1) (t + s) = recon b (K + (d - 1 - s) + 1) (t + s)) →
      xor (recon a (K + d + 1) t) (recon b (K + d + 1) t) =
        xor (recon a (K + 1) (t + d)) (recon b (K + 1) (t + d))
  | 0, t, _ => by simp
  | d + 1, t, hdiag => by
      have h0 := hdiag 0 (by omega)
      have h0_left : recon a (K + d) t = recon b (K + d) t := by
        simpa [show d + 1 - 1 - 0 = d by omega] using h0.1
      have h0_right : recon a (K + d + 1) t = recon b (K + d + 1) t := by
        simpa [show d + 1 - 1 - 0 = d by omega] using h0.2
      have hstep := recon_xor_step_of_pair_agree a b (K + d) t h0_left h0_right
      have ih := recon_aff_after_pair_agree a b K d (t + 1) (fun s hs => by
        have hs1 := hdiag (s + 1) (by omega)
        have hd_eq : d + 1 - 1 - (s + 1) = d - 1 - s := by omega
        have ht_eq : t + (s + 1) = (t + 1) + s := by omega
        rw [hd_eq, ht_eq] at hs1
        exact hs1)
      have hk_eq : K + (d + 1) + 1 = K + d + 2 := by omega
      have ht_eq : t + (d + 1) = (t + 1) + d := by omega
      rw [hk_eq, hstep, ih, ht_eq]

/-- Abstract 29-step pair-synchronization property for a reference driver `b`
    (certified for `b = aPer7` in `EmptyRightPeriod7Sync29.recon_sync29_pair_of_upper_agree`). -/
def PairSync29 (b : Nat → Bool) : Prop :=
  ∀ (a : Nat → Bool) (t K : Nat),
    1 ≤ K →
    (∀ j : Nat, 1 ≤ j → j ≤ 29 → recon a (K + j) (t + 1) = recon b (K + j) (t + 1)) →
    recon a (K + 29) t = recon b (K + 29) t ∧
    recon a (K + 30) t = recon b (K + 30) t

/-- Single-row trapezoid shrinkage: if `PairSync29 b` holds and row `t + 1` agrees on `[K, M]`
    with `1 <= K` and `K + 29 <= M`, then row `t` agrees on `[K + 29, M + 1]`. -/
theorem recon_window_sync29_step {a b : Nat → Bool} (hsync : PairSync29 b)
    (t K M : Nat) (hK : 1 ≤ K) (hKM : K + 29 ≤ M)
    (hup : ∀ k : Nat, K ≤ k → k ≤ M → recon a k (t + 1) = recon b k (t + 1)) :
    ∀ k : Nat, K + 29 ≤ k → k ≤ M + 1 → recon a k t = recon b k t := by
  intro k hk_lo hk_hi
  by_cases hkM : k ≤ M
  · let K' : Nat := k - 29
    have hK'_ge : 1 ≤ K' := by omega
    have hpair := hsync a t K' hK'_ge (fun j hj1 hj29 => hup (K' + j) (by omega) (by omega))
    have hk_eq : K' + 29 = k := by omega
    rw [← hk_eq]
    exact hpair.1
  · let K' : Nat := k - 30
    have hK'_ge : 1 ≤ K' := by omega
    have hpair := hsync a t K' hK'_ge (fun j hj1 hj29 => hup (K' + j) (by omega) (by omega))
    have hk_eq : K' + 30 = k := by omega
    rw [← hk_eq]
    exact hpair.2

/-- At the bottom of the temporal agreement band `t = T_lo`, `Rule30ZeroBoundary.recon_local`
    guarantees agreement on `1 <= k <= (T_hi - T_lo) + 1`. -/
theorem recon_eq_at_band_base {a b : Nat → Bool} {T_lo T_hi : Nat}
    (hT : T_lo ≤ T_hi)
    (hband : ∀ t : Nat, T_lo ≤ t → t ≤ T_hi → a t = b t) :
    ∀ k : Nat, 1 ≤ k → k ≤ (T_hi - T_lo) + 1 → recon a k T_lo = recon b k T_lo := by
  intro k _ hk_hi
  exact recon_local k T_lo (fun j hj => hband (T_lo + j) (by omega) (by omega))

/-- Downward induction across `m` rows below `T_lo`: if `a` and `b` agree on `T_lo <= t <= T_hi`
    and `1 + 29 * T_lo <= T_hi`, then at row `T_lo - m` (for `m <= T_lo`),
    `recon a k (T_lo - m) = recon b k (T_lo - m)` for all `1 + 29 * m <= k <= (T_hi - T_lo) + 1 + m`. -/
theorem recon_band_sync_downward {a b : Nat → Bool} (hsync : PairSync29 b)
    {T_lo T_hi : Nat} (hT : 1 + 29 * T_lo ≤ T_hi)
    (hband : ∀ t : Nat, T_lo ≤ t → t ≤ T_hi → a t = b t) :
    ∀ m : Nat, m ≤ T_lo →
      ∀ k : Nat, 1 + 29 * m ≤ k → k ≤ (T_hi - T_lo) + 1 + m →
        recon a k (T_lo - m) = recon b k (T_lo - m)
  | 0, _, k, hk_lo, hk_hi => by
      simpa using recon_eq_at_band_base (by omega) hband k (by omega) (by omega)
  | m + 1, hm, k, hk_lo, hk_hi => by
      have ih := recon_band_sync_downward hsync hT hband m (by omega)
      have ht_eq : T_lo - (m + 1) + 1 = T_lo - m := by omega
      have hKM : (1 + 29 * m) + 29 ≤ (T_hi - T_lo) + 1 + m := by omega
      have hstep := @recon_window_sync29_step a b hsync (T_lo - (m + 1)) (1 + 29 * m) ((T_hi - T_lo) + 1 + m)
        (by omega) hKM (fun k' hk'_lo hk'_hi => by
          rw [ht_eq]
          exact ih k' hk'_lo hk'_hi)
      exact hstep k (by omega) (by omega)

/-- **Finite-Band Trapezoid Synchronization Theorem (`recon_zero_eq_of_temporal_band`)**:
    If `PairSync29 b` holds, `1 + 29 * T_lo <= T_hi`, and `a t = b t` on the finite temporal band
    `T_lo <= t <= T_hi`, then at `t = 0`:
    `∀ k, 1 + 29 * T_lo <= k -> k <= T_hi + 1 -> recon a k 0 = recon b k 0`. -/
theorem recon_zero_eq_of_temporal_band {a b : Nat → Bool} (hsync : PairSync29 b)
    {T_lo T_hi : Nat} (hT : 1 + 29 * T_lo ≤ T_hi)
    (hband : ∀ t : Nat, T_lo ≤ t → t ≤ T_hi → a t = b t)
    (k : Nat) (hk_lo : 1 + 29 * T_lo ≤ k) (hk_hi : k ≤ T_hi + 1) :
    recon a k 0 = recon b k 0 := by
  have h := recon_band_sync_downward hsync hT hband T_lo (Nat.le_refl T_lo) k hk_lo (by omega)
  simpa [Nat.sub_self] using h

/-- **WS1-to-WS2 Interface (`recon_agree_window_after_singleton_reset`)**:
    Suppose a shared reset word on row `t + 1` pins both endpoint pairs at `(K_sync, K_sync + 1)`
    on row `t` to the same singleton state `target : Bool × Bool` (as produced by
    `SidewaysResetWords.reconPair_eq_of_runMask` / `recon_sync_of_runMask_fullReset`).
    Then `recon a` and `recon b` agree at `(K_sync, K_sync + 1)`, and if their upper drivers
    `t + 1` continue to agree on `K_sync + 1 <= k <= K_sync + M`, their lower rows `t` agree
    on `K_sync <= k <= K_sync + M + 1`.
    (Scope note: the reset synchronizes the endpoint `(K_sync, K_sync + 1)` only; continued
    lower-row agreement holds across the subsequent upper-row agreement window `[K_sync + 1, K_sync + M]`,
    and breaks via `recon_xor_step_of_pair_agree` at the first subsequent upper-driver discrepancy.) -/
theorem recon_agree_window_after_singleton_reset (a b : Nat → Bool) (t K_sync M : Nat)
    (target : Bool × Bool)
    (ha : (recon a K_sync t, recon a (K_sync + 1) t) = target)
    (hb : (recon b K_sync t, recon b (K_sync + 1) t) = target)
    (hup : ∀ k : Nat, K_sync + 1 ≤ k → k ≤ K_sync + M → recon a k (t + 1) = recon b k (t + 1)) :
    ∀ k : Nat, K_sync ≤ k → k ≤ K_sync + M + 1 → recon a k t = recon b k t := by
  have hab : (recon a K_sync t, recon a (K_sync + 1) t) = (recon b K_sync t, recon b (K_sync + 1) t) :=
    ha.trans hb.symm
  exact recon_agree_of_pair_agree_window a b t K_sync M
    (congrArg Prod.fst hab) (congrArg Prod.snd hab) hup

#print axioms recon_pair_agree_step
#print axioms recon_agree_of_pair_agree_window
#print axioms recon_xor_step_of_pair_agree
#print axioms recon_aff_after_pair_agree
#print axioms recon_window_sync29_step
#print axioms recon_eq_at_band_base
#print axioms recon_band_sync_downward
#print axioms recon_zero_eq_of_temporal_band
#print axioms recon_agree_window_after_singleton_reset

end Ruliology.FiniteBandTrapezoidSync
