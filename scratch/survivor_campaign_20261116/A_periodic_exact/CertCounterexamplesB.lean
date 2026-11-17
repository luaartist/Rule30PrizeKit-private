import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Exact Lean 4 certificates for B's eventually-periodic `010`-avoiding drivers (`C3`, `C4`, `C5`, `C6`)

Each driver has the form `d = alt (!v)` (hence satisfies the unconditional skeleton `d (2 * s) = true`)
and avoids row-1 `010` forever past a small cutoff `K0`:
* `C3` (`v = 100(10)^∞`, gaps in `{2, 3}` from `s = 0`, `K0 = 8`): satisfies BOTH `golden` (`gaps ≥ 2`)
  and `col1_black_among_five` (`gaps ≤ 5`), proving `gaps ∈ {2, 3, 4, 5}` does NOT force 3A.
* `C4` (`v = 1000000(1000)^∞`, gaps in `{4, 7}` from `s = 0`, `K0 = 16`).
* `C5` (`v = 00100(1000)^∞`, gaps in `{3, 4}` from `s = 2`, `K0 = 9`): subset of `{3, 4, 5}`.
* `C6` (`v = 0010000(1000)^∞`, gaps in `{4, 5}` from `s = 2`, `K0 = 16`): subset of `{3, 4, 5}`.

Together, `C5` and `C6` eliminate `{3, 4, 5}` and `gaps ≥ 3` as sufficient conditions for 3A, showing
that banning gap `4` (staying in `{3, 5}`) is essential for any 3A proof.
-/

namespace CertCounterexamplesB

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-! ## Generic eventually-periodic row evaluator and 010-avoidance transfer -/

def foldIdx (T0 P t : Nat) : Nat :=
  if t < T0 + P then t else T0 + (t - T0) % P

theorem foldIdx_bounds {T0 P t : Nat} (hT0 : 1 ≤ T0) (hP : 1 ≤ P) (ht : 1 ≤ t) :
    1 ≤ foldIdx T0 P t ∧ foldIdx T0 P t < T0 + P := by
  unfold foldIdx
  split
  · exact ⟨ht, by assumption⟩
  · have hm : (t - T0) % P < P := Nat.mod_lt _ (by omega)
    omega

theorem foldIdx_succ {T0 P t : Nat} (hT0 : 1 ≤ T0) (hP : 1 ≤ P) :
    foldIdx T0 P (t + 1) = foldIdx T0 P (foldIdx T0 P t + 1) := by
  by_cases hlt : t + 1 < T0 + P
  · have hlt' : t < T0 + P := by omega
    simp [foldIdx, hlt, hlt']
  · unfold foldIdx
    by_cases ht : t < T0 + P
    · have heq : t + 1 = T0 + P := by omega
      simp only [ht, ite_false, ite_true, heq, Nat.lt_irrefl]
    · have hm : (t - T0) % P < P := Nat.mod_lt _ (by omega)
      by_cases h2 : T0 + (t - T0) % P + 1 < T0 + P
      · simp only [hlt, ht, h2, ite_false, ite_true]
        have hsub : t + 1 - T0 = (t - T0) + 1 := by omega
        have hltP : (t - T0) % P + 1 < P := by omega
        rw [hsub, Nat.add_mod, show 1 % P = 1 from Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt hltP]
        omega
      · simp only [hlt, ht, h2, ite_false]
        congr 1
        rw [show t + 1 - T0 = (t - T0) + 1 by omega,
            show T0 + (t - T0) % P + 1 - T0 = (t - T0) % P + 1 by omega,
            Nat.add_mod (t - T0) 1 P, Nat.add_mod ((t - T0) % P) 1 P, Nat.mod_mod]

theorem periodic_mul_from {d : Nat → Bool} {T0 P : Nat}
    (hper : ∀ t, T0 ≤ t → d (t + P) = d t) :
    ∀ m t, T0 ≤ t → d (t + m * P) = d t
  | 0, t, _ => by simp
  | m + 1, t, ht => by
    rw [show t + (m + 1) * P = (t + m * P) + P by rw [Nat.succ_mul]; omega,
        hper _ (by omega), periodic_mul_from hper m t ht]

theorem eval_foldIdx {d : Nat → Bool} {T0 P : Nat} (hP : 1 ≤ P)
    (hper : ∀ t, T0 ≤ t → d (t + P) = d t) (t : Nat) :
    d t = d (foldIdx T0 P t) := by
  unfold foldIdx
  split
  · rfl
  · rename_i hge
    have ht : T0 ≤ t := by omega
    have hdiv : t = (T0 + (t - T0) % P) + ((t - T0) / P) * P := by
      have hdm := Nat.div_add_mod (t - T0) P
      rw [Nat.mul_comm] at hdm
      omega
    have hp := periodic_mul_from hper ((t - T0) / P) (T0 + (t - T0) % P) (by omega)
    rwa [← hdiv] at hp

def epStepList (T0 P : Nat) (a b : List Bool) : List Bool :=
  (List.range (T0 + P - 1)).map fun i =>
    xor (b.getD (foldIdx T0 P (i + 2) - 1) false) (b.getD i false || a.getD i false)

def epInit0 (T0 P : Nat) : List Bool :=
  List.replicate (T0 + P - 1) false

def epInit1 (T0 P : Nat) (d : Nat → Bool) : List Bool :=
  (List.range (T0 + P - 1)).map fun i => d (i + 1)

def epPair (T0 P : Nat) (d : Nat → Bool) : Nat → List Bool × List Bool
  | 0 => (epInit0 T0 P, epInit1 T0 P d)
  | k + 1 => let p := epPair T0 P d k; (p.2, epStepList T0 P p.1 p.2)

theorem epPair_succ (T0 P : Nat) (d : Nat → Bool) (k : Nat) :
    epPair T0 P d (k + 1) = ((epPair T0 P d k).2, epStepList T0 P (epPair T0 P d k).1 (epPair T0 P d k).2) :=
  rfl

theorem epStepList_getD {T0 P : Nat} (a b : List Bool) {i : Nat} (hi : i < T0 + P - 1) :
    (epStepList T0 P a b).getD i false =
      xor (b.getD (foldIdx T0 P (i + 2) - 1) false) (b.getD i false || a.getD i false) := by
  simp [epStepList, List.getD_eq_getElem?_getD, hi]

theorem recon_eq_epPair_both {T0 P : Nat} (hT0 : 1 ≤ T0) (hP : 1 ≤ P)
    {d : Nat → Bool} (hper : ∀ t, T0 ≤ t → d (t + P) = d t) :
    ∀ k : Nat,
      (∀ t, 1 ≤ t → recon d k t = (epPair T0 P d k).1.getD (foldIdx T0 P t - 1) false) ∧
      (∀ t, 1 ≤ t → recon d (k + 1) t = (epPair T0 P d k).2.getD (foldIdx T0 P t - 1) false)
  | 0 => by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have hb := foldIdx_bounds hT0 hP ht
      have hlt : foldIdx T0 P t - 1 < T0 + P - 1 := by omega
      rw [recon]
      simp [epPair, epInit0, List.getD_eq_getElem?_getD, hlt]
    · have hb := foldIdx_bounds hT0 hP ht
      have hlt : foldIdx T0 P t - 1 < T0 + P - 1 := by omega
      rw [recon, eval_foldIdx hP hper t]
      simp [epPair, epInit1, List.getD_eq_getElem?_getD, hlt, show foldIdx T0 P t - 1 + 1 = foldIdx T0 P t by omega]
  | k + 1 => by
    have ih := recon_eq_epPair_both hT0 hP hper k
    refine ⟨ih.2, fun t ht => ?_⟩
    rw [recon_two, ih.2 (t + 1) (by omega), ih.2 t ht, ih.1 t ht]
    have hb := foldIdx_bounds hT0 hP ht
    have hlt : foldIdx T0 P t - 1 < T0 + P - 1 := by omega
    show _ = (epStepList T0 P (epPair T0 P d k).1 (epPair T0 P d k).2).getD (foldIdx T0 P t - 1) false
    rw [epStepList_getD _ _ hlt,
        show foldIdx T0 P t - 1 + 2 = foldIdx T0 P t + 1 by omega,
        ← foldIdx_succ hT0 hP]

theorem recon_eq_epPair {T0 P : Nat} (hT0 : 1 ≤ T0) (hP : 1 ≤ P)
    {d : Nat → Bool} (hper : ∀ t, T0 ≤ t → d (t + P) = d t) (k t : Nat) (ht : 1 ≤ t) :
    recon d k t = (epPair T0 P d k).1.getD (foldIdx T0 P t - 1) false :=
  (recon_eq_epPair_both hT0 hP hper k).1 t ht

theorem epPair_periodic {T0 P : Nat} {d : Nat → Bool} {mu lam : Nat}
    (hcyc : epPair T0 P d (mu + lam) = epPair T0 P d mu) :
    ∀ k, mu ≤ k → epPair T0 P d (k + lam) = epPair T0 P d k := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + mu := ⟨k - mu, by omega⟩
  induction m with
  | zero => simpa [Nat.zero_add] using hcyc
  | succ m ih =>
    rw [show m + 1 + mu + lam = (m + mu + lam) + 1 by omega, epPair_succ, ih (by omega), ← epPair_succ,
        show m + mu + 1 = m + 1 + mu by omega]

theorem epPair_add_mul {T0 P : Nat} {d : Nat → Bool} {mu lam : Nat}
    (hcyc : epPair T0 P d (mu + lam) = epPair T0 P d mu) (k m : Nat) (hk : mu ≤ k) :
    epPair T0 P d (k + m * lam) = epPair T0 P d k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) * lam = (k + m * lam) + lam by rw [Nat.succ_mul]; omega,
        epPair_periodic hcyc (k + m * lam) (by omega), ih]

def no010At (T0 P : Nat) (d : Nat → Bool) (k : Nat) : Bool :=
  let b0 := (epPair T0 P d k).1.getD 0 false
  let b1 := (epPair T0 P d (k + 1)).1.getD 0 false
  let b2 := (epPair T0 P d (k + 2)).1.getD 0 false
  !(!b0 && b1 && !b2)

def checkAvoidsFrom (T0 P : Nat) (d : Nat → Bool) (K0 mu lam : Nat) : Bool :=
  (List.range (mu - (K0 + 1))).all (fun j => no010At T0 P d (K0 + 1 + j)) &&
  (List.range lam).all (fun r => no010At T0 P d (mu + r))

theorem avoids010_of_check {T0 P : Nat} (hT0 : 1 ≤ T0) (hP : 1 ≤ P)
    {d : Nat → Bool} (hper : ∀ t, T0 ≤ t → d (t + P) = d t)
    {K0 mu lam : Nat} (hlam : 1 ≤ lam)
    (hcyc : epPair T0 P d (mu + lam) = epPair T0 P d mu)
    (hchk : checkAvoidsFrom T0 P d K0 mu lam = true) :
    ∀ K : Nat, K0 ≤ K →
      ¬ (recon d (K + 1) 1 = false ∧ recon d (K + 2) 1 = true ∧ recon d (K + 3) 1 = false) := by
  simp only [checkAvoidsFrom, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
  have hpre := hchk.1
  have hcy := hchk.2
  intro K hK ⟨h0, h1, h2⟩
  have hfold1 : foldIdx T0 P 1 - 1 = 0 := by simp [foldIdx, show 1 < T0 + P by omega]
  rw [recon_eq_epPair hT0 hP hper (K + 1) 1 (by omega), hfold1] at h0
  rw [recon_eq_epPair hT0 hP hper (K + 2) 1 (by omega), hfold1] at h1
  rw [recon_eq_epPair hT0 hP hper (K + 3) 1 (by omega), hfold1] at h2
  by_cases hlt : K + 1 < mu
  · have hok := hpre (K - K0) (by omega)
    rw [show K0 + 1 + (K - K0) = K + 1 by omega] at hok
    dsimp only [no010At] at hok
    rw [h0, show K + 1 + 1 = K + 2 by omega, h1, show K + 1 + 2 = K + 3 by omega, h2] at hok
    simp at hok
  · have hge : mu ≤ K + 1 := by omega
    let r := (K + 1 - mu) % lam
    let m := (K + 1 - mu) / lam
    have hr : r < lam := Nat.mod_lt _ (by omega)
    have hdiv : K + 1 - mu = r + m * lam := by
      dsimp only [r, m]
      have hdm := Nat.div_add_mod (K + 1 - mu) lam
      rw [Nat.mul_comm] at hdm
      omega
    have e1 : K + 1 = (mu + r) + m * lam := by omega
    have e2 : K + 2 = (mu + r + 1) + m * lam := by omega
    have e3 : K + 3 = (mu + r + 2) + m * lam := by omega
    rw [e1, epPair_add_mul hcyc (mu + r) m (by omega)] at h0
    rw [e2, epPair_add_mul hcyc (mu + r + 1) m (by omega)] at h1
    rw [e3, epPair_add_mul hcyc (mu + r + 2) m (by omega)] at h2
    have hok := hcy r hr
    dsimp only [no010At] at hok
    rw [h0, h1, h2] at hok
    simp at hok

/-! ## Concrete certificates for C3, C4, C5, C6 -/

/-- `C3`: `v = 100(10)^∞`, gaps in `{2, 3}` from `s = 0` (`golden` + `col1_black_among_five`). -/
def vC3 (s : Nat) : Bool :=
  match s with
  | 0 => true
  | 1 => false
  | 2 => false
  | n + 3 => n % 2 == 0

def dC3 : Nat → Bool := alt (fun s => !vC3 s)

theorem dC3_even (s : Nat) : dC3 (2 * s) = true := alt_even _ s

theorem dC3_periodic (t : Nat) (ht : 6 ≤ t) : dC3 (t + 4) = dC3 t := by
  unfold dC3 alt vC3
  have hm : (t + 4) % 2 = t % 2 := by omega
  rw [hm]
  split
  · rfl
  · dsimp only
    obtain ⟨n, hn⟩ : ∃ n, t / 2 = n + 3 := ⟨t / 2 - 3, by omega⟩
    have hn4 : (t + 4) / 2 = (n + 2) + 3 := by omega
    rw [hn, hn4]
    simp [show (n + 2) % 2 = n % 2 by omega]

theorem C3_cycle_check : epPair 6 4 dC3 (11 + 7) = epPair 6 4 dC3 11 := by decide +kernel
theorem C3_avoid_check : checkAvoidsFrom 6 4 dC3 8 11 7 = true := by decide +kernel

theorem C3_avoids_010_forever :
    ∀ K : Nat, 8 ≤ K →
      ¬ (recon dC3 (K + 1) 1 = false ∧ recon dC3 (K + 2) 1 = true ∧ recon dC3 (K + 3) 1 = false) :=
  avoids010_of_check (by omega) (by omega) dC3_periodic (by omega) C3_cycle_check C3_avoid_check

theorem C3_gaps_in_2_3 :
    ∀ s : Nat, vC3 s = true → vC3 (s + 1) = false ∧ (vC3 (s + 2) = true ∨ vC3 (s + 3) = true) := by
  intro s hs
  rcases s with _ | _ | _ | n
  · decide
  · simp [vC3] at hs
  · simp [vC3] at hs
  · have hm : n % 2 = 0 := by simpa [vC3] using hs
    simp [vC3, show (n + 1) % 2 = 1 by omega, show (n + 2) % 2 = 0 by omega]

/-- `C4`: `v = 1000000(1000)^∞`, gaps in `{4, 7}` from `s = 0`, avoids `010` for `K ≥ 16`. -/
def vC4 (s : Nat) : Bool :=
  if s < 7 then s == 0 else (s - 7) % 4 == 0

def dC4 : Nat → Bool := alt (fun s => !vC4 s)

theorem dC4_even (s : Nat) : dC4 (2 * s) = true := alt_even _ s

theorem dC4_periodic (t : Nat) (ht : 14 ≤ t) : dC4 (t + 8) = dC4 t := by
  unfold dC4 alt vC4
  have hm : (t + 8) % 2 = t % 2 := by omega
  rw [hm]
  split
  · rfl
  · dsimp only
    have h1 : ¬ (t / 2 < 7) := by omega
    have h2 : ¬ ((t + 8) / 2 < 7) := by omega
    simp only [h1, h2, ite_false]
    have hmod : ((t + 8) / 2 - 7) % 4 = (t / 2 - 7) % 4 := by omega
    rw [hmod]

theorem C4_cycle_check : epPair 14 8 dC4 (19 + 7) = epPair 14 8 dC4 19 := by decide +kernel
theorem C4_avoid_check : checkAvoidsFrom 14 8 dC4 16 19 7 = true := by decide +kernel

theorem C4_avoids_010_forever :
    ∀ K : Nat, 16 ≤ K →
      ¬ (recon dC4 (K + 1) 1 = false ∧ recon dC4 (K + 2) 1 = true ∧ recon dC4 (K + 3) 1 = false) :=
  avoids010_of_check (by omega) (by omega) dC4_periodic (by omega) C4_cycle_check C4_avoid_check

/-- `C5`: `v = 00100(1000)^∞`, gaps in `{3, 4}` from `s = 2`, avoids `010` for `K ≥ 9`. -/
def vC5 (s : Nat) : Bool :=
  if s < 5 then s == 2 else (s - 5) % 4 == 0

def dC5 : Nat → Bool := alt (fun s => !vC5 s)

theorem dC5_even (s : Nat) : dC5 (2 * s) = true := alt_even _ s

theorem dC5_periodic (t : Nat) (ht : 10 ≤ t) : dC5 (t + 8) = dC5 t := by
  unfold dC5 alt vC5
  have hm : (t + 8) % 2 = t % 2 := by omega
  rw [hm]
  split
  · rfl
  · dsimp only
    have h1 : ¬ (t / 2 < 5) := by omega
    have h2 : ¬ ((t + 8) / 2 < 5) := by omega
    simp only [h1, h2, ite_false]
    have hmod : ((t + 8) / 2 - 5) % 4 = (t / 2 - 5) % 4 := by omega
    rw [hmod]

theorem C5_cycle_check : epPair 10 8 dC5 (12 + 7) = epPair 10 8 dC5 12 := by decide +kernel
theorem C5_avoid_check : checkAvoidsFrom 10 8 dC5 9 12 7 = true := by decide +kernel

theorem C5_avoids_010_forever :
    ∀ K : Nat, 9 ≤ K →
      ¬ (recon dC5 (K + 1) 1 = false ∧ recon dC5 (K + 2) 1 = true ∧ recon dC5 (K + 3) 1 = false) :=
  avoids010_of_check (by omega) (by omega) dC5_periodic (by omega) C5_cycle_check C5_avoid_check

/-- `C6`: `v = 0010000(1000)^∞`, gaps in `{4, 5}` from `s = 2`, avoids `010` for `K ≥ 16`. -/
def vC6 (s : Nat) : Bool :=
  if s < 7 then s == 2 else (s - 7) % 4 == 0

def dC6 : Nat → Bool := alt (fun s => !vC6 s)

theorem dC6_even (s : Nat) : dC6 (2 * s) = true := alt_even _ s

theorem dC6_periodic (t : Nat) (ht : 14 ≤ t) : dC6 (t + 8) = dC6 t := by
  unfold dC6 alt vC6
  have hm : (t + 8) % 2 = t % 2 := by omega
  rw [hm]
  split
  · rfl
  · dsimp only
    have h1 : ¬ (t / 2 < 7) := by omega
    have h2 : ¬ ((t + 8) / 2 < 7) := by omega
    simp only [h1, h2, ite_false]
    have hmod : ((t + 8) / 2 - 7) % 4 = (t / 2 - 7) % 4 := by omega
    rw [hmod]

theorem C6_cycle_check : epPair 14 8 dC6 (19 + 7) = epPair 14 8 dC6 19 := by decide +kernel
theorem C6_avoid_check : checkAvoidsFrom 14 8 dC6 16 19 7 = true := by decide +kernel

theorem C6_avoids_010_forever :
    ∀ K : Nat, 16 ≤ K →
      ¬ (recon dC6 (K + 1) 1 = false ∧ recon dC6 (K + 2) 1 = true ∧ recon dC6 (K + 3) 1 = false) :=
  avoids010_of_check (by omega) (by omega) dC6_periodic (by omega) C6_cycle_check C6_avoid_check

#print axioms C3_avoids_010_forever
#print axioms C3_gaps_in_2_3
#print axioms C4_avoids_010_forever
#print axioms C5_avoids_010_forever
#print axioms C6_avoids_010_forever

end CertCounterexamplesB
