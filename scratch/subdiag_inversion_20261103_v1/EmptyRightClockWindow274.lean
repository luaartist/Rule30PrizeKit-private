import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Certified Period-7 Clock Window in `u empty` and Support Bound `W ≥ 274` for `Psi empty`

This file certifies the concrete period-7 window found in the empty-right trace
`u empty s = drv altCol empty (2 * s + 1) 1`, together with the two-convention vacuum shift
identity explaining why both phase conventions (`altCol(2s) = true` in `Rule30PeriodTwoSideways`
vs `!altCol(2s) = false` in `Rule30PeriodTwo`) yield the exact same window `1 ≤ s ≤ 145` and
clock margin `B = 274`:

1. **1-Step Vacuum Shift Identity (`drv_bnot_altCol_empty_succ`)**:
   Because `empty p = false` for all `p ≥ 1` and `!altCol 0 = false`, step `0 → 1` under
   `fun t => !altCol t` leaves the entire right half empty, so
   `drv (fun t => !altCol t) empty (t + 1) p = drv altCol empty t p`.
   Consequently, odd-step sampling `2 * s + 1` under `!altCol` equals even-step sampling `2 * s`
   under `altCol`.
2. **Full-Time Period-14 Window at Column 1 (`drv_altCol_empty_period14_window_2_291`)**:
   For every `t` with `2 ≤ t` and `t + 14 ≤ 305` (i.e. `2 ≤ t ≤ 291`),
   `drv altCol empty (t + 14) 1 = drv altCol empty t 1`.
   This holds at both odd steps `t = 2 * s + 1` (`1 ≤ s ≤ 145`) and even steps `t = 2 * s`
   (`1 ≤ s ≤ 145`), and breaks at both `t = 306 = 2 * 153` and `t = 307 = 2 * 153 + 1`.
3. **Exact Period-7 Window (`u_empty_period7_window_1_145`)**:
   For every `s` with `1 ≤ s` and `s + 7 ≤ 1 + 151` (`1 ≤ s ≤ 145`),
   `u empty (s + 7) = u empty s`.
4. **Transfer to `zrow (Psi empty)` (`zrow_Psi_empty_period7_window_1_145`)**:
   Via `Psi_free`, for every `s` with `1 ≤ s` and `s + 7 ≤ 1 + 151`,
   `zrow (Psi empty) (2 * (s + 7) + 1) 1 = zrow (Psi empty) (2 * s + 1) 1`.
5. **Clock Margin Bound (`Psi_empty_last_black_ge_274`) & Support Exclusion (`not_Psi_empty_supported_below_274`)**:
   Applying `Rule30ZeroBoundary.free_bits_clock` with `s₀ = 1`, `ℓ = 151`, `p = 7`
   (`2 * ℓ + 2 - 2 * s₀ - 4 * p = 274`), any last black cell `m` of `Psi empty` satisfies
   `274 ≤ m`, and no `W < 274` can bound the support of `Psi empty`.
-/

namespace Ruliology.CellularAutomata
namespace Rule30EmptyRightClockWindow274

open Rule30Jen Rule30ZeroBoundary Rule30Ether Rule30PeriodTwoCoupled Rule30PeriodTwoSideways

/-! ## Section 1: 1-Step Vacuum Shift Identity Between the Two `altCol` Conventions -/

/-- Under the opposite phase convention `fun t => !altCol t` (`false, true, false, true, ...`),
step `1` on `empty` is identical to step `0` under `altCol` (`true, false, true, false, ...`). -/
theorem drv_bnot_altCol_empty_one (p : Nat) :
    drv (fun t => !altCol t) empty 1 p = drv altCol empty 0 p := by
  cases p with
  | zero => decide
  | succ q =>
    cases q with
    | zero => decide
    | succ r => rfl

/-- **1-Step Vacuum Shift Identity**:
For every `t` and `p`, `drv (fun τ => !altCol τ) empty (t + 1) p = drv altCol empty t p`. -/
theorem drv_bnot_altCol_empty_succ : ∀ (t p : Nat),
    drv (fun τ => !altCol τ) empty (t + 1) p = drv altCol empty t p
  | 0, p => drv_bnot_altCol_empty_one p
  | t + 1, 0 => by
    rw [drv_col0, drv_col0]
    unfold altCol
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · rw [show (t + 1 + 1) % 2 = 0 by omega, show (t + 1) % 2 = 1 by omega]; rfl
    · rw [show (t + 1 + 1) % 2 = 1 by omega, show (t + 1) % 2 = 0 by omega]; rfl
  | t + 1, p + 1 => by
    change rule (drv (fun τ => !altCol τ) empty (t + 1) p)
        (drv (fun τ => !altCol τ) empty (t + 1) (p + 1))
        (drv (fun τ => !altCol τ) empty (t + 1) (p + 2)) =
      rule (drv altCol empty t p) (drv altCol empty t (p + 1)) (drv altCol empty t (p + 2))
    rw [drv_bnot_altCol_empty_succ t p,
      drv_bnot_altCol_empty_succ t (p + 1),
      drv_bnot_altCol_empty_succ t (p + 2)]

/-! ## Section 2: Linear-Time Row Evaluator for `drv` -/

/-- Build `[f p, f (p + 1), ..., f (p + n - 1)]`. -/
def buildRow (f : Nat → Bool) : Nat → Nat → List Bool
  | _, 0 => []
  | p, n + 1 => f p :: buildRow f (p + 1) n

/-- Apply `rule` across adjacent triples of a row. -/
def stepTail : List Bool → List Bool
  | a :: b :: c :: rest => rule a b c :: stepTail (b :: c :: rest)
  | _ => []

/-- One time step of a finite prefix of `drv c x`, given the next boundary bit `cNext`. -/
def stepRow (cNext : Bool) (row : List Bool) : List Bool :=
  cNext :: stepTail row

/-- Record column `1` (`row.getD 1 false`) over `k` successive steps starting at time `t`. -/
def traceCol1 (c : Nat → Bool) : Nat → Nat → List Bool → List Bool
  | _, 0, _ => []
  | t, k + 1, row =>
    row.getD 1 false :: traceCol1 c (t + 1) k (stepRow (c (t + 1)) row)

theorem stepTail_buildRow (f : Nat → Bool) : ∀ (p m : Nat),
    stepTail (buildRow f p (m + 2)) =
      buildRow (fun q => rule (f q) (f (q + 1)) (f (q + 2))) p m
  | _, 0 => rfl
  | p, m + 1 => by
    change rule (f p) (f (p + 1)) (f (p + 2)) ::
        stepTail (buildRow f (p + 1) (m + 2)) =
      rule (f p) (f (p + 1)) (f (p + 2)) ::
        buildRow (fun q => rule (f q) (f (q + 1)) (f (q + 2))) (p + 1) m
    rw [stepTail_buildRow f (p + 1) m]

theorem buildRow_drv_succ (c x : Nat → Bool) (t : Nat) : ∀ (p m : Nat),
    buildRow (fun q => rule (drv c x t q) (drv c x t (q + 1)) (drv c x t (q + 2))) p m =
      buildRow (drv c x (t + 1)) (p + 1) m
  | _, 0 => rfl
  | p, m + 1 => by
    change rule (drv c x t p) (drv c x t (p + 1)) (drv c x t (p + 2)) ::
        buildRow (fun q => rule (drv c x t q) (drv c x t (q + 1)) (drv c x t (q + 2))) (p + 1) m =
      drv c x (t + 1) (p + 1) :: buildRow (drv c x (t + 1)) (p + 2) m
    rw [buildRow_drv_succ c x t (p + 1) m]
    rfl

theorem stepRow_buildRow_drv (c x : Nat → Bool) (t m : Nat) :
    stepRow (c (t + 1)) (buildRow (drv c x t) 0 (m + 2)) =
      buildRow (drv c x (t + 1)) 0 (m + 1) := by
  unfold stepRow
  rw [stepTail_buildRow (drv c x t) 0 m, buildRow_drv_succ c x t 0 m]
  rfl

theorem buildRow_getD_one (f : Nat → Bool) (p m : Nat) :
    (buildRow f p (m + 2)).getD 1 false = f (p + 1) := rfl

theorem traceCol1_buildRow_drv (c x : Nat → Bool) : ∀ (t k m : Nat),
    k ≤ m →
    traceCol1 c t k (buildRow (drv c x t) 0 (m + 2)) =
      buildRow (fun τ => drv c x τ 1) t k
  | _, 0, _, _ => rfl
  | _, _ + 1, 0, hk => by omega
  | t, k + 1, m + 1, hk => by
    unfold traceCol1
    rw [buildRow_getD_one (drv c x t) 0 (m + 1), Nat.zero_add,
      stepRow_buildRow_drv c x t (m + 1),
      traceCol1_buildRow_drv c x (t + 1) k m (by omega)]
    rfl

theorem buildRow_drv_zero (c x : Nat → Bool) : ∀ (p m : Nat),
    1 ≤ p → buildRow (drv c x 0) p m = buildRow x p m
  | _, 0, _ => rfl
  | p, m + 1, hp => by
    unfold buildRow
    rw [drv_init c x p hp, buildRow_drv_zero c x (p + 1) m (by omega)]

theorem buildRow_drv_zero_head (c x : Nat → Bool) (m : Nat) :
    buildRow (drv c x 0) 0 (m + 1) = c 0 :: buildRow x 1 m := by
  change drv c x 0 0 :: buildRow (drv c x 0) 1 m = c 0 :: buildRow x 1 m
  rw [drv_col0 c x 0, buildRow_drv_zero c x 1 m (by omega)]

theorem buildRow_getD (f : Nat → Bool) : ∀ (p n i : Nat),
    i < n → (buildRow f p n).getD i false = f (p + i)
  | _, 0, _, hi => by omega
  | p, _ + 1, 0, _ => by simp [buildRow]
  | p, n + 1, i + 1, hi => by
    change (buildRow f (p + 1) n).getD i false = f (p + (i + 1))
    rw [buildRow_getD f (p + 1) n i (by omega), show p + 1 + i = p + (i + 1) by omega]

/-! ## Section 3: Single-Pass Window Comparison & Fast Column-1 Trace of `drv altCol empty` -/

/-- Compare the first `n` elements of `xs` and `ys` in a single pass. -/
def listsAgreeFor : Nat → List Bool → List Bool → Bool
  | 0, _, _ => true
  | n + 1, a :: xs, b :: ys => (a == b) && listsAgreeFor n xs ys
  | _ + 1, _, _ => false

theorem listsAgreeFor_getD : ∀ (n : Nat) (xs ys : List Bool),
    listsAgreeFor n xs ys = true → ∀ i, i < n → xs.getD i false = ys.getD i false
  | 0, _, _, _, _, hi => by omega
  | _ + 1, [], _, h, _, _ => by simp [listsAgreeFor] at h
  | _ + 1, _ :: _, [], h, _, _ => by simp [listsAgreeFor] at h
  | n + 1, a :: xs, b :: ys, h, 0, _ => by
    simp only [listsAgreeFor, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  | n + 1, _ :: xs, _ :: ys, h, i + 1, hi => by
    simp only [listsAgreeFor, Bool.and_eq_true, beq_iff_eq] at h
    exact listsAgreeFor_getD n xs ys h.2 i (by omega)

theorem getD_drop (xs : List Bool) : ∀ (d i : Nat),
    (xs.drop d).getD i false = xs.getD (d + i) false
  | 0, i => by simp
  | _ + 1, _ => by
    cases xs with
    | nil => simp
    | cons a rest =>
      rename_i d i
      change (rest.drop d).getD i false = (a :: rest).getD (d + 1 + i) false
      rw [getD_drop rest d i, show d + 1 + i = (d + i) + 1 by omega]
      rfl

/-- Precomputed list of `drv altCol empty t 1` for `0 ≤ t < 308`. -/
def emptyCol1Trace308 : List Bool :=
  traceCol1 altCol 0 308 (altCol 0 :: buildRow empty 1 309)

theorem emptyCol1Trace308_eq_buildRow :
    emptyCol1Trace308 = buildRow (fun t => drv altCol empty t 1) 0 308 := by
  unfold emptyCol1Trace308
  rw [← buildRow_drv_zero_head altCol empty 309]
  exact traceCol1_buildRow_drv altCol empty 0 308 308 (by omega)

theorem emptyCol1Trace308_getD {t : Nat} (ht : t < 308) :
    emptyCol1Trace308.getD t false = drv altCol empty t 1 := by
  rw [emptyCol1Trace308_eq_buildRow, buildRow_getD _ 0 308 t ht, Nat.zero_add]

theorem u_empty_eq_trace_getD {s : Nat} (hs : s ≤ 153) :
    u empty s = emptyCol1Trace308.getD (2 * s + 1) false := by
  unfold u
  exact (emptyCol1Trace308_getD (by omega)).symm

/-! ## Section 4: Kernel Verification of the Full-Time Period-14 Window `2 ≤ t ≤ 291`
    and the Sampled Period-7 Window `1 ≤ s ≤ 145` -/

set_option maxRecDepth 200000

/-- Single-pass check of period-14 agreement for `290` steps starting at `t = 2`,
 plus the endpoint inequalities at `t = 1`, `t = 292`, and `t = 293`. -/
def checkTraceProperties (l : List Bool) : Bool :=
  listsAgreeFor 290 (l.drop 16) (l.drop 2) &&
  (l.getD 1 false != l.getD 15 false) &&
  (l.getD 293 false != l.getD 307 false) &&
  (l.getD 292 false != l.getD 306 false)

theorem checkTraceProperties_emptyCol1Trace308 :
    checkTraceProperties emptyCol1Trace308 = true := by decide

theorem period14FullTime2to291_listsAgree :
    listsAgreeFor 290 (emptyCol1Trace308.drop 16) (emptyCol1Trace308.drop 2) = true := by
  have h := checkTraceProperties_emptyCol1Trace308
  unfold checkTraceProperties at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

/-- **Full-Time Period-14 Window at Column 1 (`2 ≤ t ≤ 291`)**:
Covers both even steps `t = 2 * s` (`1 ≤ s ≤ 145`) and odd steps `t = 2 * s + 1` (`1 ≤ s ≤ 145`). -/
theorem drv_altCol_empty_period14_window_2_291 :
    ∀ t, 2 ≤ t → t + 14 ≤ 305 → drv altCol empty (t + 14) 1 = drv altCol empty t 1 := by
  intro t ht1 ht2
  rw [← emptyCol1Trace308_getD (by omega), ← emptyCol1Trace308_getD (by omega)]
  have hag := listsAgreeFor_getD 290 (emptyCol1Trace308.drop 16) (emptyCol1Trace308.drop 2)
    period14FullTime2to291_listsAgree (t - 2) (by omega)
  rw [getD_drop, getD_drop, show 16 + (t - 2) = t + 14 by omega,
    show 2 + (t - 2) = t by omega] at hag
  exact hag

/-- **Certified Period-7 Window in `u empty`**:
For every `s` with `1 ≤ s` and `s + 7 ≤ 1 + 151` (`1 ≤ s ≤ 145`),
`u empty (s + 7) = u empty s`. -/
theorem u_empty_period7_window_1_145 :
    ∀ s, 1 ≤ s → s + 7 ≤ 1 + 151 → u empty (s + 7) = u empty s := by
  intro s hs1 hs2
  unfold u
  rw [show 2 * (s + 7) + 1 = (2 * s + 1) + 14 by omega]
  exact drv_altCol_empty_period14_window_2_291 (2 * s + 1) (by omega) (by omega)

/-- **Certified Period-7 Window in the Opposite Phase Convention (`!altCol`)**:
For every `s` with `1 ≤ s` and `s + 7 ≤ 1 + 151` (`1 ≤ s ≤ 145`),
`drv (fun t => !altCol t) empty (2 * (s + 7) + 1) 1 = drv (fun t => !altCol t) empty (2 * s + 1) 1`. -/
theorem u_bnot_altCol_empty_period7_window_1_145 :
    ∀ s, 1 ≤ s → s + 7 ≤ 1 + 151 →
      drv (fun t => !altCol t) empty (2 * (s + 7) + 1) 1 =
        drv (fun t => !altCol t) empty (2 * s + 1) 1 := by
  intro s hs1 hs2
  rw [drv_bnot_altCol_empty_succ (2 * (s + 7)) 1, drv_bnot_altCol_empty_succ (2 * s) 1,
    show 2 * (s + 7) = 2 * s + 14 by omega]
  exact drv_altCol_empty_period14_window_2_291 (2 * s) (by omega) (by omega)

/-- Sharpness at the left endpoint `s = 0` (`u empty 0 = true ≠ false = u empty 7`). -/
theorem u_empty_zero_ne_seven : u empty 0 ≠ u empty 7 := by
  rw [u_empty_eq_trace_getD (by omega), u_empty_eq_trace_getD (by omega)]
  have h := checkTraceProperties_emptyCol1Trace308
  unfold checkTraceProperties at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h.1.1.2

/-- Sharpness at the right endpoint `s = 146` (`u empty 146 = true ≠ false = u empty 153`). -/
theorem u_empty_146_ne_153 : u empty 146 ≠ u empty 153 := by
  rw [u_empty_eq_trace_getD (by omega), u_empty_eq_trace_getD (by omega)]
  have h := checkTraceProperties_emptyCol1Trace308
  unfold checkTraceProperties at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h.1.2

/-- Sharpness at `t = 306 = 2 * 153` (`drv altCol empty 292 1 ≠ drv altCol empty 306 1`),
which breaks the shifted (`!altCol`) period-7 window at `s = 146`. -/
theorem drv_altCol_empty_292_ne_306 :
    drv altCol empty 292 1 ≠ drv altCol empty 306 1 := by
  rw [← emptyCol1Trace308_getD (by omega), ← emptyCol1Trace308_getD (by omega)]
  have h := checkTraceProperties_emptyCol1Trace308
  unfold checkTraceProperties at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h.2

/-- Transfer of the period-7 window to the free bits of `Psi empty`. -/
theorem zrow_Psi_empty_period7_window_1_145 :
    ∀ s, 1 ≤ s → s + 7 ≤ 1 + 151 →
      zrow (Psi empty) (2 * (s + 7) + 1) 1 = zrow (Psi empty) (2 * s + 1) 1 := by
  intro s hs1 hs2
  rw [Psi_free, Psi_free]
  exact congrArg (!·) (u_empty_period7_window_1_145 s hs1 hs2)

/-! ## Section 5: Clock Margin Bound `m ≥ 274` and Support Width Exclusion `W < 274` -/

/-- Every sideways row `Psi R` is black at depth `1`. -/
theorem Psi_one (R : Nat → Bool) : Psi R 1 = true := by
  have h := Psi_inX R 0
  rwa [Nat.mul_zero, zrow_zero_of_pos (Psi R) (by omega)] at h

/-- **Certified Clock Margin Bound (`m ≥ 274`)**:
If `Psi empty` has its last black cell at depth `m ≥ 1`, then `274 ≤ m`. -/
theorem Psi_empty_last_black_ge_274 {m : Nat}
    (hm : 1 ≤ m) (hedge : Psi empty m = true)
    (hfin : ∀ k, m < k → Psi empty k = false) :
    274 ≤ m := by
  have hclock := free_bits_clock hm hedge hfin (Psi_inX empty)
    (s₀ := 1) (ℓ := 151) (p := 7) (by decide) zrow_Psi_empty_period7_window_1_145
  omega

/-- **Exclusion of Support Bounds Below 274 for `Psi empty`**:
No width `W < 274` can bound the support of `Psi empty`. -/
theorem not_Psi_empty_supported_below_274 {W : Nat} (hW : W < 274) :
    ¬ (∀ k, W < k → Psi empty k = false) := by
  intro hsupp
  obtain ⟨m, hm1, hedge, hfin⟩ := last_black (Psi_one empty) W hsupp
  have hm274 : 274 ≤ m := Psi_empty_last_black_ge_274 hm1 hedge hfin
  have hfalse : Psi empty m = false := hsupp m (by omega)
  rw [hedge] at hfalse
  contradiction

#check @drv_bnot_altCol_empty_succ
#check @drv_altCol_empty_period14_window_2_291
#check @u_empty_period7_window_1_145
#check @u_bnot_altCol_empty_period7_window_1_145
#check @u_empty_zero_ne_seven
#check @u_empty_146_ne_153
#check @drv_altCol_empty_292_ne_306
#check @zrow_Psi_empty_period7_window_1_145
#check @Psi_one
#check @Psi_empty_last_black_ge_274
#check @not_Psi_empty_supported_below_274

#print axioms drv_bnot_altCol_empty_succ
#print axioms drv_altCol_empty_period14_window_2_291
#print axioms u_empty_period7_window_1_145
#print axioms u_bnot_altCol_empty_period7_window_1_145
#print axioms u_empty_zero_ne_seven
#print axioms u_empty_146_ne_153
#print axioms drv_altCol_empty_292_ne_306
#print axioms zrow_Psi_empty_period7_window_1_145
#print axioms Psi_empty_last_black_ge_274
#print axioms not_Psi_empty_supported_below_274

end Rule30EmptyRightClockWindow274
end Ruliology.CellularAutomata
