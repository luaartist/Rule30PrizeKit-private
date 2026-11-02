/-!
# Branch C universal-over-tails exclusion, M=19, k0=4, stages 0..9 (SCRATCH)
Statement: every carrier with a0..a5 = 010100 and Golden-Mean on a6..a19
fails at least one probe of stages 0..9.  Proof = cone locality (indices > 18 are not read)
+ finite check over the 13 free bits (`decide +kernel`, no `native_decide`).
NOT a Branch C exclusion for all (M,k0).  The shape is OUR predicate (see README_BRANCH_C.md).
-/
namespace BranchCExcl

def recoverLeftBit (p q r : Bool) : Bool :=
  xor p (q || r)

def reconLeft (a : Nat → Bool) : Nat → Nat → Bool
  | 0, r => decide (r % 2 = 0)
  | 1, r => if r % 2 = 0 then true else !(a (r / 2))
  | d + 2, r =>
      recoverLeftBit
        (reconLeft a (d + 1) (r + 1))
        (reconLeft a (d + 1) r)
        (reconLeft a d r)

theorem reconLeft_cone_locality (a b : Nat → Bool) :
    ∀ (d r : Nat),
      (∀ i : Nat, 2 * i + 2 ≤ d + r → a i = b i) →
      reconLeft a d r = reconLeft b d r
  | 0, r, _hEq => rfl
  | 1, r, hEq => by
      dsimp [reconLeft]
      by_cases hEven : r % 2 = 0
      · simp [hEven]
      · simp [hEven]
        have hBound : 2 * (r / 2) + 2 ≤ 1 + r := by omega
        rw [hEq (r / 2) hBound]
  | d + 2, r, hEq => by
      dsimp [reconLeft]
      have ih1 := reconLeft_cone_locality a b (d + 1) (r + 1) (fun i hi => hEq i (by omega))
      have ih2 := reconLeft_cone_locality a b (d + 1) r (fun i hi => hEq i (by omega))
      have ih3 := reconLeft_cone_locality a b d r (fun i hi => hEq i (by omega))
      rw [ih1, ih2, ih3]

def stageOk (c : Nat → Bool) (M s : Nat) : Bool :=
  reconLeft c (M + s) s && reconLeft c (M + s) (s + 1)

theorem stageOk_congr (a c : Nat → Bool) (M s : Nat)
    (h : ∀ i, 2 * i + 2 ≤ M + s + (s + 1) → a i = c i) :
    stageOk a M s = stageOk c M s := by
  unfold stageOk
  rw [reconLeft_cone_locality a c (M + s) s (fun i hi => h i (by omega)),
      reconLeft_cone_locality a c (M + s) (s + 1) (fun i hi => h i (by omega))]

def surv (c : Nat → Bool) : Bool :=
  stageOk c 19 0 && stageOk c 19 1 && stageOk c 19 2 && stageOk c 19 3 && stageOk c 19 4 && stageOk c 19 5 && stageOk c 19 6 && stageOk c 19 7 && stageOk c 19 8 && stageOk c 19 9

def cOf (x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : Bool) : Nat → Bool := fun i =>
  match i with
  | 0 => false
  | 1 => true
  | 2 => false
  | 3 => true
  | 4 => false
  | 5 => false
  | 6 => x6
  | 7 => x7
  | 8 => x8
  | 9 => x9
  | 10 => x10
  | 11 => x11
  | 12 => x12
  | 13 => x13
  | 14 => x14
  | 15 => x15
  | 16 => x16
  | 17 => x17
  | 18 => x18
  | _ => false

theorem finite_core : ∀ x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : Bool,
    (!(x6 && x7) && !(x7 && x8) && !(x8 && x9) && !(x9 && x10) && !(x10 && x11) && !(x11 && x12) && !(x12 && x13) && !(x13 && x14) && !(x14 && x15) && !(x15 && x16) && !(x16 && x17) && !(x17 && x18)) = true →
    surv (cOf x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18) = false := by
  decide +kernel

theorem m19_k4_exclusion (a : Nat → Bool)
    (h0 : a 0 = false) (h1 : a 1 = true) (h2 : a 2 = false) (h3 : a 3 = true) (h4 : a 4 = false) (h5 : a 5 = false)
    (hgm : ∀ i, 5 ≤ i → i < 18 → (a i && a (i + 1)) = false) :
    surv a = false := by
  have hAgree : ∀ i : Nat, i ≤ 18 → a i = cOf (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) i := by
    intro i hi
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => rfl
    | 7 => rfl
    | 8 => rfl
    | 9 => rfl
    | 10 => rfl
    | 11 => rfl
    | 12 => rfl
    | 13 => rfl
    | 14 => rfl
    | 15 => rfl
    | 16 => rfl
    | 17 => rfl
    | 18 => rfl
    | n + 19 => omega
  have hS : surv a = surv (cOf (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18)) := by
    unfold surv
    rw [stageOk_congr a (cOf (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18)) 19 0 (fun i hi => hAgree i (by omega)), stageOk_congr a (cOf (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18)) 19 1 (fun i hi => hAgree i (by omega)), stageOk_congr a (cOf (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18)) 19 2 (fun i hi => hAgree i (by omega)), stageOk_congr a (cOf (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18)) 19 3 (fun i hi => hAgree i (by omega)), stageOk_congr a (cOf (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18)) 19 4 (fun i hi => hAgree i (by omega)), stageOk_congr a (cOf (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18)) 19 5 (fun i hi => hAgree i (by omega)), stageOk_congr a (cOf (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18)) 19 6 (fun i hi => hAgree i (by omega)), stageOk_congr a (cOf (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18)) 19 7 (fun i hi => hAgree i (by omega)), stageOk_congr a (cOf (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18)) 19 8 (fun i hi => hAgree i (by omega)), stageOk_congr a (cOf (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18)) 19 9 (fun i hi => hAgree i (by omega))]
  have g6 := hgm 6 (by omega) (by omega)
  have g7 := hgm 7 (by omega) (by omega)
  have g8 := hgm 8 (by omega) (by omega)
  have g9 := hgm 9 (by omega) (by omega)
  have g10 := hgm 10 (by omega) (by omega)
  have g11 := hgm 11 (by omega) (by omega)
  have g12 := hgm 12 (by omega) (by omega)
  have g13 := hgm 13 (by omega) (by omega)
  have g14 := hgm 14 (by omega) (by omega)
  have g15 := hgm 15 (by omega) (by omega)
  have g16 := hgm 16 (by omega) (by omega)
  have g17 := hgm 17 (by omega) (by omega)
  have hg : (!(a 6 && a 7) && !(a 7 && a 8) && !(a 8 && a 9) && !(a 9 && a 10) && !(a 10 && a 11) && !(a 11 && a 12) && !(a 12 && a 13) && !(a 13 && a 14) && !(a 14 && a 15) && !(a 15 && a 16) && !(a 16 && a 17) && !(a 17 && a 18)) = true := by
    simp [g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17]
  rw [hS]
  exact finite_core (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) hg

#print axioms m19_k4_exclusion

end BranchCExcl
