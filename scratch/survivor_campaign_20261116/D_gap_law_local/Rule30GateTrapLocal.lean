import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Local Kernel-Checked Proof of `u_empty_gaps` (and Unconditional `u_no_adjacent_black`)

Removes the upstream assumption `Rule30GateTrap.u_empty_gaps` directly from the repository's
definitions (`drv`, `altCol`, `empty`, `u`):

1. **Unconditional weaker law (`u_no_adjacent_black`)**: For EVERY right half `R : Nat → Bool` and
   EVERY `s : Nat`, `u R s = true → u R (s + 1) = false`. Discharges the hypothesis of
   `Rule30RecurrenceTarget.recon_4_odd_false_of_gaps` unconditionally in 3 lines by OR-saturation.
2. **Full `(3, 5)` gap law (`u_empty_gaps`)**: Certified via a closed 1727-state width-16 finite
   trap entered at `t₀ = 293` (`s₀ = 146`), represented as 10 compressed binary tries over
   `(even, c, cols 1..16)` and checked in the Lean 4 kernel by `decide`.
-/

namespace Ruliology.CellularAutomata
namespace Rule30GateTrapLocal

open Rule30Jen Rule30ZeroBoundary Rule30Ether Rule30PeriodTwoCoupled Rule30PeriodTwoSideways

/-! ## Section 1: Unconditional 3-line proof of `u R s = true → u R (s + 1) = false` -/

/-- **Unconditional adjacent-black exclusion**: for every right half `R` and every `s`,
    a black cell at `u R s` forces `u R (s + 1) = false` via OR-saturation at column `1`. -/
theorem u_no_adjacent_black (R : Nat → Bool) (s : Nat) (hs : u R s = true) :
    u R (s + 1) = false := by
  have h1 : drv altCol R (2 * s + 1) 1 = true := hs
  have h2 : drv altCol R (2 * s + 2) 1 = true := by
    change rule (drv altCol R (2 * s + 1) 0) (drv altCol R (2 * s + 1) 1)
      (drv altCol R (2 * s + 1) 2) = true
    rw [drv_col0, altCol_odd, h1]
    rfl
  change drv altCol R (2 * (s + 1) + 1) 1 = false
  rw [show 2 * (s + 1) + 1 = (2 * s + 2) + 1 by omega]
  change rule (drv altCol R (2 * s + 2) 0) (drv altCol R (2 * s + 2) 1)
    (drv altCol R (2 * s + 2) 2) = false
  rw [drv_col0, h2, show 2 * s + 2 = 2 * (s + 1) by omega, altCol_even]
  rfl

/-- Exact hypothesis of `Rule30RecurrenceTarget.recon_4_odd_false_of_gaps`, proved without assumptions. -/
theorem u_empty_black_next_white :
    ∀ s : Nat, 146 ≤ s → u empty s = true → u empty (s + 1) = false :=
  fun s _ hs => u_no_adjacent_black empty s hs

/-- Depth-4 reconstruction at odd times of `Psi empty` is `false` for all `s`. -/
theorem recon_4_odd_false (s : Nat) :
    recon (fun t => zrow (Psi empty) t 1) 4 (2 * s + 1) = false := by
  have d2e : ∀ k, recon (fun t => zrow (Psi empty) t 1) 2 (2 * k) = u empty k := by
    intro k
    show xor (recon (fun t => zrow (Psi empty) t 1) 1 (2 * k + 1))
      (recon (fun t => zrow (Psi empty) t 1) 1 (2 * k) ||
        recon (fun t => zrow (Psi empty) t 1) 0 (2 * k)) = u empty k
    have r1a : recon (fun t => zrow (Psi empty) t 1) 1 (2 * k + 1) = zrow (Psi empty) (2 * k + 1) 1 := rfl
    have r1b : recon (fun t => zrow (Psi empty) t 1) 1 (2 * k) = zrow (Psi empty) (2 * k) 1 := rfl
    have r0 : recon (fun t => zrow (Psi empty) t 1) 0 (2 * k) = false := rfl
    rw [r1a, r1b, r0, Psi_free, Psi_col, alt_even]
    unfold u
    cases drv altCol empty (2 * k + 1) 1 <;> rfl
  have d2o : ∀ k, recon (fun t => zrow (Psi empty) t 1) 2 (2 * k + 1) = u empty k := by
    intro k
    show xor (recon (fun t => zrow (Psi empty) t 1) 1 (2 * k + 2))
      (recon (fun t => zrow (Psi empty) t 1) 1 (2 * k + 1) ||
        recon (fun t => zrow (Psi empty) t 1) 0 (2 * k + 1)) = u empty k
    have r1a : recon (fun t => zrow (Psi empty) t 1) 1 (2 * k + 2) = zrow (Psi empty) (2 * (k + 1)) 1 := rfl
    have r1b : recon (fun t => zrow (Psi empty) t 1) 1 (2 * k + 1) = zrow (Psi empty) (2 * k + 1) 1 := rfl
    have r0 : recon (fun t => zrow (Psi empty) t 1) 0 (2 * k + 1) = false := rfl
    rw [r1a, r1b, r0, Psi_col, alt_even, Psi_free]
    unfold u
    cases drv altCol empty (2 * k + 1) 1 <;> rfl
  have d3e : ∀ k, recon (fun t => zrow (Psi empty) t 1) 3 (2 * k) = !(u empty k) := by
    intro k
    show xor (recon (fun t => zrow (Psi empty) t 1) 2 (2 * k + 1))
      (recon (fun t => zrow (Psi empty) t 1) 2 (2 * k) ||
        recon (fun t => zrow (Psi empty) t 1) 1 (2 * k)) = !(u empty k)
    have r1 : recon (fun t => zrow (Psi empty) t 1) 1 (2 * k) = zrow (Psi empty) (2 * k) 1 := rfl
    rw [d2o, d2e, r1, Psi_col, alt_even]
    cases u empty k <;> rfl
  have d3o : ∀ k, recon (fun t => zrow (Psi empty) t 1) 3 (2 * k + 1) = !(u empty (k + 1)) := by
    intro k
    show xor (recon (fun t => zrow (Psi empty) t 1) 2 (2 * k + 2))
      (recon (fun t => zrow (Psi empty) t 1) 2 (2 * k + 1) ||
        recon (fun t => zrow (Psi empty) t 1) 1 (2 * k + 1)) = !(u empty (k + 1))
    have r1 : recon (fun t => zrow (Psi empty) t 1) 1 (2 * k + 1) = zrow (Psi empty) (2 * k + 1) 1 := rfl
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, d2e, d2o, r1, Psi_free]
    unfold u
    cases drv altCol empty (2 * k + 1) 1 <;> cases drv altCol empty (2 * (k + 1) + 1) 1 <;> rfl
  show xor (recon (fun t => zrow (Psi empty) t 1) 3 (2 * s + 2))
    (recon (fun t => zrow (Psi empty) t 1) 3 (2 * s + 1) ||
      recon (fun t => zrow (Psi empty) t 1) 2 (2 * s + 1)) = false
  rw [show 2 * s + 2 = 2 * (s + 1) by omega, d3e, d3o, d2o]
  cases hv : u empty s with
  | false => cases u empty (s + 1) <;> rfl
  | true => rw [u_no_adjacent_black empty s hv]; rfl

/-! ## Section 2: Row evaluator and base state at `t = 293` (`s = 146`) -/

def buildRow (f : Nat → Bool) : Nat → Nat → List Bool
  | _, 0 => []
  | p, n + 1 => f p :: buildRow f (p + 1) n

def stepTail : List Bool → List Bool
  | a :: b :: c :: rest => rule a b c :: stepTail (b :: c :: rest)
  | _ => []

def stepRow (cNext : Bool) (row : List Bool) : List Bool :=
  cNext :: stepTail row

def runRows : Nat → Nat → List Bool → List Bool
  | _, 0, row => row
  | t, k + 1, row => runRows (t + 1) k (stepRow (altCol (t + 1)) row)

theorem buildRow_succ (f : Nat → Bool) : ∀ (p n : Nat),
    buildRow f p n ++ [f (p + n)] = buildRow f p (n + 1)
  | p, 0 => rfl
  | p, n + 1 => by
    show f p :: (buildRow f (p + 1) n ++ [f (p + (n + 1))]) = f p :: buildRow f (p + 1) (n + 1)
    rw [show p + (n + 1) = (p + 1) + n by omega, buildRow_succ f (p + 1) n]

theorem stepTail_buildRow (f : Nat → Bool) : ∀ (p m : Nat),
    stepTail (buildRow f p (m + 2)) =
      buildRow (fun q => rule (f q) (f (q + 1)) (f (q + 2))) p m
  | _, 0 => rfl
  | p, m + 1 => by
    change rule (f p) (f (p + 1)) (f (p + 2)) :: stepTail (buildRow f (p + 1) (m + 2)) =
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

theorem runRows_buildRow_drv (x : Nat → Bool) : ∀ (t k m : Nat),
    runRows t k (buildRow (drv altCol x t) 0 (m + k + 1)) =
      buildRow (drv altCol x (t + k)) 0 (m + 1)
  | t, 0, m => rfl
  | t, k + 1, m => by
    unfold runRows
    rw [show m + (k + 1) + 1 = (m + k) + 2 by omega,
      stepRow_buildRow_drv altCol x t (m + k),
      runRows_buildRow_drv x (t + 1) k m,
      show t + 1 + k = t + (k + 1) by omega]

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

/-- The 16-column window `[drv altCol empty t 1, ..., drv altCol empty t 16]`. -/
def win16 (t : Nat) : List Bool := buildRow (drv altCol empty t) 1 16

theorem win16_headD (t : Nat) : (win16 t).headD false = drv altCol empty t 1 := rfl

theorem win16_succ (t : Nat) :
    win16 (t + 1) = stepTail (altCol t :: (win16 t ++ [drv altCol empty t 17])) := by
  have e1 : win16 t ++ [drv altCol empty t 17] = buildRow (drv altCol empty t) 1 17 :=
    buildRow_succ (drv altCol empty t) 1 16
  have e2 : altCol t :: buildRow (drv altCol empty t) 1 17 = buildRow (drv altCol empty t) 0 18 := by
    change altCol t :: buildRow (drv altCol empty t) 1 17 =
      drv altCol empty t 0 :: buildRow (drv altCol empty t) 1 17
    rw [drv_col0]
  rw [e1, e2, stepTail_buildRow (drv altCol empty t) 0 16, buildRow_drv_succ]
  rfl

def w293 : List Bool := [true, true, true, false, false, false, false, false, true, false, false, false, false, false, true, true]

set_option maxRecDepth 200000

def row293Prefix : List Bool := runRows 0 293 (altCol 0 :: buildRow empty 1 309)

theorem row293Prefix_eq_drv : row293Prefix = drv altCol empty 293 0 :: win16 293 := by
  unfold row293Prefix
  rw [← buildRow_drv_zero_head altCol empty 309,
    show 309 + 1 = 16 + 293 + 1 by omega,
    runRows_buildRow_drv empty 0 293 16]
  rfl

theorem row293Prefix_val : row293Prefix = false :: w293 := by decide

theorem win16_293_eq : win16 293 = w293 := by
  have h := row293Prefix_val
  rw [row293Prefix_eq_drv] at h
  exact List.tail_eq_of_cons_eq h

/-- `u empty 146 = true`. -/
theorem u_empty_146 : u empty 146 = true := by
  unfold u
  rw [show 2 * 146 + 1 = 293 by omega, ← win16_headD 293, win16_293_eq]
  rfl

/-! ## Section 3: Closed 1727-state binary-trie trap certificate -/

inductive Trie where
  | empty : Trie
  | leaf : Trie
  | node : Trie → Trie → Trie

def Trie.mem : Trie → List Bool → Bool
  | .leaf, [] => true
  | .node l _, false :: bs => l.mem bs
  | .node _ r, true :: bs => r.mem bs
  | _, _ => false

def trieList : List Trie := [
  (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty Trie.leaf)) Trie.empty) Trie.empty) Trie.empty) Trie.empty) Trie.empty)) Trie.empty) Trie.empty) (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))))) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty)))))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))) Trie.empty))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) Trie.empty) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty)))))) Trie.empty))) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) Trie.empty) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) Trie.empty))) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) Trie.empty) Trie.empty)))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) Trie.empty))))))) Trie.empty)) Trie.empty)))),
  (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty))))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))))))) Trie.empty) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))) Trie.empty) Trie.empty) Trie.empty))) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))))))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty))))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) Trie.empty) Trie.empty))))) Trie.empty) (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty))) Trie.empty)) Trie.empty) Trie.empty))) Trie.empty))))) Trie.empty),
  (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) Trie.empty) Trie.empty) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))))))) Trie.empty)) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))))) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.empty Trie.leaf)))))) Trie.empty))))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) Trie.empty)) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) Trie.empty))))) Trie.empty))))) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.empty Trie.leaf)))) Trie.empty) Trie.empty) Trie.empty)) Trie.empty))) Trie.empty) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))))) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty) Trie.empty)) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))))))) Trie.empty)) Trie.empty)))) Trie.empty) Trie.empty),
  (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) Trie.empty)) Trie.empty) Trie.empty)))) Trie.empty) Trie.empty) (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))) Trie.empty) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty) Trie.empty))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty)))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) Trie.empty) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) Trie.empty)))) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) Trie.empty) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))))) Trie.empty) Trie.empty) Trie.empty)))) Trie.empty)) Trie.empty),
  (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)))) Trie.empty) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) Trie.empty))))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) Trie.empty) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))))) (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))))))))))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) Trie.empty) Trie.empty) Trie.empty)))) (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))))) Trie.empty)) Trie.empty))))) Trie.empty) Trie.empty) Trie.empty),
  (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) Trie.empty) Trie.empty) Trie.empty) Trie.empty) Trie.empty)) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))) Trie.empty)) Trie.empty))))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) Trie.empty) Trie.empty) Trie.empty)))) Trie.empty) Trie.empty) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) Trie.empty) Trie.empty) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))))) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) Trie.empty))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))))))) Trie.empty)))) Trie.empty) Trie.empty)),
  (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty)) Trie.empty)))) Trie.empty)) Trie.empty) (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) Trie.empty)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty))))))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))))) Trie.empty) Trie.empty) Trie.empty)))) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) Trie.empty))) Trie.empty)) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty) Trie.empty) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) Trie.empty) Trie.empty))) Trie.empty)) Trie.empty)) Trie.empty))),
  (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) Trie.empty) Trie.empty) (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))))) Trie.empty)) Trie.empty) Trie.empty) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.empty) (Trie.node Trie.leaf Trie.leaf)) Trie.empty) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty)) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty))))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))))))) Trie.empty) (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) Trie.empty) Trie.empty))) Trie.empty)) Trie.empty)) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))) Trie.empty) (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty) Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) Trie.empty))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty)))))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))) (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))))))))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) Trie.empty)) Trie.empty)))) Trie.empty) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.empty) (Trie.node Trie.leaf Trie.leaf)) Trie.empty))) Trie.empty))) Trie.empty) Trie.empty)))))) Trie.empty),
  (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))))) Trie.empty))) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty))))) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) Trie.empty))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)))))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))))))) Trie.empty)) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))))))) Trie.empty) Trie.empty))) Trie.empty) Trie.empty)))),
  (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty))))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))))))) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) Trie.empty) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) Trie.empty)) Trie.empty) Trie.empty)) Trie.empty) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))))) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) Trie.empty) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))))))) Trie.empty) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.empty)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf))))) (Trie.node (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)))) Trie.empty)) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty))))) (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node (Trie.node (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))))) (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.leaf))) (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.leaf Trie.leaf)))) (Trie.node Trie.empty (Trie.node Trie.empty (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf))))) (Trie.node Trie.empty (Trie.node (Trie.node (Trie.node (Trie.node Trie.empty Trie.leaf) (Trie.node Trie.leaf Trie.leaf)) (Trie.node (Trie.node Trie.leaf Trie.leaf) Trie.empty)) (Trie.node (Trie.node (Trie.node Trie.leaf Trie.leaf) (Trie.node Trie.empty Trie.leaf)) (Trie.node Trie.empty (Trie.node Trie.leaf Trie.empty)))))) Trie.empty))) Trie.empty)) Trie.empty))) Trie.empty) Trie.empty)
]

def inTrap (even : Bool) (c : Nat) (st : List Bool) : Bool :=
  if c < 5 then (trieList.getD ((if even then 5 else 0) + c) .empty).mem st else false

def checkStep (even : Bool) (c : Nat) (st : List Bool) : Bool :=
  let neven := !even
  [false, true].all fun x =>
    let ns := stepTail (even :: (st ++ [x]))
    if even then
      let b := ns.headD false
      let d := c + 1
      if b then (d == 3 || d == 5) && inTrap neven 0 ns
      else decide (d < 5) && inTrap neven d ns
    else
      inTrap neven c ns

def checkTrieAux (even : Bool) (c : Nat) (revAcc : List Bool) : Trie → Bool
  | .empty => true
  | .leaf => checkStep even c revAcc.reverse
  | .node l r =>
    checkTrieAux even c (false :: revAcc) l && checkTrieAux even c (true :: revAcc) r

def trapPairs : List (Bool × Nat) :=
  [(false,0),(false,1),(false,2),(false,3),(false,4),
   (true,0),(true,1),(true,2),(true,3),(true,4)]

def checkAllTries : Bool :=
  trapPairs.all fun (ev, c) =>
    checkTrieAux ev c [] (trieList.getD ((if ev then 5 else 0) + c) .empty)

theorem trap_trie_ok : checkAllTries = true := by decide

theorem start_in_trap : inTrap (altCol 293) 0 (win16 293) = true := by
  rw [win16_293_eq]
  decide

theorem checkTrieAux_sound (even : Bool) (c : Nat) :
    ∀ (tr : Trie) (revAcc st : List Bool),
      checkTrieAux even c revAcc tr = true →
      tr.mem st = true →
      checkStep even c (revAcc.reverse ++ st) = true
  | .empty, _, _, _, hmem => by simp [Trie.mem] at hmem
  | .leaf, revAcc, st, hchk, hmem => by
    cases st with
    | nil =>
      simp only [List.append_nil]
      exact hchk
    | cons _ _ => simp [Trie.mem] at hmem
  | .node l r, revAcc, st, hchk, hmem => by
    cases st with
    | nil => simp [Trie.mem] at hmem
    | cons b bs =>
      unfold checkTrieAux at hchk
      rw [Bool.and_eq_true] at hchk
      cases b with
      | false =>
        simp only [Trie.mem] at hmem
        have ih := checkTrieAux_sound even c l (false :: revAcc) bs hchk.1 hmem
        simpa [List.reverse_cons, List.append_assoc] using ih
      | true =>
        simp only [Trie.mem] at hmem
        have ih := checkTrieAux_sound even c r (true :: revAcc) bs hchk.2 hmem
        simpa [List.reverse_cons, List.append_assoc] using ih

theorem inTrap_idx_lt {even : Bool} {c : Nat} {st : List Bool}
    (h : inTrap even c st = true) : c < 5 := by
  unfold inTrap at h
  split at h
  · assumption
  · exact Bool.noConfusion h

theorem inTrap_mem_trapPairs {even : Bool} {c : Nat} {st : List Bool}
    (h : inTrap even c st = true) : (even, c) ∈ trapPairs := by
  have hc := inTrap_idx_lt h
  match even, c, hc with
  | false, 0, _ => decide
  | false, 1, _ => decide
  | false, 2, _ => decide
  | false, 3, _ => decide
  | false, 4, _ => decide
  | true, 0, _ => decide
  | true, 1, _ => decide
  | true, 2, _ => decide
  | true, 3, _ => decide
  | true, 4, _ => decide
  | _, _ + 5, hlt => exact absurd hlt (by omega)

theorem inTrap_step {even : Bool} {c : Nat} {st : List Bool}
    (h : inTrap even c st = true) (x : Bool) :
    let ns := stepTail (even :: (st ++ [x]))
    if even then
      let b := ns.headD false
      let d := c + 1
      if b then (d = 3 ∨ d = 5) ∧ inTrap (!even) 0 ns
      else d < 5 ∧ inTrap (!even) d ns
    else
      inTrap (!even) c ns := by
  have hc : c < 5 := inTrap_idx_lt h
  have hmem := inTrap_mem_trapPairs h
  have hall := List.all_eq_true.1 trap_trie_ok (even, c) hmem
  unfold inTrap at h
  simp only [hc, ↓reduceIte] at h
  have hchk := checkTrieAux_sound even c _ [] st hall h
  simp only [List.reverse_nil, List.nil_append] at hchk
  have hstep := List.all_eq_true.1 hchk x (by cases x <;> simp)
  dsimp only
  cases even
  · simpa using hstep
  · dsimp only at hstep ⊢
    cases hb : (stepTail (true :: (st ++ [x]))).headD false
    · rw [hb] at hstep
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep ⊢
      exact hstep
    · rw [hb] at hstep
      simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hstep ⊢
      exact hstep

/-! ## Section 4: Trajectory invariance from `t = 293` and proof of `u_empty_gaps` -/

/-- Counter of odd steps since the last black cell of `u empty`, starting from `t = 293` (`s = 146`). -/
def gapCount : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if altCol (293 + n) then
      if drv altCol empty (293 + n + 1) 1 then 0 else gapCount n + 1
    else
      gapCount n

theorem gapCount_succ (n : Nat) :
    gapCount (n + 1) =
      if altCol (293 + n) then
        if drv altCol empty (293 + n + 1) 1 then 0 else gapCount n + 1
      else
        gapCount n := rfl

theorem altCol_succ (t : Nat) : altCol (t + 1) = !(altCol t) := by
  unfold altCol
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) % 2 = 1 by omega, h]; rfl
  · rw [show (t + 1) % 2 = 0 by omega, h]; rfl

theorem trap_invariant (n : Nat) :
    inTrap (altCol (293 + n)) (gapCount n) (win16 (293 + n)) = true := by
  induction n with
  | zero => exact start_in_trap
  | succ n ih =>
    have hs := inTrap_step ih (drv altCol empty (293 + n) 17)
    rw [← win16_succ (293 + n)] at hs
    have hev : altCol (293 + (n + 1)) = !(altCol (293 + n)) := by
      rw [show 293 + (n + 1) = (293 + n) + 1 by omega, altCol_succ]
    rw [hev, show 293 + (n + 1) = (293 + n) + 1 by omega, gapCount_succ]
    cases hpar : altCol (293 + n)
    · rw [hpar] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢; exact hs
    · rw [hpar] at hs
      simp only [↓reduceIte] at hs ⊢
      rw [win16_headD] at hs
      cases hb : drv altCol empty (293 + n + 1) 1
      · rw [hb] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢; exact hs.2
      · rw [hb] at hs; simp only [↓reduceIte] at hs ⊢; exact hs.2

theorem gap_even_step (k : Nat) :
    (if u empty (146 + k + 1) then
      gapCount (2 * k) + 1 = 3 ∨ gapCount (2 * k) + 1 = 5
     else
      gapCount (2 * k) + 1 < 5) ∧
    gapCount (2 * (k + 1)) =
      if u empty (146 + k + 1) then 0 else gapCount (2 * k) + 1 := by
  have hev0 : altCol (293 + 2 * k) = false := by
    unfold altCol
    rw [show (293 + 2 * k) % 2 = 1 by omega]
    rfl
  have hev1 : altCol (293 + (2 * k + 1)) = true := by
    unfold altCol
    rw [show (293 + (2 * k + 1)) % 2 = 0 by omega]
    rfl
  have hg1 : gapCount (2 * k + 1) = gapCount (2 * k) := by
    rw [gapCount_succ, hev0]; rfl
  have hg2 : gapCount (2 * (k + 1)) =
      if drv altCol empty (293 + (2 * k + 1) + 1) 1 then 0 else gapCount (2 * k) + 1 := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, gapCount_succ, hev1, hg1]
    rfl
  have hu : drv altCol empty (293 + (2 * k + 1) + 1) 1 = u empty (146 + k + 1) := by
    unfold u
    rw [show 2 * (146 + k + 1) + 1 = 293 + (2 * k + 1) + 1 by omega]
  have hs := inTrap_step (trap_invariant (2 * k + 1)) (drv altCol empty (293 + (2 * k + 1)) 17)
  rw [← win16_succ (293 + (2 * k + 1)), hev1] at hs
  dsimp only at hs
  rw [win16_headD, hg1, hu] at hs
  rw [hg2, hu]
  simp only [↓reduceIte] at hs
  cases hb : u empty (146 + k + 1)
  · rw [hb] at hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    exact ⟨hs.1, trivial⟩
  · rw [hb] at hs
    simp only [↓reduceIte] at hs ⊢
    exact ⟨hs.1, trivial⟩

theorem gapCount_zero_of_black (k : Nat) (hk : u empty (146 + k) = true) :
    gapCount (2 * k) = 0 := by
  cases k with
  | zero => rfl
  | succ k' =>
    have h2 := (gap_even_step k').2
    rw [show 146 + k' + 1 = 146 + (k' + 1) by omega, hk] at h2
    exact h2

/-- **Next-black gap step from `s = 146`**: every black cell of `u empty` at `s ≥ 146`
    is followed by white cells and a black cell at either `s + 3` or `s + 5`. -/
theorem u_empty_gaps_step :
    ∀ s : Nat, 146 ≤ s → u empty s = true →
      (u empty (s + 1) = false ∧ u empty (s + 2) = false ∧ u empty (s + 3) = true) ∨
      (u empty (s + 1) = false ∧ u empty (s + 2) = false ∧ u empty (s + 3) = false ∧
        u empty (s + 4) = false ∧ u empty (s + 5) = true) := by
  intro s hs hbs
  obtain ⟨k, rfl⟩ : ∃ k, s = 146 + k := ⟨s - 146, by omega⟩
  have hc0 : gapCount (2 * k) = 0 := gapCount_zero_of_black k hbs
  -- step 1: s + 1
  have h1 := gap_even_step k
  rw [hc0] at h1
  have hb1 : u empty (146 + k + 1) = false := by
    cases h : u empty (146 + k + 1)
    · rfl
    · rw [h] at h1; simp at h1
  have hc1 : gapCount (2 * (k + 1)) = 1 := by
    have h1' := h1.2; rw [hb1] at h1'; exact h1'
  -- step 2: s + 2
  have h2 := gap_even_step (k + 1)
  rw [hc1, show 146 + (k + 1) + 1 = 146 + k + 2 by omega] at h2
  have hb2 : u empty (146 + k + 2) = false := by
    cases h : u empty (146 + k + 2)
    · rfl
    · rw [h] at h2; simp at h2
  have hc2 : gapCount (2 * (k + 2)) = 2 := by
    have h2' := h2.2; rw [hb2] at h2'; rw [show k + 2 = (k + 1) + 1 by omega]; exact h2'
  -- step 3: s + 3
  have hb3_cases : u empty (146 + k + 3) = true ∨ u empty (146 + k + 3) = false := by
    cases u empty (146 + k + 3) <;> simp
  rcases hb3_cases with hb3 | hb3
  · exact Or.inl ⟨hb1, hb2, hb3⟩
  · have h3 := gap_even_step (k + 2)
    rw [hc2, show 146 + (k + 2) + 1 = 146 + k + 3 by omega, hb3] at h3
    have hc3 : gapCount (2 * (k + 3)) = 3 := by
      rw [show k + 3 = (k + 2) + 1 by omega]; simpa using h3.2
    -- step 4: s + 4
    have h4 := gap_even_step (k + 3)
    rw [hc3, show 146 + (k + 3) + 1 = 146 + k + 4 by omega] at h4
    have hb4 : u empty (146 + k + 4) = false := by
      cases h : u empty (146 + k + 4)
      · rfl
      · rw [h] at h4; simp at h4
    have hc4 : gapCount (2 * (k + 4)) = 4 := by
      have h4' := h4.2; rw [hb4] at h4'; rw [show k + 4 = (k + 3) + 1 by omega]; exact h4'
    -- step 5: s + 5
    have h5 := gap_even_step (k + 4)
    rw [hc4, show 146 + (k + 4) + 1 = 146 + k + 5 by omega] at h5
    have hb5 : u empty (146 + k + 5) = true := by
      cases h : u empty (146 + k + 5)
      · rw [h] at h5; simp at h5
      · rfl
    exact Or.inr ⟨hb1, hb2, hb3, hb4, hb5⟩

/-- **Main gap law (`u_empty_gaps`)**:
    1. `u empty 146 = true`;
    2. From `s = 146`, every black cell has a subsequent black cell within 5 steps;
    3. Consecutive black cells `i < j` (with `146 ≤ i`) have `j - i = 3` or `j - i = 5`. -/
theorem u_empty_gaps :
    u empty 146 = true ∧
    (∀ i : Nat, 146 ≤ i → u empty i = true → ∃ j, i < j ∧ u empty j = true) ∧
    (∀ i j : Nat, 146 ≤ i → i < j → u empty i = true → u empty j = true →
      (∀ k : Nat, i < k → k < j → u empty k = false) → j - i = 3 ∨ j - i = 5) := by
  refine ⟨u_empty_146, fun i hi hbi => ?_, fun i j hi hij hbi hbj hmid => ?_⟩
  · rcases u_empty_gaps_step i hi hbi with ⟨_, _, h3⟩ | ⟨_, _, _, _, h5⟩
    · exact ⟨i + 3, by omega, h3⟩
    · exact ⟨i + 5, by omega, h5⟩
  · rcases u_empty_gaps_step i hi hbi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
    · rcases (show j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ i + 3 < j by omega) with
        rfl | rfl | rfl | hgt
      · rw [h1] at hbj; exact Bool.noConfusion hbj
      · rw [h2] at hbj; exact Bool.noConfusion hbj
      · left; omega
      · exfalso; have hf := hmid (i + 3) (by omega) hgt; rw [h3] at hf; exact Bool.noConfusion hf
    · rcases (show j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5 ∨ i + 5 < j by omega) with
        rfl | rfl | rfl | rfl | rfl | hgt
      · rw [h1] at hbj; exact Bool.noConfusion hbj
      · rw [h2] at hbj; exact Bool.noConfusion hbj
      · rw [h3] at hbj; exact Bool.noConfusion hbj
      · rw [h4] at hbj; exact Bool.noConfusion hbj
      · right; omega
      · exfalso; have hf := hmid (i + 5) (by omega) hgt; rw [h5] at hf; exact Bool.noConfusion hf

#check @u_no_adjacent_black
#check @u_empty_black_next_white
#check @recon_4_odd_false
#check @u_empty_146
#check @u_empty_gaps_step
#check @u_empty_gaps

#print axioms u_no_adjacent_black
#print axioms u_empty_black_next_white
#print axioms recon_4_odd_false
#print axioms u_empty_146
#print axioms u_empty_gaps_step
#print axioms u_empty_gaps

end Rule30GateTrapLocal
end Ruliology.CellularAutomata
