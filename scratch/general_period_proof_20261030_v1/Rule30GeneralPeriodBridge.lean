import Ruliology.CellularAutomata.Rule30Prize

/-!
# R30-GP-010: arbitrary-period reconstruction against the official single seed

Unlike the Delta ladder, the boundary here is not assumed to alternate.
There is no Golden-Mean restriction on the right trace.  The exact bridge,
locality and origin-boundary lemmas below have no research assumptions.
`OriginCompatible` is a necessary boundary condition, NOT a reachability proof.
-/

namespace Rule30GeneralPeriod

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

/-- Reconstruct column `-d` from a center trace and its right neighbor. -/
def reconstruct (c r : Nat → Bool) : Nat → Nat → Bool
  | 0, k => c k
  | 1, k => xor (c (k + 1)) (c k || r k)
  | d + 2, k => xor (reconstruct c r (d + 1) (k + 1))
      (reconstruct c r (d + 1) k || reconstruct c r d k)

/-- The reconstruction satisfies the forward Rule 30 equation at every
interior column.  This alone does not enforce the single-seed initial row. -/
theorem reconstruct_forward (c r : Nat → Bool) (d k : Nat) :
    rule (reconstruct c r (d + 2) k) (reconstruct c r (d + 1) k)
      (reconstruct c r d k) = reconstruct c r (d + 1) (k + 1) := by
  simp only [reconstruct, rule]
  cases reconstruct c r (d + 1) (k + 1) <;>
    cases reconstruct c r (d + 1) k <;> cases reconstruct c r d k <;> rfl

/-- R30-GP-011: the exact finite dependency cone, with no default-zero tail. -/
theorem reconstruct_locality (c r c' r' : Nat → Bool) :
    ∀ d k : Nat,
      (∀ j, k ≤ j → j ≤ k + d → c j = c' j) →
      (∀ j, k ≤ j → j < k + d → r j = r' j) →
      reconstruct c r d k = reconstruct c' r' d k
  | 0, k, hc, _ => hc k (by omega) (by omega)
  | 1, k, hc, hr => by
      simp only [reconstruct]
      rw [hc (k + 1) (by omega) (by omega), hc k (by omega) (by omega),
        hr k (by omega) (by omega)]
  | d + 2, k, hc, hr => by
      rw [reconstruct, reconstruct,
        reconstruct_locality c r c' r' (d + 1) (k + 1)
          (fun j h₁ h₂ => hc j (by omega) (by omega))
          (fun j h₁ h₂ => hr j (by omega) (by omega)),
        reconstruct_locality c r c' r' (d + 1) k
          (fun j h₁ h₂ => hc j (by omega) (by omega))
          (fun j h₁ h₂ => hr j (by omega) (by omega)),
        reconstruct_locality c r c' r' d k
          (fun j h₁ h₂ => hc j (by omega) (by omega))
          (fun j h₁ h₂ => hr j (by omega) (by omega))]

/-- R30-GP-012: unrestricted reconstruction agrees with official `cell`,
at every depth and every time after the onset `T`. -/
theorem reconstruct_eq_cell (T : Nat) :
    ∀ d k : Nat,
      reconstruct (fun k => cell (T + k) 0) (fun k => cell (T + k) 1) d k =
        cell (T + k) (-(d : Int))
  | 0, k => rfl
  | 1, k => by
      simpa [reconstruct, Nat.add_assoc] using (cell_left (T + k) 0).symm
  | d + 2, k => by
      simp only [reconstruct]
      rw [reconstruct_eq_cell T (d + 1) (k + 1),
        reconstruct_eq_cell T (d + 1) k, reconstruct_eq_cell T d k]
      have h := cell_left (T + k) (-((d + 1 : Nat) : Int))
      have hleft : -((d + 1 : Nat) : Int) - 1 = -((d + 2 : Nat) : Int) := by omega
      have hright : -((d + 1 : Nat) : Int) + 1 = -(d : Int) := by omega
      rw [hleft, hright] at h
      simpa [Nat.add_assoc] using h.symm

/-- The finite-period boundary word, indexed by remainder. -/
def phaseCenter (T P : Nat) (k : Nat) : Bool := cell (T + k % P) 0

theorem periodic_center_eq_phase {T P : Nat}
    (hper : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (k : Nat) :
    cell (T + k) 0 = phaseCenter T P k := by
  have h := periodic_mul (f := fun t => cell t 0) (T := T) (P := P)
    hper (k / P) (T + k % P) (by omega)
  have hidx : T + k % P + (k / P) * P = T + k := by
    have hdiv := Nat.div_add_mod k P
    have hcomm := Nat.mul_comm P (k / P)
    omega
  rw [hidx] at h
  exact h

/-- R30-GP-013: the desired bridge for every candidate period `P`, not just 2. -/
theorem periodic_reconstruct_eq_cell {T P : Nat}
    (hper : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (d k : Nat) :
    reconstruct (phaseCenter T P) (fun k => cell (T + k) 1) d k =
      cell (T + k) (-(d : Int)) := by
  have hc : phaseCenter T P = (fun k => cell (T + k) 0) :=
    funext fun k => (periodic_center_eq_phase hper k).symm
  rw [hc]
  exact reconstruct_eq_cell T d k

/-- Necessary origin/light-cone conditions for a reconstructed tail. -/
def OriginCompatible (T : Nat) (c r : Nat → Bool) : Prop :=
  (∀ d k, T + k < d → reconstruct c r d k = false) ∧
  (∀ k, reconstruct c r (T + k) k = true)

/-- R30-GP-014: the white exterior and black moving edge survive the bridge. -/
theorem actual_origin_compatible (T : Nat) :
    OriginCompatible T (fun k => cell (T + k) 0) (fun k => cell (T + k) 1) := by
  constructor
  · intro d k hdk
    rw [reconstruct_eq_cell]
    exact cell_eq_false_of_lt _ _ (by omega)
  · intro k
    rw [reconstruct_eq_cell]
    exact cell_left_edge (T + k)

theorem periodic_origin_compatible {T P : Nat}
    (hper : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) :
    OriginCompatible T (phaseCenter T P) (fun k => cell (T + k) 1) := by
  constructor
  · intro d k hdk
    rw [periodic_reconstruct_eq_cell hper]
    exact cell_eq_false_of_lt _ _ (by omega)
  · intro k
    rw [periodic_reconstruct_eq_cell hper]
    exact cell_left_edge (T + k)

/-- A finite, explicit obstruction must violate a necessary origin condition. -/
def BoundaryObstruction (T : Nat) (c r : Nat → Bool) : Prop :=
  (∃ d k, T + k < d ∧ reconstruct c r d k = true) ∨
  (∃ k, reconstruct c r (T + k) k = false)

theorem no_boundary_obstruction_of_compatible {T : Nat} {c r : Nat → Bool}
    (h : OriginCompatible T c r) : ¬ BoundaryObstruction T c r := by
  rintro (⟨d, k, hdk, hbad⟩ | ⟨k, hbad⟩)
  · have hf := h.1 d k hdk
    rw [hf] at hbad
    contradiction
  · have ht := h.2 k
    rw [ht] at hbad
    contradiction

/-- R30-GP-015: a universal origin-obstruction theorem would imply the
official problem. The premise is an OPEN mathematical target, not proved here. -/
theorem problem1_of_universal_boundary_obstruction
    (hObstruction : ∀ T P : Nat, 0 < P →
      BoundaryObstruction T (phaseCenter T P) (fun k => cell (T + k) 1)) :
    Problem1 := by
  rintro ⟨T, P, hP, hper⟩
  exact no_boundary_obstruction_of_compatible (periodic_origin_compatible hper)
    (hObstruction T P hP)

#print axioms reconstruct_locality
#print axioms reconstruct_eq_cell
#print axioms periodic_reconstruct_eq_cell
#print axioms periodic_origin_compatible
#print axioms problem1_of_universal_boundary_obstruction

end Rule30GeneralPeriod