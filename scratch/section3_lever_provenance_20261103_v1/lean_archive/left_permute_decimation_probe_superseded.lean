import ErrorConnector_Section3_GeneralPeriodAndBlockTree

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Rule30GeneralPeriod

/-!
## Decimation probe — obligations ledger

`sorry` is permitted in THIS file and nowhere else. Every `sorry` is an obligation, not a result.

| # | declaration | status | depends on | blocks |
|---|---|---|---|---|
| 1 | `residue_class_eventuallyPeriodic` | PROVED | `Rule30Jen.periodic_mul` | 6 |
| 2 | `shift_eventuallyPeriodic_iff` | PROVED | none | 7 |
| 3 | `period_mul_right` | PROVED | none | 4 |
| 4 | `exists_covering_period` | PROVED | 3 | 5 |
| 5 | `eventuallyPeriodic_of_all_residues` | OPEN `sorry` | 4, `Nat.div_add_mod` | 6, 7, 8 |
| 6 | `all_residues_iff_eventuallyPeriodic` | BLOCKED on 5 | 1, 5 | 7, 8 |
| 7 | `center_or_neighbour_iff_false_phases` | BLOCKED on 5, 6 | 6, 2, 35dc | 9 |
| 8 | `false_of_false_phases_decimated` | BLOCKED on 6 | 7, 35dd | — |
| 9 | (module §1v transplant) | BLOCKED on 1–8 | all | — |
| 10 | `eventuallyPeriodic_of_residues_uniform` | FALLBACK `sorry` | none | 5 (escape hatch) |
| 11 | `determinedByWindow_center/neighbour` | PROVED | `cell_succ_zero_eq_rule` | — (module-ready) |
| 12 | `windowWeight` invariant target | NOT STATED | — | — |

Obligation notes:
- 5 is the arithmetic hot spot: it must align `Nat.div_add_mod` with the covering period. If it cannot be closed, 10 is instantiated instead and the module statement is annotated `(uniform period)` — never weakened silently.
- 12 has no statement yet because no candidate invariant has been written down. It stays unstated rather than guessed.
- 11 is a locality statement about `cell` itself (`windowRadius c = |c| + 1` at `c = 0, 1`); it is mathematics, not a label, and is module-ready.
-/

/-! ### 11. Locality radius (E2, machine-checked) -/

/-- Coordinate `c` at time `t+1` is determined by the window of radius `k` around `c` at time `t`. -/
def DeterminedByWindow (c : Int) (k : Nat) : Prop :=
  ∀ t t' : Nat, (∀ i : Int, Int.natAbs (i - c) ≤ k → cell t i = cell t' i) →
    cell (t + 1) c = cell (t' + 1) c

/-- Centre column: locality radius `1`. -/
theorem determinedByWindow_center : DeterminedByWindow 0 1 := by
  intro t t' h
  rw [cell_succ_zero_eq_rule t, cell_succ_zero_eq_rule t']
  have h1 : cell t (-1) = cell t' (-1) := h (-1) (by decide)
  have h0 : cell t 0 = cell t' 0 := h 0 (by decide)
  have h2 : cell t 1 = cell t' 1 := h 1 (by decide)
  rw [h1, h0, h2]

/-- Right neighbour column: locality radius `2`. -/
theorem determinedByWindow_neighbour : DeterminedByWindow 1 2 := by
  intro t t' h
  have step : ∀ s : Nat, cell (s + 1) 1 = rule (cell s 0) (cell s 1) (cell s 2) := fun s => rfl
  rw [step t, step t']
  have h0 : cell t 0 = cell t' 0 := h 0 (by decide)
  have h1 : cell t 1 = cell t' 1 := h 1 (by decide)
  have h2 : cell t 2 = cell t' 2 := h 2 (by decide)
  rw [h0, h1, h2]

/-! ### 3. Period-multiple workhorse (replaces a choice function) -/

theorem period_mul_right {f : Nat → Bool} {P r Q N : Nat}
    (h : ∀ n, N ≤ n → f (r + (n + Q) * P) = f (r + n * P)) :
    ∀ m n, N ≤ n → f (r + (n + Q * m) * P) = f (r + n * P)
  | 0, n, _ => by simp
  | m + 1, n, hn => by
      have ih := period_mul_right h m n hn
      have hstep := h (n + Q * m) (by omega)
      have hidx : n + Q * (m + 1) = (n + Q * m) + Q := by rw [Nat.mul_succ]; omega
      rw [hidx, hstep, ih]

/-! ### 1. Forward decimation -/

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

/-! ### 2. Onset re-basing -/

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

/-! ### 4. The bounded `Prop`-valued merge (no choice function is built) -/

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

/-! ### 5. Converse of decimation — OBLIGATION

Intended argument: `obtain ⟨Q, N, hQ, hcov⟩ := exists_covering_period P le_rfl h`; emit period
`P * Q` and onset `(N+1) * P`; for `t ≥ (N+1)*P` decompose `t = t % P + (t / P) * P` using
`Nat.div_add_mod` and `Nat.mod_lt`, then apply `hcov`. The only difficulty is the `Nat`
division/remainder alignment. If it will not close, item 10 is instantiated instead and the module
statement is annotated `(uniform period)`.
-/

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

/-! ### 6. The biconditional — BLOCKED on 5 -/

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

/-! ### 10. FALLBACK ONLY — uniform period (never enters the module unless 5 fails) -/

theorem eventuallyPeriodic_of_residues_uniform {f : Nat → Bool} {P Q S : Nat}
    (hP : 0 < P) (hQ : 0 < Q)
    (h : ∀ r, r < P → ∀ n, S ≤ n → f (r + (n + Q) * P) = f (r + n * P)) :
    EventuallyPeriodic f := by
  sorry

/-! ### 7. The corrected §1u form — phase decimation -/

/-- On a false-centre phase, the centre stays false all along the class. -/
theorem center_shifted_false {T P r n : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hc : cell (T + r) 0 = false) :
    cell (T + r + n * P) 0 = false := by
  have hp := periodic_mul hcenter n (T + r) (by omega)
  rw [hp, hc]

/-- On a true-centre phase, the centre stays true all along the class. -/
theorem center_shifted_true {T P r n : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (hc : cell (T + r) 0 = true) :
    cell (T + r + n * P) 0 = true := by
  have hp := periodic_mul hcenter n (T + r) (by omega)
  rw [hp, hc]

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
      · have hcT : cell (T + r) 0 = true := by cases cell (T + r) 0 <;> simp_all
        refine ⟨0, 1, by decide, ?_⟩
        intro n _
        have e1 : T + (r + (n + 1) * P) = T + r + (n + 1) * P := by omega
        have e2 : T + (r + n * P) = T + r + n * P := by omega
        show (cell (T + (r + (n + 1) * P)) 0 || cell (T + (r + (n + 1) * P)) 1)
            = (cell (T + (r + n * P)) 0 || cell (T + (r + n * P)) 1)
        rw [e1, e2, center_shifted_true hcenter hcT, center_shifted_true hcenter hcT]
        rfl
    exact (shift_eventuallyPeriodic_iff (fun m => cell m 0 || cell m 1) T).mpr hshift

/-! ### 8. Closure -/

theorem false_of_false_phases_decimated {T P : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (h : ∀ r, r < P → cell (T + r) 0 = false →
           EventuallyPeriodic (fun n => cell (T + r + n * P) 1)) : False :=
  false_of_or_center_neighbour_eventuallyPeriodic hP hcenter
    ((center_or_neighbour_iff_false_phases hP hcenter).mpr h)
