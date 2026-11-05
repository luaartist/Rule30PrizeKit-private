# Implementation Plan

[Overview]
Formalise the diagonal-coordinate inversion document — the `D_k(t) = cell(t, k−t)` recurrence, its five gated inversions, the column-`−1` defect recurrence, the cross-diagonal locking identity, and an independent derivation of two-column aperiodicity — as a **standalone, Mathlib-free probe**, and then attempt the speculative Phase 5 (`D_t(t) = 1` clamping-gate exploitation) with `sorry`, accepting an open-ended result.

Scope and context. The module `scratch/placeholder_theoretical_branches_20261101_v1/ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean` (branch `seam-exploration`, head class `3a58ad5`) is the trusted artefact: `0 sorryAx`, `0 Classical.choice`, `[propext, Quot.sound]`, Mathlib-free. Three investigation facts fix the shape of this work:

1. **`import Mathlib` in the proposed file cannot work.** `scratch/placeholder_theoretical_branches_20261101_v1/lake-manifest.json` requires only `rule30prize` (path `../../lean`). Mathlib is pulled only by the separate `equivalents/` package (`equivalents/lakefile.toml`, `[[require]] mathlib` at rev `56a0058`). The proposed file uses only `omega`, `decide` and `cases`, all of which the module already uses with no Mathlib — so the import is dropped, not replaced.
2. **Section 1 is already formalised.** `subdiag_step_eq_rule (k s : Nat)` at line **2373** is exactly the claimed recurrence. The repo's sub-diagonal point is `subdiag s k = cell (s+k) (−s)`, so with `t = s+k` it reads `D_{k+2}(t+1) = rule (D_k(t), D_{k+1}(t), D_{k+2}(t))` — the same equation, shifted index. The new file therefore **bridges to** it rather than restating it.
3. **The "fixed-subdiagonal period law" already exists.** `SubdiagPeriodic (k M t0)` at line **2364**, with its algebra: `subdiagPeriodic_mono_and_double` (2397), `subdiagPeriodic_shift_mul` (2745), `subdiagPeriodic_two_pow_mul` (3075), `subdiagPeriodic_common_period_of_le` (3087), `subdiagPeriodic_explicit_onset_two_pow` (2787).

New content: the **five gated inversions**, the **`defect` definition**, **`defect_col_neg2_step`**, the **cross-diagonal locking identity**. Not new: the finite-step contradiction — it establishes that `hcenter` and eventual periodicity of column `−1` cannot coexist, which is **Jen's adjacent-column theorem**, already in the import closure as `Rule30Jen.not_adjacent`. Phase 3 is therefore filed as an *independent elementary re-derivation*, not progress on Problem 1.

Approach: two files. An **abstract** file with no imports and no reference to `cell`, stating every result for an arbitrary `D : Int → Nat → Bool` satisfying the recurrence, with left-edge / outside-cone facts carried as explicit hypotheses. A **bridge** file that imports the module, instantiates `D` with the real diagram, and discharges those hypotheses from module lemmas. Phase 5 sits behind a `sorry` banner so its status cannot be mistaken.

[Types]
No change to any existing type. Three new definitions in `Rule30DiagonalInversion.lean`:

```lean
/-- An abstract diagram equipped with the exact Rule 30 diagonal recurrence. -/
structure DiagonalRule30 (D : Int → Nat → Bool) : Prop where
  step_eq : ∀ (k : Int) (t : Nat),
    D k (t + 1) = xor (D (k - 2) t) (D (k - 1) t || D k t)

/-- Vertical periodicity defect of the column at offset `x` from the centre. -/
def defect (D : Int → Nat → Bool) (P : Nat) (x : Int) (t : Nat) : Bool :=
  xor (D ((t : Int) + (P : Int) + x) (t + P)) (D ((t : Int) + x) t)

/-- Abstract fixed-sub-diagonal periodicity, mirroring the module's `SubdiagPeriodic`. -/
def DiagPeriodic (D : Int → Nat → Bool) (k : Int) (M t0 : Nat) : Prop :=
  ∀ t : Nat, t0 ≤ t → D k (t + M) = D k t
```

`DiagonalRule30` is `Prop`-valued with one field: no data, transparent to `simp`/`exact`, no axioms of its own.

[Files]
Create:
- `scratch/subdiag_inversion_20261103_v1/Rule30DiagonalInversion.lean` — abstract file, **no imports**. Phase 1–4 theorems, then the Phase 5 block under `/-! ### PHASE 5 — SPECULATIVE, CONTAINS sorry -/`.
- `scratch/subdiag_inversion_20261103_v1/Rule30DiagonalBridge.lean` — imports the module; defines `cellDiag`; proves `diagonalRule30_cell`; discharges the left-edge / outside-cone hypotheses; states the two-column result for the real `cell`; cross-checks the abstract recurrence against `subdiag_step_eq_rule`.
- `scratch/subdiag_inversion_20261103_v1/README.md` — provenance, exact statements, gates, claim boundary.
- `scratch/subdiag_inversion_20261103_v1/run.log`, `bridge.log` — captured streams.

Modify: nothing.
Do not touch: `scratch/slack_horizon_sharpness_20261103_v1/README.md` (author's record) and the module itself during Phases 0–5. Promotion into the module is a separate later decision.
Delete or move: nothing. (The superseded §1v plan was already *moved*, not deleted, to `scratch/section3_lever_provenance_20261103_v1/implementation_plan_1v_completed_20261103.md`.)

[Functions]
All declarations below live in `Rule30DiagonalInversion.lean` (namespace `Rule30DiagonalInversion`) unless marked **bridge**.

**Phase 1 — five gated inversions (new; Bool algebra, provable by `cases` + `decide`; expected `0 axioms`).** All five were checked by hand against the recurrence during investigation.
```lean
theorem diag_invert_lower (h : DiagonalRule30 D) (k : Int) (t : Nat) :
    D (k - 2) t = xor (D k (t + 1)) (D (k - 1) t || D k t)

theorem diag_invert_mid_of_false (h : DiagonalRule30 D) (k : Int) (t : Nat)
    (hk : D k t = false) :
    D (k - 1) t = xor (D k (t + 1)) (D (k - 2) t)

theorem diag_clamp_lower_of_true (h : DiagonalRule30 D) (k : Int) (t : Nat)
    (hk : D k t = true) :
    D (k - 2) t = !(D k (t + 1))

theorem diag_reset_of_mid_true (h : DiagonalRule30 D) (k : Int) (t : Nat)
    (hmid : D (k - 1) t = true) :
    D k (t + 1) = !(D (k - 2) t)

theorem diag_toggle_of_mid_false (h : DiagonalRule30 D) (k : Int) (t : Nat)
    (hmid : D (k - 1) t = false) :
    D k (t + 1) = xor (D k t) (D (k - 2) t)
```

**Phase 2 — the defect recurrence.**
```lean
/-- Column `c` eventually periodic with period `P` from `T`, restated as its defect vanishing. -/
theorem colPeriodic_iff_defect_zero (D : Int → Nat → Bool) (c : Int) (P T : Nat) :
    (∀ t : Nat, T ≤ t → D ((t : Int) + (P : Int) + c) (t + P) = D ((t : Int) + c) t) ↔
      (∀ t : Nat, T ≤ t → defect D P c t = false)

theorem defect_col_neg2_step (h : DiagonalRule30 D) (P t : Nat)
    (hcenter : D ((t : Int) + (P : Int)) (t + P) = D (t : Int) t) :
    defect D P (-2) t =
      xor (defect D P (-1) (t + 1)) (defect D P (-1) t && !(D (t : Int) t))
```
`hcenter` is **column-0 periodicity at a single `t`** — the derivation XORs the lower inversion at `(t, t)` with the same inversion at `(t+P, t+P)`, and the two `C`-terms coincide precisely because offset `−2` makes both of them centre-column values. Verified algebraically; correct as stated.

**Phase 3 — defect propagation and the boundary contradiction. The document's general-`m` recurrence is missing a hypothesis.**
```lean
/-- CORRECTED. The document states
    `δ_{-(m+1)}(t) = δ_{-m}(t+1) ⊕ (δ_{-m}(t) ∧ ¬D_{t-m+1}(t))`,
    which is valid only when the INNER defect vanishes. Otherwise the two `C` terms
    `D(t+P, -(m-1))` and `D(t, -(m-1))` differ, and the identity
    `(A∨C₁) ⊕ (B∨C₂) = (A⊕B) ∧ ¬C` does not apply. The hypothesis is explicit here. -/
theorem defect_step_general (h : DiagonalRule30 D) (P m t : Nat)
    (hcenter : D ((t : Int) + (P : Int)) (t + P) = D (t : Int) t)
    (hinner : defect D P (-((m : Int) - 1)) t = false) :
    defect D P (-((m : Int) + 1)) t =
      xor (defect D P (-(m : Int)) (t + 1))
          (defect D P (-(m : Int)) t && !(D ((t : Int) - (m : Int) + 1) t))

/-- Induction to the left boundary; the inner defect is supplied by the induction hypothesis. -/
theorem defect_zero_induction (h : DiagonalRule30 D) (P T0 : Nat)
    (hcenter : ∀ t : Nat, T0 ≤ t → D ((t : Int) + (P : Int)) (t + P) = D (t : Int) t)
    (hleft : ∀ t : Nat, T0 ≤ t → t ≤ 2 * T0 + P → defect D P (-1) t = false) :
    ∀ m : Nat, m ≤ T0 + P → defect D P (-(m : Int)) T0 = false

/-- The boundary collides: `D 0 (T0+P)` is the left cone edge (true), `D (-P) T0` is
    outside the cone (false). Both are hypotheses here; the bridge discharges them. -/
theorem defect_left_boundary_true (P T0 : Nat)
    (hedge : D 0 (T0 + P) = true) (hout : D (-(P : Int)) T0 = false) :
    defect D P (-((T0 + P : Nat) : Int)) T0 = true

/-- **Re-derivation of Jen's adjacent-column theorem.** Centre eventually periodic AND
    column `-1` eventually periodic is impossible. This IS `Rule30Jen.not_adjacent`;
    the value is an elementary proof needing no `Fintype` / `ncard`.
    Proof: `L := P * Q`; both defects vanish for `L`; `defect_zero_induction` to `m = T0 + L`;
    close with `defect_left_boundary_true`. -/
theorem two_column_aperiodicity (h : DiagonalRule30 D) {P Q T0 : Nat}
    (hP : 0 < P) (hQ : 0 < Q)
    (hcentre : ∀ t : Nat, T0 ≤ t → defect D P 0 t = false)
    (hleft : ∀ t : Nat, T0 ≤ t → defect D Q (-1) t = false)
    (hedge : ∀ m : Nat, D 0 m = true)
    (hout : ∀ (c : Int) (t : Nat), c < -(t : Int) → D c t = false) :
    False
```

**Phase 4 — cross-diagonal locking.**
```lean
/-- Bridge B. A Boolean tautology, `a ⊕ b = (a ⊕ c) ⊕ (c ⊕ b)`; content-free alone. -/
theorem center_period_iff_cross_diag_eq_fixed_diag (D : Int → Nat → Bool) (P t : Nat) :
    (D ((t : Int) + (P : Int)) (t + P) = D (t : Int) t) ↔
      (xor (D ((t : Int) + (P : Int)) (t + P)) (D (t : Int) (t + P)) =
       xor (D (t : Int) (t + P)) (D (t : Int) t))

/-- The usable form: the fixed-diagonal shift is zero because `P` is a period of `D t ·`. -/
theorem cross_diag_locking_of_diagPeriodic (D : Int → Nat → Bool) (P t Tt : Nat)
    (hM : DiagPeriodic D (t : Int) P Tt) (ht : Tt ≤ t) :
    (D ((t : Int) + (P : Int)) (t + P) = D (t : Int) (t + P)) ↔
      D ((t : Int) + (P : Int)) (t + P) = D (t : Int) t
```

**Phase 5 — clamping gate. (5a) provable, (5b) an experiment, (5c) conjecture only.**
```lean
/-- 5a. Corollary of Phase 2: at a time the centre is true, the column-`-1` defect is
    annihilated outright, so the `-2` defect IS the next `-1` defect. -/
theorem clamp_gate_annihilates (h : DiagonalRule30 D) (P t : Nat)
    (hcenter : D ((t : Int) + (P : Int)) (t + P) = D (t : Int) t)
    (hct : D (t : Int) t = true) :
    defect D P (-2) t = defect D P (-1) (t + 1)

/-- 5c. PHASE 5 CONJECTURE — `sorry`. Its statement and kill criterion are written
    AFTER 5b, not before; the shape below is a placeholder only. -/
theorem clamp_gate_overdetermination (h : DiagonalRule30 D) (P T0 : Nat) :
    (∀ t : Nat, T0 ≤ t → D ((t : Int) + (P : Int)) (t + P) = D (t : Int) t) →
    True := by sorry
```

**Bridge file** (`Rule30DiagonalBridge.lean`, imports the module).
```lean
def cellDiag (k : Int) (t : Nat) : Bool := cell t (k - (t : Int))

theorem diagonalRule30_cell : DiagonalRule30 cellDiag                        -- from cell_succ_zero_eq_rule
theorem diagonalRule30_agrees_with_subdiag_step_eq_rule (k s : Nat) : ...    -- cross-check against line 2373
theorem leftEdge_cellDiag : ∀ m : Nat, cellDiag 0 m = true                   -- left-edge lemma
theorem outsideCone_cellDiag : ∀ (c : Int) (t : Nat), c < -(t : Int) → cellDiag c t = false
theorem two_column_aperiodicity_cell {P Q T0 : Nat} ... : False              -- Phase 3 instantiated
```

[Classes]
Not applicable — this is Lean 4, no OO layer. The structural analogue, stated so nothing is implicit:

- one new `structure`, `DiagonalRule30`, which is `Prop`-valued with a single field and therefore adds **no data** and **no axioms** of its own; it must not be given `@[simp]` lemmas that could fire unexpectedly in the module;
- no typeclass instances, no `Coe`, no notation, no `instance` declarations anywhere in either file;
- namespace `Rule30DiagonalInversion` for the abstract file; the bridge opens `Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches` and adds only the `cellDiag` prefix;
- **no `section`-local `variable` that shadows a module name.** `D` is introduced as `variable {D : Int → Nat → Bool}` in the abstract file only, which has no imports and therefore cannot shadow anything.

[Dependencies]
- **No Mathlib.** Confirmed impossible for this package: `scratch/placeholder_theoretical_branches_20261101_v1/lake-manifest.json` lists only `rule30prize`. Mathlib exists only in `equivalents/` (`[[require]] mathlib`, rev `56a0058`). The abstract file needs no imports at all — `omega`, `decide`, `cases` are all in scope in this toolchain, as the module's own use of them with local-only imports demonstrates.
- **No new packages, no `lakefile.toml` change, no `defaultTargets` change**, no toolchain change. Both files are typechecked with `lake env lean <path>` from `scratch/placeholder_theoretical_branches_20261101_v1`, exactly as `SlackHorizonSharpness.lean` and `left_permute_decimation_probe.lean` were; neither is registered as a `lean_lib`.
- Consumed from the module (bridge file only): `cell`, `rule`, `cell_succ_zero_eq_rule`, `cell_eq_false_of_lt`, the left-edge lemma, `subdiag_step_eq_rule` (line 2373, for the cross-check), `SubdiagPeriodic` (2364) and, for the statement-equivalence check, `Rule30Jen.not_adjacent`.

[Testing]
Gates, in the order they must pass. Quote the numbers; do not paraphrase.

1. **Abstract file compiles.** `lake env lean ..\subdiag_inversion_20261103_v1\Rule30DiagonalInversion.lean` → exit 0.
2. **Bridge file compiles.** Same command on `Rule30DiagonalBridge.lean` → exit 0.
3. **Axiom gate, per declaration.** `#print axioms` for all of Phase 1–4. Expected: Phase 1 and Phase 4 at **`0 axioms`** (`propext`/`Quot.sound` acceptable but not expected for pure Bool case-bashes); Phase 2–3 at `[propext, Quot.sound]` at worst. **`Classical.choice` must not appear anywhere.**
4. **`sorry` gate, counted and located.** `Select-String -Pattern '^\s*sorry\s*$'` over the abstract file → **exactly 1**, in the Phase 5c block. `#print axioms clamp_gate_overdetermination` must show `sorryAx`; **every other declaration must not**. If a Phase 5c `sorry` leaks into a Phase 1–4 axiom list, the block boundaries are wrong and the run stops.
5. **The recurrence cross-check is mandatory, not optional.** `diagonalRule30_agrees_with_subdiag_step_eq_rule` must prove that `cellDiag` satisfies the abstract `step_eq` *and* that the abstract recurrence reproduces `subdiag_step_eq_rule` at matching indices. If this fails, the abstract file is formalising a different recurrence and nothing downstream is meaningful — this is the analogue of the calibration gate that has caught every previous false start.
6. **Statement equivalence with Jen.** Instantiate both `two_column_aperiodicity` (bridge) and `Rule30Jen.not_adjacent` at the same `P, Q`; both must state the same proposition. Recorded in `README.md` as "re-derivation, not new theorem".
7. **Module untouched.** `git status --short` shows only new paths under `scratch/subdiag_inversion_20261103_v1/` plus the archived plan; **no `M` on the module**, no `D` entries.
8. **Phase 5b baseline rule.** Any density or run-length statistic computed for the clamp gate must have its baseline computed by the *same discrete procedure that generated the data*, enumerated per configuration and weighted — the rule that `EC-BASELINE-MISMATCH` exists to enforce. No continuous-uniform shortcut.

Regression: re-run `lake build ErrorConnector_Section3_GeneralPeriodAndBlockTree` once at the end to confirm the module still reports `Build completed successfully (20 jobs)`, `0 sorryAx`, `0 Classical.choice`. Neither probe file is imported by the module, so this should be unaffected; verifying it anyway is the habit that has held.

[Implementation Order]
0. Create `scratch/subdiag_inversion_20261103_v1/`; record `git rev-parse HEAD` and `git status --short` into `README.md` as the pre-state.
1. Write `Rule30DiagonalInversion.lean` containing only the three definitions and **Phase 1**. Compile (gate 1).
2. Add **Phase 2** (`colPeriodic_iff_defect_zero`, `defect_col_neg2_step`). Compile; record `#print axioms` (gate 3).
3. Add **Phase 4** (`center_period_iff_cross_diag_eq_fixed_diag`, `cross_diag_locking_of_diagPeriodic`) — before Phase 3, deliberately: it is independent, cheap, and gives an early exact result.
4. Write `Rule30DiagonalBridge.lean` with `cellDiag`, `diagonalRule30_cell`, and **the cross-check against `subdiag_step_eq_rule` (line 2373)**. Compile. **Stop here if gate 5 fails** — everything downstream is meaningless otherwise.
5. Add **Phase 3** in this order, compiling after each: `defect_step_general` (with `hinner`), `defect_zero_induction`, `defect_left_boundary_true`, `two_column_aperiodicity`. The induction is the hardest step; if it resists, reduce to `m ≤ 2` and record the exact goal state rather than weakening the statement.
6. Extend the bridge: discharge `hedge` and `hout` from module lemmas, state `two_column_aperiodicity_cell`, and perform the statement-equivalence check against `Rule30Jen.not_adjacent` (gate 6).
7. Add **Phase 5a** `clamp_gate_annihilates` — one rewrite from Phase 2.
8. Run **Phase 5b**: the empirical clamp-gate probe with the calibrated simulator, discrete baseline as gate 8 requires. Record the measured centre-true density and run structure in `README.md`. **No theorem from this step.**
9. Add **Phase 5c** only if 5b shows exploitable structure; otherwise record the negative and leave 5c absent. At most one `sorry` may exist in the whole probe, in this block.
10. Run all eight gates, capture `run.log` / `bridge.log`, write `README.md`, commit on `seam-exploration`. No push unless requested.

[Claim Boundary]
Stated here so the plan cannot be mistaken for a route to Problem 1:

| phase | status |
|---|---|
| 1 — five gated inversions | **new**, trivial, reusable. All five verified by hand. |
| 2 — `defect_col_neg2_step` | **new**, correct, and the load-bearing lemma of the whole document. |
| 3 — defect induction + boundary | **new proof of a known theorem.** It establishes `hcenter ∧ (col −1 eventually periodic) ⟹ False`, which is Jen's `not_adjacent`. The value is that the proof is elementary — no `Fintype`, no `ncard`, no `Classical.choice`. It is **not** progress on Problem 1. |
| 4 — cross-diagonal locking | a Bool tautology plus its usable form. **Content-free unless an `M_t ∣ P` supply is provided**, which the document does not provide. |
| 5a — `clamp_gate_annihilates` | provable, and **weak**: it is a restatement of the Phase-2 recurrence at the gate. |
| 5b — clamp-gate measurement | an **experiment**. Can come back either way. |
| 5c — conjecture | speculative. Most likely outcome is a documented negative. |

**Nothing in this plan refutes `hcenter`.** Phases 1–4 remain true whether or not the centre is periodic, because they are either Boolean algebra or explicitly conditional. The document's "finite-step contradiction" contradicts `hcenter` **plus** eventual periodicity of column `−1`; dropping the second conjunct, nothing follows.

The one honest opening, if any, is 5b/5c: the clamp gate annihilates the free defect at every true-centre step, so *if* a periodic centre is dense enough in `1`s, the defect sequence is over-determined by its own propagation. That is a question about density, it is measurable, and it is not yet measured.
