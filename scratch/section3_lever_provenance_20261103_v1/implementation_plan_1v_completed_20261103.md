# Implementation Plan

[Overview]
Correct §1u's two overclaims by proving a residue-class decimation lemma and a corrected iff quantified over **all** false-centre phases, plus the `Prop`-valued bounded merge that makes the iff exact — all while preserving the module's `0 sorryAx` / `0 Classical.choice` hygiene and accumulating every artifact, probe, log and failure into a permanent provenance folder with no deletions.

Scope: one Lean module (`ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean`, currently 10,507 lines, `end` at line 10507), one new scrutinee probe file, one new provenance folder, and an addendum to `SECTION3_STATUS_NOTE_da79745.md`. Context: §1u (lines 10344–10506, committed `7fd880d`) proved `35db`–`35dd` — left-permutivity, the `T`-uniform iff `e.p.(c ∨ r) ↔ e.p.(col −1)`, and its Jen closure. Its header additionally claims a *single-phase* subset form is "strictly weaker", and proposes an empirical test. Both are wrong. High-level approach: prove that a sequence is eventually periodic iff every residue-class subsequence mod `P` is (decimation), then rewrite the subset form over all false phases, which turns it into an exact restatement rather than new ground. The merge across residues is done by `Prop`-valued induction on `k < P` carrying `∃ Q N`, combining witnesses with `Exists.elim` and multiplying periods — never building a choice function.

Branch: `seam-exploration`. Base commit: `7fd880d`.

[Types]
No changes to `cell`, `rule`, `BandAgree`, `EventuallyPeriodic`, or any existing definition. Two new `Prop` abbreviations only (no data, no structures):

```lean
/-- `f` is eventually periodic on the residue class `r` mod `P`. -/
def ResidueTail (f : Nat → Bool) (P r : Nat) : Prop :=
  EventuallyPeriodic (fun n => f (r + n * P))

/-- A hypothetical `P`-periodic centre is decimated on its false phases: on every phase of the
    period block whose centre is false, column `+1` is eventually periodic along that class. -/
def FalsePhaseDecimated (T P : Nat) : Prop :=
  ∀ r, r < P → cell (T + r) 0 = false →
    ResidueTail (fun n => cell n 1) P (T + r)
```

These are `def`s returning `Prop` so they are transparent to `simp`/`exact` and add no axioms. They exist purely for legibility of §1v's statements and are `#print axioms`-transparent.

[Extracted Structure]
Source: `C:\Users\walla\source\repos\vessel-production\Prologue\4_vector_center_analysis.md` (389 lines). Used as a chop shop: only relations that can be stated and checked as pure mathematics are taken. Nothing else is carried over. Adopted identifiers are ordinary mathematical ones (`fibre`, `fibreProjection`, `windowRadius`, `windowWeight`, `determinedBy`); the record of which document passage motivated which relation is kept in `extracted_structure.md`.

Adopted (three relations, no more):
- **E1. Retraction onto fibres.** A map `π : X → Y` with `π ∘ π = π`, the total space being the disjoint union of the fibres `π⁻¹ y`. Concrete instance on `ℕ`: `π_P n = n % P` retracts `ℕ` onto `P` fibres. This is the shape of the decimation lemma — "e.p.(f) iff e.p.(f) on every fibre of `π_P`" — so it supplies vocabulary and confirms §1v's shape. **It adds no mathematics to the plan.**
- **E2. Bounded-defect compatibility.** The exact condition `π ∘ F = F̂ ∘ π`, and its approximate form `d (π (F x)) (F̂ (π x)) ≤ ε`. With no metric available the usable discrete form is a **locality radius**: the value of coordinate `c` at time `t+1` is determined by the window `{i : |i − c| ≤ k}` at time `t`. For Rule 30, `windowRadius c = |c| + 1` (`k = 1` at `c = 0`, `k = 2` at `c = ±1`). This makes the existing obstruction quantitative: the radius is bounded in `c` only at `c = 0`, and grows without bound as `|c| → ∞`. **Adopted into §1v's obstruction comment**, and machine-checked at `c = 0, 1` by item 11. This is the one idea that changes the plan's content.
- **E3. Additively decomposed invariant.** An invariant `I` with `I (F x) = I x` that splits as `I = Σ_{i ∈ partition} I_i`. Discrete instance: `windowWeight`, the Hamming weight of a window, additive over a partition of that window. Adopted as a **probe target only** (item 12), never as a module theorem. Target shape: an `I` whose value `hcenter` forces to be two different things.

Not adopted: nothing else in the source states a relation that is checkable without presupposing an algebraic or metric structure the automaton does not carry. Asserting such a structure would be an unproved hypothesis, which is the exact failure mode `§1q`/`§1t` exist to prevent.

Net effect on the plan: E1 is vocabulary, E3 is a probe target, **E2 is the only one that changes content** — it converts the §1v obstruction paragraph from prose into a radius statement, and item 11 makes it a checked lemma.

[Files]
Modify:
- `scratch/placeholder_theoretical_branches_20261101_v1/ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean`
  - Append a `§1u-CORRECTION` comment block immediately after line 10394 (end of the §1u header) *without removing* the original §1u text (provenance: the retracted claim stays visible, marked `RETRACTED 2026-11-03`).
  - Append a new `§1v. DECIMATION` section immediately before line 10507 (`end Ruliology...`), containing the declarations listed in [Functions] plus `#print axioms` gates.
- `SECTION3_STATUS_NOTE_da79745.md` — append an "Addendum 2" recording: the two retracted claims, the corrected iff recorded as a **restatement** (not progress), and the dropped empirical test with its reason.

Create:
- `scratch/placeholder_theoretical_branches_20261101_v1/left_permute_decimation_probe.lean` — scratch probe. **`sorry` is permitted here and nowhere else.** Holds the fallback uniform-period statement and any in-flight attempts. Verified with `lake env lean`, never added to `defaultTargets`.
- `scratch/section3_lever_provenance_20261103_v1/` — provenance root (follows the existing `scratch/<name>_<date>_v1/` convention), containing:
  - `README.md` — manifest: what each artifact is, its commit, its verification status, and a probe→module line-range index.
  - `corrections.md` — verbatim record of both overclaims, the reviewer's refutation, and the replacement statements.
  - `extracted_structure.md` — pure-mathematics record of the three adopted relations (E1–E3), each written as a standalone statement (`π ∘ π = π` and fibre decomposition; `π ∘ F = F̂ ∘ π` and its locality-radius form `windowRadius c = |c| + 1`; additive invariant `I = Σ I_i`), plus a one-line note of which passage motivated it. Mathematical statements only; no narrative carried over.
  - `failure_log.md` — the §1u failure log plus every §1v failure with exact goal state (append-only).
  - `lean_archive/SeamProbe.lean`, `lean_archive/SeamBandProbe.lean`, `lean_archive/DynCapProbe.lean`, `lean_archive/LeftPermuteProbe.lean` — reconstructed content-equivalent copies of the four probes that were deleted before commit (their theorems now live in §1r/§1s/§1t/§1u). Each prefixed `-- ARCHIVAL COPY — not part of any lake target; content lives in <section> at lines <a>–<b>`.
  - `tools/rule30_subdiag_sim.ps1` — the PowerShell Rule-30 simulator used for the closed-form calibration (single seed `cell 0 p = decide (p = 0)`, flat `bool[]` with cone half-width `C ≥ 2·T`, prints sub-diagonals). Kept as a **calibration tool only**; it no longer backs any claim.
  - `logs/w.out.log`, `logs/w.err.log` — **moved**, not deleted, from `scratch/placeholder_theoretical_branches_20261101_v1/`.
  - `logs/build_1v.log` — captured stdout/stderr of the final §1v build.

Do not touch: `scratch/branch_c_delta3_and_parameter_audit.json`, `scripts/analyze_branch_c_delta3_and_lyapunov_bounds.py`, `scratch/placeholder_theoretical_branches_20261101_v1/portfolio_multi_asset_ledger.db` (pre-existing, not ours).

Delete: **nothing.** The only filesystem removals allowed are moves into the provenance tree.

[Functions]
All new declarations live in `namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches`, appended in §1v unless noted. Signatures are final; proof strategies are notes, not code.

Reuse (do not re-prove):
- `Ruliology.CellularAutomata.Rule30Jen.periodic_mul` — `{f : Nat → Bool} {T P : Nat} (h : ∀ t, T ≤ t → f (t + P) = f t) : ∀ n t, T ≤ t → f (t + n * P) = f t`. This is exactly "period `P` ⟹ period `n·P`", already proved (Rule30Jen.lean:114). The instruction "prove periodic_mul first" is therefore **already satisfied**; §1v must call it, not duplicate it.
- `Ruliology.CellularAutomata.Rule30Jen.not_adjacent`, `.EventuallyPeriodic`, and 35dd's existing proof.

New:
1. `residue_class_eventuallyPeriodic` — D1 (forward decimation), §1v.
   ```lean
   theorem residue_class_eventuallyPeriodic {f : Nat → Bool} (hf : EventuallyPeriodic f) (P r : Nat) :
       EventuallyPeriodic (fun n => f (r + n * P))
   ```
   Strategy: destruct `hf` into `(T, P₀, hP₀, h)`; use `periodic_mul h` to get `f (r + n*P₀) = f r` for `n` large enough, so the residue tail is eventually **constant** (period `1`). Choice-free.

2. `shift_eventuallyPeriodic_iff` — onset re-basing, §1v.
   ```lean
   theorem shift_eventuallyPeriodic_iff (f : Nat → Bool) (N : Nat) :
       EventuallyPeriodic f ↔ EventuallyPeriodic (fun n => f (N + n))
   ```
   Purpose: fixes the phase/onset conflation in the retracted draft — phases must be `T + r`, since `hcenter` only governs `step ≥ T`. Strategy: both directions shift the onset by `N`; `omega` for index alignment.

3. `period_mul_right` — **the merge workhorse**, §1v.
   ```lean
   theorem period_mul_right {f : Nat → Bool} {P r Q N : Nat}
       (h : ∀ n, N ≤ n → f (r + (n + Q) * P) = f (r + n * P)) :
       ∀ m n, N ≤ n → f (r + (n + Q * m) * P) = f (r + n * P)
   ```
   Purpose: extends a covering period `Q` on one residue to every multiple `Q*m`, so two covering periods can be multiplied. This is the lemma that replaces a choice function. Strategy: induction on `m`; step rewrites `n + Q*(m+1) = (n + Q*m) + Q` via `Nat.mul_succ` + `omega`, then applies `h` at `n + Q*m`.

4. `exists_covering_period` — **the bounded `Prop`-valued merge** (Option 4), §1v.
   ```lean
   theorem exists_covering_period {f : Nat → Bool} {P : Nat} :
       ∀ k, k ≤ P → (∀ r, r < k → EventuallyPeriodic (fun n => f (r + n * P))) →
         ∃ Q N, 0 < Q ∧ ∀ r, r < k → ∀ n, N ≤ n →
           f (r + (n + Q) * P) = f (r + n * P)
   ```
   Purpose: produce a *single* `(Q, N)` covering all residues `< k`, eliminating the per-residue choice that would force `Classical.choice`. Strategy: induction on `k`. Base: `⟨1, 0, by decide, vacuous⟩`. Step: IH at `k` gives `(Q₀, N₀)`; `obtain` the residue-`k` witness `(S, q, hq, hk)` — `Exists.elim` into a `Prop` goal, hence no choice; emit `Q := Q₀ * q`, `N := max N₀ S` with `Nat.mul_pos hQ0 hq`; for `r < k` use `period_mul_right` with `m := q`, for `r = k` use it with `Q := q, m := Q₀` then `Nat.mul_comm`. Expected 40–60 lines; the only hard part is `Nat` index alignment.

5. `eventuallyPeriodic_of_all_residues` — D2 (converse of decimation), §1v.
   ```lean
   theorem eventuallyPeriodic_of_all_residues {f : Nat → Bool} {P : Nat} (hP : 0 < P)
       (h : ∀ r, r < P → EventuallyPeriodic (fun n => f (r + n * P))) :
       EventuallyPeriodic f
   ```
   Strategy: `obtain ⟨Q, N, hQ, hcov⟩ := exists_covering_period P le_rfl h`; emit period `P * Q`, onset `(N + 1) * P`. For `n ≥ (N+1)*P`, decompose with `Nat.div_add_mod n P` (states `P * (n/P) + n % P = n`) and `Nat.mod_lt n hP`; set `r := n % P`, `m := n / P` (so `m ≥ N`); conclude `f (n + P*Q) = f (r + (m+Q)*P) = f (r + m*P) = f n` via `hcov r (by omega) m (by omega)`.
   **Risk note:** most arithmetic-heavy declaration in the plan (division/remainder alignment). First place to expect a real stick; any failure's exact goal state goes to `failure_log.md`.

6. `all_residues_iff_eventuallyPeriodic` — the biconditional, §1v.
   ```lean
   theorem all_residues_iff_eventuallyPeriodic {f : Nat → Bool} {P : Nat} (hP : 0 < P) :
       EventuallyPeriodic f ↔ ∀ r, r < P → EventuallyPeriodic (fun n => f (r + n * P))
   ```
   Packages 1 and 5. Expected axioms `[propext, Quot.sound]`.

7. `center_or_neighbour_iff_false_phases` — **the corrected §1u statement**, §1v.
   ```lean
   theorem center_or_neighbour_iff_false_phases {T P : Nat} (hP : 0 < P)
       (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) :
       EventuallyPeriodic (fun n => cell n 0 || cell n 1) ↔
         ∀ r, r < P → cell (T + r) 0 = false →
           EventuallyPeriodic (fun n => cell (T + r + n * P) 1)
   ```
   Replaces the retracted single-phase form. Strategy: `shift_eventuallyPeriodic_iff` re-bases at `T` (legitimate — `hcenter` governs only `step ≥ T`); `all_residues_iff_eventuallyPeriodic` decimates; on a true phase the `or` is constantly `true` (trivially e.p., hypothesis auto-discharged), on a false phase it equals column `+1` by `hcenter`. The quantifier over **all** `r < P` with a false phase is the correction.

8. `false_of_false_phases_decimated` — closure, §1v.
   ```lean
   theorem false_of_false_phases_decimated {T P : Nat} (hP : 0 < P)
       (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
       (h : ∀ r, r < P → cell (T + r) 0 = false →
              EventuallyPeriodic (fun n => cell (T + r + n * P) 1)) : False
   ```
   The exact closure: one line via 7 and `false_of_or_center_neighbour_eventuallyPeriodic` (35dd).

9. `periodic_add_mul` (existing, module line 10406) — **keep, do not remove.** Exact duplicate of `Rule30Jen.periodic_mul` (argument order `∀ k t` vs `∀ n t`). Prepend `-- DUPLICATE of Rule30Jen.periodic_mul; retained for provenance, do not use in new code.`; §1v calls `periodic_mul`.

Probe-only (NOT in the module), `left_permute_decimation_probe.lean`:
10. `eventuallyPeriodic_of_residues_uniform` — **the designated fallback**, with `sorry`.
    ```lean
    theorem eventuallyPeriodic_of_residues_uniform {f : Nat → Bool} {P Q S : Nat}
        (hP : 0 < P) (hQ : 0 < Q)
        (h : ∀ r, r < P → ∀ n, S ≤ n → f (r + (n + Q) * P) = f (r + n * P)) :
        EventuallyPeriodic f
    ```
    Insurance only, marked `-- FALLBACK ONLY`. If item 4 succeeds this stays sorried in the probe and never reaches the module.

11. (Probe first, likely module-ready) `determinedByWindow` — machine-checks E2, the only adopted idea that changes content.
    ```lean
    def DeterminedByWindow (c : Int) (k : Nat) : Prop :=
      ∀ t t' : Nat, (∀ i : Int, Int.natAbs (i - c) ≤ k → cell t i = cell t' i) →
        cell (t + 1) c = cell (t' + 1) c
    ```
    Targets: `determinedByWindow_center : DeterminedByWindow 0 1` and `determinedByWindow_neighbour : DeterminedByWindow 1 2`. Expected `0 axioms` — pure `rule` case analysis on the three-cell neighbourhood. If both land cleanly this is promoted into §1v: it is a genuine locality statement about `cell`, not a label, and it is the quantitative form of the obstruction ("radius `|c| + 1`, hence unbounded in the limit"). Proof sketch for `c = 0`: `cell (t+1) 0 = rule (cell t (-1)) (cell t 0) (cell t 1)` by `rfl`, so the hypothesis at `i = -1, 0, 1` rewrites both sides; `Int.natAbs` bounds discharge with `omega`.

12. (Probe only, expected `sorry`) `windowWeight` invariant target — Hamming weight of the window `[c-k, c+k]` at time `t`, with the aim of exhibiting an `hcenter`-forced contradiction between two computed values. This is a **target, not a result**: the plan does not claim such an invariant exists. If it stalls, the `sorry` stays in the probe and the exact goal state goes to `failure_log.md`; the module is unaffected.

[Classes]
Not applicable — this is a Lean 4 codebase with no OO layer. The structural analogue, stated explicitly so the plan is complete: §1v lives inside the existing `namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches` and before the closing `end` at line 10507; no new namespace, no new `structure`, no new `class`, no instance changes. The two new `def`s (`ResidueTail`, `FalsePhaseDecimated`) are `Prop` abbreviations.

[Dependencies]
- No new packages, no `lakefile.toml` change, no `defaultTargets` change, **no `import Mathlib`** (Mathlib would break the core-only axiom profile and massively inflate build time; Rule30Jen is core-only by design).
- Consumed from the existing `rule30prize` path dependency: `EventuallyPeriodic`, `periodic_mul`, `common_period`, `not_adjacent`.
- `lean-toolchain` untouched.
- The probe file is verified with `lake env lean` only, never registered as a `lean_lib`.

[Testing]
Build gate (primary), run from `scratch\placeholder_theoretical_branches_20261101_v1`:
```powershell
lake build ErrorConnector_Section3_GeneralPeriodAndBlockTree
```
Expected: `Build completed successfully (20 jobs)`; **0** `warning:` lines naming the file; **0** `sorryAx` in the log. Capture stdout+stderr to `scratch/section3_lever_provenance_20261103_v1/logs/build_1v.log`.

Axiom gate (per declaration) — append `#print axioms` for `residue_class_eventuallyPeriodic`, `shift_eventuallyPeriodic_iff`, `period_mul_right`, `exists_covering_period`, `eventuallyPeriodic_of_all_residues`, `all_residues_iff_eventuallyPeriodic`, `center_or_neighbour_iff_false_phases`, `false_of_false_phases_decimated`. Expected `[propext, Quot.sound]`, or no axioms for the purely structural ones; **`Classical.choice` must not appear** — that is the acceptance criterion for Option 4.

Hygiene grep gates:
```powershell
Select-String -Path ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean -Pattern '^\s*sorry\s*$'   # expect 0
Select-String -Path left_permute_decimation_probe.lean -Pattern '^\s*sorry\s*$'                       # expect >=1, recorded not fixed
```
Probe gate: `lake env lean left_permute_decimation_probe.lean` — expected to report `sorryAx` for item 10; the exact output is copied into `failure_log.md` and `README.md`, never hidden.

Regression gates:
- `#print axioms` for `cell_left_permute` (0 axioms), `or_center_neighbour_iff_col_minus_one`, `false_of_or_center_neighbour_eventuallyPeriodic` unchanged from `7fd880d`.
- §1t's three theorems unchanged.
- `git diff --stat` shows one modified file plus the new provenance dir and probe. No deletions: `git status --short` must contain no `D ` entries.

Calibration gate (provenance only): run `tools/rule30_subdiag_sim.ps1` with cone half-width `C ≥ 2·T` and confirm the 11th sub-diagonal prints `decide (s % 4 = 3)` for all `s ≥ 1`. Validates the tool, **not** any periodicity claim. The empirical phase test is dropped.

[Implementation Order]
1. Create `scratch/section3_lever_provenance_20261103_v1/` with `README.md`, `corrections.md`, `failure_log.md`, and empty `lean_archive/`, `tools/`, `logs/`. Preserve before touching anything.
2. Move (not delete) `w.out.log` and `w.err.log` from the v1 dir into `logs/`.
3. Write `tools/rule30_subdiag_sim.ps1` — calibrated flat-array simulator, header noting cone half-width must satisfy `C ≥ 2·T` or values are silently wrong (this bug produced a bogus `s = 28` mismatch earlier), and that it is calibration-only.
4. Reconstruct the four deleted probes into `lean_archive/` as archival copies with `-- ARCHIVAL COPY` headers and the probe→§-section line index; note in `README.md` that they are not built and their content lives in §1r/§1s/§1t/§1u.
5. Append the `§1u-CORRECTION` block after module line 10394: mark the "STRICTLY WEAKER" and "single phase" paragraphs `RETRACTED 2026-11-03`, state both reasons (multi-phase requirement; the iff collapses once all phases are quantified), record that the empirical test is dropped because phases are undefined without `hcenter`.
6. Write `left_permute_decimation_probe.lean` with items 1–5 plus `sorry` holes, item 10 as fallback, and items 11–12 as the E2/E3 probes. Iterate here; the module never sees a `sorry`.
7. Prove `period_mul_right` (item 3) — smallest self-contained step and the key to the merge.
8. Prove `exists_covering_period` (item 4) by induction on `k`. If it exceeds ~2 fix rounds, record the exact goal state, fall back to item 10 in the probe, continue with the uniform variant — do not silently weaken the module statement.
9. Prove `residue_class_eventuallyPeriodic` (item 1) and `shift_eventuallyPeriodic_iff` (item 2).
10. Prove `eventuallyPeriodic_of_all_residues` (item 5) and `all_residues_iff_eventuallyPeriodic` (item 6). Arithmetic hot spot.
11. Transplant items 1–9 into §1v before line 10507; add the two `Prop` abbreviations and `#print axioms` gates; prepend the duplicate note to `periodic_add_mul`. **Also promote item 11 (`determinedByWindow`)** if it landed at `0 axioms`: it is a locality statement about `cell`, not a label, and it is the machine-checked form of the E2 radius statement, so it belongs in the module rather than the probe.
12. Full build + all gates; capture log. Record each failure's exact goal state in `failure_log.md` as it happens.
13. Append "Addendum 2" to `SECTION3_STATUS_NOTE_da79745.md`: both retractions, the corrected iff labelled a **restatement** (not progress), the choice-free construction method, the dropped experiment.
14. Commit on `seam-exploration` (no push), message recording `§1u-CORRECTION` + `§1v`, theorem range `35de–35dl`.

Explicitly out of scope / dropped:
- The empirical phase test (`cell (φ + nP) 1` on the real automaton). Dropped: phases exist only under `hcenter`, and the real centre is not periodic, so the test is vacuous.
- Any claim that the subset form is "new ground" or "strictly weaker". It is recorded as a **restatement** of 35dc.
- Any change to the retracted §1u *proofs* — `35db`–`35dd` are correct and stay byte-identical; only the header prose is amended.
- No `Classical.choice`, no Mathlib, no `sorry` in the module, no deletions.

Risks and stop conditions:
- **R1 (arithmetic).** Item 5's `Nat.div_add_mod` alignment. Mitigation: `omega` plus explicit `Nat.mul_add` / `Nat.add_mul` rewrites; if it exceeds ~3 fix rounds, keep it sorried in the probe, land items 1–4 and 7–8 in the module, and log the exact goal state.
- **R2 (merge normalisation).** Item 4's `r = k` case compares `Q₀ * q` against `q * Q₀`. Mitigation: define the covering period as `Q₀ * q` from the start; instantiate `period_mul_right` at `Q := q, m := Q₀` then apply one `Nat.mul_comm` rewrite.
- **R3 (statement drift).** The temptation to weaken item 7 to a uniform-period form. Not permitted silently: if it happens, the module docstring must say `(uniform period)` and the status note must record that the general form was not achieved.
- **Stop condition.** If items 3–6 all land with no `Classical.choice`, the correction is complete and the §1u retraction is fully discharged. If item 5 stalls, the plan lands items 1–4 plus the uniform fallback and records the residual — the retraction itself still stands on the combinatorial argument, which needs no Lean.

Correction record (what this plan exists to fix):
| # | Retracted claim in §1u (lines 10361–10370) | Why it is wrong | Replacement |
|---|---|---|---|
| 1 | "Take a phase `phi < P` … if `n ↦ cell (phi + n*P) 1` is eventually periodic … then the OR has period `q * P`" | A period block generally has **several** false phases; the OR equals column `+1` on **all** of them. Periodicity on one phase says nothing about the others. | Quantify over all `r < P` with `cell (T + r) 0 = false` (item 7). |
| 2 | "This is strictly weaker than `e.p. (fun n => cell n 1)` … so it is NOT excluded by `not_adjacent`" | With claim 1 fixed, the condition is **equivalent** to the OR being eventually periodic (true phases are constantly true; false phases carry the subsequences; a sequence is e.p. iff each mod-`P` subsequence is). Weaker than column `+1` being periodic, but that was never the target. | Record as a restatement of 35dc; it is the same lever written a third time. |
| 3 | "test the subset form empirically … compute `cell (phi + nP) 1`" | Phases only exist if the centre really is periodic; the real Rule 30 centre is not. The test evaluates an if-statement whose antecedent is false. | Dropped. Simulator retained as a calibration tool only. |
