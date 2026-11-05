# §1v decimation — provenance and obligations ledger

Date: 2026-11-03
Branch: `seam-exploration`
Base commit: `7fd880d` (§1u, theorems 35db–35dd)
Module: `scratch/placeholder_theoretical_branches_20261101_v1/ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean`
Probe: `scratch/placeholder_theoretical_branches_20261101_v1/left_permute_decimation_probe.lean`

## Why this folder exists

To retain every artifact, attempt, failure and open obligation for the `§1u` correction, so a later
reader can reconstruct what was tried and why. Nothing here is deleted; stale logs are moved, not
removed. Archival copies in `lean_archive/` are **not** built.

## What was retracted in §1u

| # | Claim | Why wrong | Replacement |
|---|---|---|---|
| 1 | "take a phase `phi < P` with `cell phi 0 = false`"; periodicity of `n ↦ cell (phi + n*P) 1` suffices | a period block generally has **several** false phases; the OR equals column `+1` on **all** of them | quantify over every `r < P` with `cell (T + r) 0 = false` |
| 2 | that single-phase form is "strictly weaker" than `e.p.(col +1)` | with claim 1 fixed it is **equivalent** to `e.p.(c ∥ r)` by decimation (35dl) | recorded as a **restatement** of 35dc, not new ground |
| 3 | empirical test: compute `cell (phi + nP) 1` | phases exist only under `hcenter`; the real centre is not periodic, so the antecedent is false | dropped |

The §1u *proofs* (35db–35dd) are untouched and correct. Only the header prose was amended, marked
`RETRACTED 2026-11-03` at module line 10361, with the original text kept verbatim below it.

## Obligations and dependency graph

Status of each block. "module" = proved in §1v of the module; "probe" = proved in the probe file;
OPEN = not proved.

| # | declaration | status | location | axioms | depends on |
|---|---|---|---|---|---|
| 1 | `residue_class_eventuallyPeriodic` | **PROVED** | module 10684 / probe | `[propext, Quot.sound]` | `Rule30Jen.periodic_mul` |
| 2 | `shift_eventuallyPeriodic_iff` | **PROVED** | module 10685 / probe | `[propext, Quot.sound]` | none |
| 3 | `period_mul_right` | **PROVED** | module 10683 / probe | `[propext, Quot.sound]` | none |
| 4 | `exists_covering_period` | **PROVED** | module 10686 / probe | `[propext, Quot.sound]` | 3 |
| 5 | `eventuallyPeriodic_of_all_residues` | **PROVED** | module 10687 / probe | `[propext, Quot.sound]` | 4, `Nat.div_add_mod`, `Nat.le_div_iff_mul_le`, `Nat.mod_lt` |
| 6 | `all_residues_iff_eventuallyPeriodic` | **PROVED** | module 10688 / probe | `[propext, Quot.sound]` | 1, 5 |
| 7 | `center_or_neighbour_iff_false_phases` | **PROVED** | module 10764 (35do) | `[propext, Quot.sound]` | 6, 2, 35dc, `center_shifted_false/true` (35dm/35dn) |
| 8 | `false_of_false_phases_decimated` | **PROVED** | module 10765 (35dp) | `[propext, Quot.sound]` | 7, 35dd |
| 11 | `determinedByWindow_center` / `_neighbour` | **PROVED** | module 10681–10682 / probe | **0 axioms** | `cell_succ_zero_eq_rule` |
| 10 | `eventuallyPeriodic_of_residues_uniform` | FALLBACK `sorry` | probe only | `sorryAx` | — |
| 12 | `windowWeight` invariant target | NOT STATED | — | — | — |

`Classical.choice` appears in **no** declaration. The merge (item 4) was built by `Prop`-valued
induction on `k < P` carrying `∃ Q N`, combining witnesses with `Exists.elim` and multiplying periods
with `period_mul_right` — no function `r ↦ Q_r` is ever constructed. This was the acceptance
criterion, and it is met.

Item 10 is now unnecessary: the general converse (item 5) landed, so the uniform-period fallback was
never needed. It stays `sorry`'d in the probe as an escape hatch and does **not** enter the module.

## Exact statements still open

```lean
-- item 7
theorem center_or_neighbour_iff_false_phases {T P : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0) :
    EventuallyPeriodic (fun n => cell n 0 || cell n 1) ↔
      ∀ r, r < P → cell (T + r) 0 = false →
        EventuallyPeriodic (fun n => cell (T + r + n * P) 1)

-- item 8
theorem false_of_false_phases_decimated {T P : Nat} (hP : 0 < P)
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (h : ∀ r, r < P → cell (T + r) 0 = false →
           EventuallyPeriodic (fun n => cell (T + r + n * P) 1)) : False
```

Proof route for item 7 (not yet executed): on a phase with `cell (T + r) 0 = true` the OR is
constantly `true`, so that class is trivially e.p.; on a false phase the OR equals column `+1` there.
Apply 35dl twice (once in each direction) plus 35di to re-base at `T`. Item 8 is then one line
through 35dd.

## Verification runs

| date | command | result |
|---|---|---|
| 2026-11-03 | `lake env lean left_permute_decimation_probe.lean` | compiles; 1 `sorry` (item 10, fallback) |
| 2026-11-03 | `lake build ErrorConnector_Section3_GeneralPeriodAndBlockTree` | `Build completed successfully (20 jobs)`; 0 `sorryAx`; 0 `Classical.choice`; §1v gates `[propext, Quot.sound]` and 0 axioms for items 11 |

## Contents

- `README.md` — this ledger.
- `provenance_notes.md` — corrections in full, the three extracted relations (E1–E3), and the
  complete failure log with each failure's type and fix.
- `lean_archive/` — archival, not built: standalone copies of earlier probes whose theorems now live
  in §1r/§1s/§1t/§1u, plus `left_permute_decimation_probe_superseded.lean` — the working probe for
  items 1–11, retired once its content was transplanted into §1v. It no longer compiles standalone
  because it re-declares what the module now defines; that is expected, and it is kept for the
  process record rather than for building.
- `tools/rule30_subdiag_sim.ps1` — Rule-30 simulator used only to calibrate against already-proved
  closed forms. Cone half-width must satisfy `C ≥ 2·T` or values are silently wrong.
- `logs/` — moved build logs (`w.out.log`, `w.err.log`) and the §1v build log.
