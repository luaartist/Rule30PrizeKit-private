# Delta=7 / Delta=8 handoff packet (2026-10-28 v1)

Status: planning packet. Nothing here is a Lean-verified Delta=7 or Delta=8 result.
Three verification levels remain separate: (1) Delta=5 theorem, independently
re-verified; (2) Delta=7/8 Wolfram computational certificates; (3) the unproved
official-dynamics bridge (`Delta5CandidateSurvivesFor` -> kit `cell`/`Problem1`).

## Anchors

- Repo: `C:\Users\walla\source\repos\Rule30PrizeKit-private`
- Branch: `chair-ladder-2026-10-23`
- Local HEAD: `6e88dd889f7e474f1b1954b570008af9a11671ab` (1 ahead of origin; push pending user call)
- Remote: `origin/chair-ladder-2026-10-23` = `98263c48da99ce2211944a007ef49e5df79a09a4` (merge of docs PR #1)
- Wolfram Engine: 14.2.0 for Microsoft Windows (64-bit)
- Lean toolchain: `leanprover/lean4:v4.35.0` via `lake env lean`

## SHA-256 (inputs)

```
B4F4E9811801C6A33EC9A2E270593B1278B89CFC6631AD7408BFFF20BEBC0BE1  Rule30DeltaSliceCertificateChecker.lean (119248 bytes)
D2BFD14AE718BAD97A2B6E20A41D8E042A8AC864D47F1BD3933354EB61B7533B  scripts\VerifyDelta5AndSlicesCertificate.wls (24199 bytes)
98681FDC67F34A22BC709DD06B562F2CBB92CF6B48803DA94FEE389B7F0730A0  certificates\delta5_stage0_to_13_full_tree_wl.csv (5545 bytes)
E49C4DCBA5E48649B2F65081E41379417E43D7D3E08FB013048154E00BB2213A  certificates\delta5_to_11_closure_summary_wl.csv (218 bytes)
82152B0BFD6DE689E9435F780BAE7A09BE21D1D2D59AA2B53DC67856D71AD944  scratch\delta7_delta8_bfs_probe_20261028_v1\delta7_bfs_rows.csv (8948 bytes)
FE89A56D8DCD2F781D6D74C209D9E59C9BD1BBB58B1E2D5F3D5F21B4A939837D  scratch\delta7_delta8_bfs_probe_20261028_v1\summary.json (200 bytes)
7E59C4D0A1C4021F27A40DEAE36F4DA09741FCEBDB3862F62D9C0B47D171C228  scratch\delta8_bfs_rows_probe_20261028_v1\delta8_bfs_rows.csv (10326 bytes)
D6F35C56ECC08EF784F329DEF4E258D4A5E211CCB337FB76F83BC1C237317895  scratch\delta8_bfs_rows_probe_20261028_v1\summary.json (102 bytes)
```

## Delta=5 (reference implementation, verified)

- Theorem: `delta5_branch_a_complete_exclusion`, file
  `Rule30DeltaSliceCertificateChecker.lean` (namespace
  `WolframRule30CertificateSoundness`, no imports).
- Independent re-run 2026-10-28: `lake env lean Rule30DeltaSliceCertificateChecker.lean`
  exited 0, stderr empty; `#print axioms` only `propext`, `Classical.choice`,
  `Quot.sound`. Logs: `scratch\delta5_reverification_20261028_v1\` (`lean4.exit.txt` = 0).
- Certificate: 116 rows, 59 terminal leaves (per-root 1+8+10+2+1+8+15+14),
  `delta5_forest_node_count_eq_116` by `rfl`; deepest stage 13, modulus 16384.

## Delta=7 (computational certificate; Lean port pending)

Wolfram probe: `runDeltaBFS[7, 16, True]` (odd-D branch of
`scripts\VerifyDelta5AndSlicesCertificate.wls`). Closed at stage 12;
final anti-diagonals 31, 32 (`7 + 2*12 = 31`, `+1 = 32`). Roots are mod 16
(stage-0 `n_modulus` 16), so the Lean forest needs a mod-16 reusable theorem,
not the mod-8 `reusable_slice_certificate_sound` unchanged.

### Count reconciliation (185 rows)

- Rows: 185 = 81 `survives` + 87 `eliminated_odd_probe` + 17
  `eliminated_GM_collision`.
- Terminal elimination rows: 104. Unique `(stage, modulus, residue, reason)`
  leaves: 98.
- The six collisions are exactly the cross-branch duplicates below. Within one
  initial-prefix branch there are ZERO duplicates. A Delta=7 leaf key must
  therefore carry its branch (equivalently stage-0 prefix `100`/`101`, or split
  the BFS into two branch-specific checkers/forests). Dropping the branch
  silently merges leaves and loses the reason/coverage audit trail.

| u3 branch | rows | survives | terminal rows | unique leaves | max stage | max modulus |
|---|---|---|---|---|---|---|
| `u3=0` (`100...`) | 83 | 35 | 48 | 48 | 10 | 16384 |
| `u3=1` (`101...`) | 102 | 46 | 56 | 56 | 12 | 32768 |

Cross-branch duplicate terminal keys (same key, both `u3` values, same reason):

```
(0,16,2,oddProbe) (0,16,5,oddProbe) (0,16,7,oddProbe) (0,16,8,oddProbe)
(1,32,29,oddProbe) (2,64,13,gmCollision)
```

Child-coverage sanity (Wolfram rows only): every `survives` row has at least one
next-stage row in the same branch with residue congruent mod the parent modulus;
observed child/parent modulus ratios are 1 (step1-like) in 9 cases and 2 (split)
in 144 cases. This is a Wolfram-side sanity check, not a Lean coverage proof.

### Initialization / coverage: OPEN verification item (not yet established)

For Delta=5 (`D=5`, `t=2` where `D=2t+1`), the Lean stage-0 pair is columns 4,5
and needs only `u1=true, u2=false`: `initStage0FullState_valid` discharges it
directly. For Delta=7 (`D=7`, `t=3`), the stage-0 pair is columns 6,7, and by
`reconLeft_eq_rawWave` / cone locality those columns may depend on `u3`, which
is NOT fixed by `u1=true, u2=false`.

Wolfram side (already covered computationally): `runDeltaBFS` seeds `initUList`
from `{1,0}` extended to length `numInitialU = Quotient[7,2] = 3`, giving
exactly the Golden-Mean-valid prefixes `100` and `101`; stage-0 rows show both.

Lean side (required; not done): construct the Delta=7 initial state for BOTH
`u3` values and prove coverage. Proposed explicit construction to verify:

```
InitD7Pair b :=
  stepPair 7 false (stepPair 6 b
    (stepPair 5 false (stepPair 4 false
      (stepPair 3 false initPeriodicCols12Fixed))))
InitD7Full b := (InitD7Pair b, b)
```

Here the `stepPair 6 b` step is exactly where the free bit `b = u3` enters
(the even column-6 top bit); the other even step uses the fixed `u2=false`.
Theorems to prove (names indicative):

- `initD7StageState_valid`: for a Delta=7 candidate `a, n`,
  `ValidD7StageState (relCarrier a n) 0 (InitD7Full (relCarrier a n 3))`.
- Branch coverage: case split on `relCarrier a n 3 = false/true`; each case is
  handled by that branch's forest, so no admissible `u3` value is missing.

Parameterizing stage indices alone does not establish any of this.

### Delta=7 generalized indexing (targets to prove, not assumed)

- Survival boundary: `M = 2*n + 7`; probes
  `rawWave u (7 + 2*s) (2*n + 7 + s) = true` and
  `rawWave u (8 + 2*s) (2*n + 7 + s) = true`.
- Stage invariant: `ValidPeriodicPair u (6 + 2*s) st.1` with
  `st.2 = u (3 + s)`.
- Advance: even column `8 + 2*s`, `dBase = 2*r + 7 + s`, flip, then odd step
  `9 + 2*s`, forcing bit `u (4 + s)`.
- Terminal: oddProbe on column `7 + 2*s`; gmCollision on column `8 + 2*s`
  after the even step, using `st.2 && bNext`.
- `ValidPeriodicCol.eval_at_progression` must be generalized from `+5` to `+7`
  (base-depth and progression arithmetic).
- Forest: 16 roots (mod 16) per `u3` branch, with branch-specific
  `checkLeafSem`-analogues starting from `InitD7Full false` / `InitD7Full true`,
  plus a mod-16 reusable forest soundness theorem.

## Delta=8 (separate track — do not force the odd-D port)

Even `D=8` does not fit `D=2t+1`. Its Wolfram branch (`Last[uTup]==0` cases,
`evalW1`) differs and needs its own indexing/initialization justification.

Probe rows: `scratch\delta8_bfs_rows_probe_20261028_v1\delta8_bfs_rows.csv`
(222 rows = 93 survives + 94 odd-probe + 35 GM; 129 terminal rows, 126 unique
keys; closed stage 9; final anti-diagonals 26, 27; max modulus 4096).
Regenerate with `run_delta8_rows.wls` in that directory (derived scratch copy of
the original `.wls` with even-D row recording enabled). Reconcile its 129-vs-126
terminal-row difference branch-by-branch before any port. Do not start the
Delta=8 Lean port until its own packet justifies initialization and coverage.

## Port plan (Delta=7), scratch-first

1. Copy `Rule30DeltaSliceCertificateChecker.lean` to
   `scratch/delta7_lean_port_handoff_20261028_v1/Delta7PortScratch.lean`
   (never edit the root checker during the port).
2. Generalize the D=5 stage section to D=7 per the indexing above, including
   the two-branch initial-state construction and coverage proof; resolve the
   leaf-key branch collision (branch-specific leaf checkers/forests, so the
   six cross-branch duplicate keys are never silently merged).
3. Add a mod-16 reusable forest soundness theorem (generalize the mod-8
   `reusable_slice_certificate_sound` / `checkMod8Forest` usage).
4. Generate branch-specific terminal-leaf tables + 16 `CertTree`s per branch
   from the CSV (48 leaves for `u3=0`, 56 for `u3=1`; 98 unique total with
   branch labels retained); prove the node-count identity.
5. Compile loop in scratch:
   `lake env lean scratch/delta7_lean_port_handoff_20261028_v1/Delta7PortScratch.lean`
   Record stdout/stderr, exit code, elapsed time, and peak memory. Iterate
   until EXIT=0, or stop and report the first blocking lemma precisely.
6. Promote only on EXIT=0 + axiom audit showing only `propext`,
   `Classical.choice`, `Quot.sound` (no `sorryAx`, no `sorry`/`native_decide`/
   `bv_decide`/custom `axiom`): copy the Delta=7 section into a new root file
   (proposed `Rule30Delta7SliceCertificateChecker.lean`), re-run, update
   `THEOREM_MAP_1_TO_173.md` + a Delta=7 status note, commit locally.
   Push only on the user's explicit call.

## Commands (reproduce)

```powershell
cd C:\Users\walla\source\repos\Rule30PrizeKit-private
& 'C:\Program Files\Wolfram Research\WolframScript\wolframscript.exe' -code '$Version'
lake env lean Rule30DeltaSliceCertificateChecker.lean
& 'C:\Program Files\Wolfram Research\WolframScript\wolframscript.exe' -file scripts\VerifyDelta5AndSlicesCertificate.wls
& 'C:\Program Files\Wolfram Research\WolframScript\wolframscript.exe' -file scratch\delta8_bfs_rows_probe_20261028_v1\run_delta8_rows.wls
```

## Claim boundary

- Delta=5: Lean-verified standalone exclusion (re-verified 2026-10-28).
- Delta=7 / Delta=8: Wolfram computational closure only. Lean ports pending.
- None of these yet implies the official `Problem1`; the bridge from the
  standalone `reconLeft`/`rawWave` framework to the kit `cell` remains an open
  mathematical obligation and must be proved separately.
- External results (Anthropic 67.25%, OpenAI quasi-RH 7/8) are motivation
  only and are not used as proof ingredients anywhere in this packet.



