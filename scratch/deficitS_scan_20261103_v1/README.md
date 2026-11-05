# deficitS_scan_20261103_v1 — external cross-run, ingested

## Provenance

Extracted 2026-11-03 from `scratch/slack_horizon_sharpness_20261103_v1/provenance_artifact_for refactor_and_split_etc_then_delete_after_cloned.md`, lines 1–605 (the trailing lines 608–613 of that file are a chat fragment, not code, and were not carried over).

**Extraction is byte-verified.** The extracted `probe_deficitS_scan.py` has SHA-256 starting **`C370436C`**, which matches the value the author published for their original (`c370436c`) exactly, with LF line endings. A CRLF variant hashes to `C85C41A9` and is *not* the original — recorded so nobody "fixes" the endings and then wonders why the hash moved.

## What this is

An independent implementation of the same diagnostic, written outside this repository:

- pure Python 3, standard library only, no third-party packages;
- its own Rule 30 grid (single seed, exact, no boundary effects), built to `t = 260`;
- structural calibration **before** any analysis: `cell(14,−3) = 1` (module-proved), both light-cone edges `= 1`, zeros outside the cone;
- **trace calibration**: re-runs the refinement and aborts unless all 14 recorded rows (`U`, `j*`, `first_1_W`, last pair, `u − j*`) match;
- correlation scan with Pearson / Spearman / Kendall τ-b, seeded permutation p-values (exact when `n! ≤ perms`), leave-one-out ranges, Bonferroni threshold, and two deconfounded slices;
- agitation: **A1** tie rule flipped, **A2** iid fair-bit null, **A3** extended grid (`t0 40…80`, `P 3…12`, `K ∈ {4,8,16}` → 1,228 configurations);
- an error-connector probe that logs every deviation it finds with a kill criterion.

## Run

```powershell
cd scratch\deficitS_scan_20261103_v1
python probe_deficitS_scan.py
# options: --seed S  --perms N  --null-reps N
```

Outputs to `out/`: `run.log`, `results.json`, `traces_14.txt` (every width step: pool, bits, `#T`/`#F`, tie, keep), `grid.csv`. The author reports ~40 s and byte-identical reruns.

## What it found — and it is the sharpest result in this whole arc

1. **All 14 rows reproduce exactly.** Independent of both my PowerShell probe and the author's own record.
2. **The tie operator decides the survivor in 14/14 rows.** Flip "keep TRUE on ties" to "keep FALSE" and every survivor changes (60→54, 90→63, 66→74, 59→84, 104→74, …). Independently re-derived in-repo before adoption. Therefore **the survivor is an invariant of `refinePoolStep`'s tie-break, not of Rule 30.** Any "survivor law" is a statement about our convention.
3. **The deficit's apparent growth is a range artifact.** `deficitS_idx ∈ [0, K−1]` by construction. Raw Spearman `+0.541` (K), `+0.503` (splits), `+0.370` (width), all `p = 0.0005`; normalised `−0.013`, `+0.001`, `+0.009`. Within fixed `K`, all twelve correlations have `|ρ| ≤ 0.054`.
4. **iid null: nothing survives.** Coin-flip bits in place of Rule 30 put every correlation inside the 95 % band (`p = 0.38 / 0.81 / 0.85`) and leave **0/14** rows outside their own band. The refinement on the real orbit is statistically indistinguishable from the same refinement on random bits.
5. **Survivor position is consistent with uniform**: per-K χ² `p = 0.25` (K=4), `0.96` (K=8), `0.092` (K=16). The K=16 lean (mean index 6.77 vs 7.5) is **below** the logging threshold and needs a decorrelated rerun.
6. **Small-sample instability:** the 14-row `t0` Spearman has the opposite sign to the grid's `−0.02…−0.03`, so my earlier "survivor tracks absolute time" reading is downgraded to unresolved.

## Definitional note

The author could not see our pinned `deficit_S`, so they used the labelled reading `deficitS_time = U − survivor` and `deficitS_idx = (U − survivor)/P`. That is our **`DeficitS`**, not our `DeficitU`; the two coincide in only 4 of 14 rows (see `EC-DEFICIT-AMBIGUITY` in the sibling folder's ledger). Both implementations are now on the correct side of that ambiguity.

## Boundaries

- These are finite observations of the real orbit at chosen times. They prove nothing about `hcenter`, periodicity, or any Lean statement.
- The sample is confounded: 12 of 14 rows have `t0 = 54`, 10 of 14 have `K = 8`. And all grid rows share Rule 30 cells, so every p-value here is optimistic.
- **Do not edit** `scratch/slack_horizon_sharpness_20261103_v1/README.md`. That is the author's original record, restored verbatim; our addendum there is appended and marked.

## Files

| file | role |
|---|---|
| `probe_deficitS_scan.py` | the ingested script, SHA-256 `C370436C…` |
| `run_stdout.txt` / `run_stderr.txt` | in-repo run of record |
| `out/` | `run.log`, `results.json`, `traces_14.txt`, `grid.csv` |

## Reproduction verification — full, and byte-level

The script was run in-repo on Python 3.11.5 with default parameters (`seed=20261103`, `perms=20000`, `null_reps=2000`). Structural calibration passed (all four checks), trace calibration passed (**14/14 rows OK**), and the headline numbers match the author's report exactly — including `K=16 χ² = 22.51, df = 15, p = 0.0918, mean 6.772 vs 7.5`.

Output hashes, compared against the prefixes the author published:

| artifact | author's prefix | this run, raw | this run, LF-normalised | verdict |
|---|---|---|---|---|
| `probe_deficitS_scan.py` | `c370436c` | `C370436C` | — | **identical** |
| `out/traces_14.txt` | `50661816` | `A1E4B88D` | **`50661816`** | **identical modulo line endings** |
| `out/grid.csv` | `bc131ea2` | `20F444FC` | **`BC131EA2`** | **identical modulo line endings** |
| `out/results.json` | `6808b1db` | `0563BDFA` | cannot match | embeds `run_utc`, so it can never be byte-stable |

`traces_14.txt` had 113 CRLF pairs and `grid.csv` 1,229; converting to LF reproduces the author's hashes exactly. So the run is a **complete reproduction**, not merely an agreement in values.

### `EC-LINEENDINGS` — a text-artifact hash is platform-dependent

This is worth stating as a rule, because it nearly falsified a correct reproduction: **the same text file hashes differently on Windows and Linux** under Python's default text-mode newline translation. A SHA-256 quoted for a text artifact is therefore *not* evidence of equality across platforms unless the writer pins the newline (`open(..., newline="")`) or the comparison normalises first. Both this folder's README and the sibling ledger record the rule.

## Wrapper artifact — deleted after cloning, as its name instructed

The transport file
`scratch/slack_horizon_sharpness_20261103_v1/provenance_artifact_for refactor_and_split_etc_then_delete_after_cloned.md`
(34,727 bytes, SHA-256 `93E33920E8A0073175ACEFC3280655643306F3C9F01F9B0929DB9A0AE82D0300`) was the wrapper, not a record: lines 1–605 were the script verbatim and lines 608–613 were a chat fragment.

Sequence followed, and it matters for the audit:

1. **Extract** — lines 1–605 written to `probe_deficitS_scan.py` as LF.
2. **Verify** — extracted file hashes to `C370436C…`, matching the author's published prefix exactly. This is the gate; the wrapper is not touched until it passes.
3. **Clone** — committed as `41e7cb5` together with this README, the run streams and `out/`.
4. **Delete** — only then was the wrapper removed.

So nothing of its content is lost, and if the extraction had been wrong the wrapper would still be here. The deletion is recorded here rather than performed silently, and it is the only deletion in this folder's history.

## Related

- `../slack_horizon_sharpness_20261103_v1/README.md` — author's record + our addendum (tie-operator table, range artifact, iid null).
- `../slack_horizon_sharpness_20261103_v1/EC_LEDGER.md` — `EC-CROSS-RUN`, `EC-TIE-OPERATOR`, `EC-RANGE-ARTIFACT`.
- `../slack_horizon_sharpness_20261103_v1/DEVIATION_TEST.md` — our independent uniform-baseline test, same verdict.
