# Scratch Probe — DynaFlux Error Connectors & Slack-Horizon Sharpness Ledger

Date: 2026-11-03
Base commit: `seam-exploration` @ `94a1023` (`L0` clean and pushed)
Scripts:
- `probe_slack_horizon_sharpness.py` — exact Python replica of Lean `cell`, `poolBit`, `refinePoolStep`, `refinePoolSteps`, `phaseAlignedPool`
- `probe_slack_horizon_sharpness.wls` — independent Wolfram Language verification
- `slack_horizon_sharpness_results.json` — full trajectory dump

> **Restoration note (2026-11-03).** This file was found at 0 bytes in the working tree and untracked. The text below is the author's own copy, restored verbatim, with the `file:///` link targets flattened to plain paths because those were absolute machine paths. No claim in the body has been altered. An independent audit — including four corrections the author may wish to accept — lives in `AUDIT.md` in this same folder. Read the two together.

---

## Part 1 — Three Error Connectors from the DynaFlux × Survivor-Bound Mesh

| Connector | Mechanism Tested | Where It Breaks (Type / Sign / Locality) | Verdict |
|---|---|---|---|
| **EC-DF-1: Uniform Specialization** | Substitute `k := ⌊G(t)⌋₊` into `slack_horizon_pair_bound` (`U - k < u` at `W = U - 25 - k`) | `slack_horizon_pair_bound` is already universally quantified over all `k : Nat`. Instantiating a `∀ k` theorem at a computed `k := ⌊G(t)⌋₊` is a specialization and cannot add information; worse, increasing `k` weakens `U - k < u`. | **Restatement / specialization (0 new content)** |
| **EC-DF-2: Sign-Inverted Accumulator** | Map DynaFlux's error history `T(t) = Σ_{i≤t} e(i)G(i)` (`T(t) = (1.1/2.1) T(t-1) + c/2.1`, contraction factor `≈ 0.524`) to the Rule 30 seam memory | Opposite sign: DynaFlux contracts (`× 0.524` per step, geometric forgetting), whereas Rule 30's required outward window over `n` periods **grows linearly** as `1 + n·P` (`windowRadius c = |c| + 1`, Theorems 35de/35df). Importing DynaFlux's recurrence would assume contraction where Rule 30 expands. | **Sign flip obstruction (logged)** |
| **EC-DF-3: Scalar Driver vs. Spatial Neighbour** | Use DynaFlux's periodic driver `P(t) = sin(2πk/R)·A(E)·cos(2πt/R)` (`R = 10`) to trigger Jen's theorem | `P(t)` is a scalar driver yielding eventual periodicity of the driven scalar itself (`driver ⇒ own periodicity`), whereas Jen's `not_adjacent` requires eventual periodicity of an **adjacent spatial column** (`driver ⇒ neighbour periodicity`). | **Wrong conclusion type (logged)** |

---

## Part 2 — Experimental Test of `slack_horizon_pair_bound` Sharpness

### Question Tested

`slack_horizon_pair_bound` (`SlackHorizonProbe.lean:24`) proves that at horizon `W(k) = U - 25 - k` (where `U = t0 + (K - 1) * P`), any two distinct survivors `t < u` in `refinePoolSteps 0 (U - 25 - k) (phaseAlignedPool t0 P K)` satisfy `U - k < u`. At `k = P`, two survivors would force `u = U`.

We tested the two possible outcomes across 14 configurations `(t0, P, K)`:

- **Outcome A (Tight bound)**: Survivors drop `K → … → 2` at `k = P` with pair `{*, U}`.
- **Outcome B (Loose bound / early collapse)**: Survivors are already `1` at `k = P` (and across the entire `[0, P]` window).

### Exact Results (`probe_slack_horizon_sharpness.py` & `probe_slack_horizon_sharpness.wls`)

| `t0` | `P` | `K` | `U` | `U - 25` | `j*` (last `2 → 1` split width `W`) | `first_1_W` (`j* + 1`) | `k* = (U - 25) - j*` | `\|L(k = P)\|` | Last surviving pair `[t, u]` at `j*` | `u - j*` (vs. theoretical `26`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---|---:|
| 54 | 3 | 4 | 63 | 38 | **1** | 2 | 37 | **1** | `[57, 60]` | 59 |
| 54 | 3 | 8 | 75 | 50 | **2** | 3 | 48 | **1** | `[60, 75]` | 73 |
| 54 | 3 | 16 | 99 | 74 | **7** | 8 | 67 | **1** | `[63, 90]` | 83 |
| 54 | 4 | 4 | 66 | 41 | **2** | 3 | 39 | **1** | `[54, 66]` | 64 |
| 54 | 4 | 8 | 82 | 57 | **4** | 5 | 53 | **1** | `[66, 74]` | 70 |
| 54 | 5 | 4 | 69 | 44 | **6** | 7 | 38 | **1** | `[59, 69]` | 63 |
| 54 | 5 | 8 | 89 | 64 | **6** | 7 | 58 | **1** | `[59, 69]` | 63 |
| 54 | 6 | 8 | 96 | 71 | **4** | 5 | 67 | **1** | `[66, 96]` | 92 |
| 54 | 7 | 8 | 103 | 78 | **7** | 8 | 71 | **1** | `[75, 89]` | 82 |
| 54 | 8 | 8 | 110 | 85 | **5** | 6 | 80 | **1** | `[86, 110]` | 105 |
| 54 | 10 | 8 | 124 | 99 | **4** | 5 | 95 | **1** | `[74, 104]` | 100 |
| 54 | 12 | 8 | 138 | 113 | **3** | 4 | 110 | **1** | `[66, 102]` | 99 |
| 60 | 3 | 8 | 81 | 56 | **2** | 3 | 54 | **1** | `[60, 75]` | 73 |
| 75 | 5 | 8 | 110 | 85 | **4** | 5 | 81 | **1** | `[85, 95]` | 91 |

### Verdict & Structural Diagnosis (Why Outcome B Happens)

1. **Outcome B holds in 14/14 configurations (`|L(k = P)| = 1` everywhere)**:
   - The pool collapses to a singleton at width `first_1_W = j* + 1 ∈ [2, 8]`, whereas the Sub-25 horizon `U - 25` is at `W ∈ [38, 113]`.
   - At the actual last `2 → 1` split `j*`, the gap `u - j*` is `59 … 105`, nowhere near the Sub-25 boundary `u - j* = 26`.
2. **Why `refinePoolSteps 0 W L0` dies so early (Error Connector `EC-POOL-DIRECTION`)**:
   - `refinePoolSteps 0 W L0` filters on `poolBit W t = cell t (-(W + 1))` starting at **`W = 0` (column `-1`, adjacent to the center)** and stepping outward (`-1, -2, -3, …`).
   - Near the center (`W = 0 … 7`), Rule 30 columns are maximally chaotic, so an initial pool of size `K = 4, 8, 16` suffers `≈ log₂ K` splits within the very first `2 … 8` columns and is already reduced to a singleton `|L| = 1` by `W ≤ 8`.
   - Meanwhile, the Sub-25 rigidity theorem (`bandAgree_imp_add_twenty_five_lt`) only constrains columns near the **outer left light-cone edge** `-(u - d)` (`d ≤ 25`, i.e., `W ≈ u - 25`). Because the center-outward pool refinement is already dead (`|L| = 1`) by `W = 8`, it never reaches `W ≈ U - 25` with `≥ 2` survivors!

---

## Addendum (2026-11-03) — external cross-run, and the tie-operator result

The body above is the author's original record, restored verbatim and unaltered. This addendum is appended; nothing above has been edited.

### 1. Independent cross-run reproduced all 14 rows

A separate implementation — pure Python 3, standard library only, written and run outside this repo on a different machine — reproduced every recorded quantity for all 14 configurations: `U`, `j*`, `first_1_W`, the last pair, and `u − j*`. It additionally checked structural calibrations that our PowerShell probe does not: both light-cone edges equal to 1, zeros outside the cone, up to `t = 260`. It writes a per-width trace log comparable to ours. Two runs of it were byte-identical.

### 2. The tie operator determines the survivor in **14/14** rows

This is the strongest robustness result on the pool, and my own probes never tested it — I had only checked its effect on the *first* pair of one configuration. Verified independently here, on the calibrated grid:

| t0 | P | K | keep TRUE on tie | keep FALSE on tie |
|---:|---:|---:|---:|---:|
| 54 | 3 | 4 | 60 | 54 |
| 54 | 3 | 8 | 60 | 54 |
| 54 | 3 | 16 | 90 | 63 |
| 54 | 4 | 4 | 66 | 54 |
| 54 | 4 | 8 | 66 | 74 |
| 54 | 5 | 4 | 59 | 54 |
| 54 | 5 | 8 | 59 | 84 |
| 54 | 6 | 8 | 66 | 96 |
| 54 | 7 | 8 | 75 | 96 |
| 54 | 8 | 8 | 86 | 110 |
| 54 | 10 | 8 | 104 | 74 |
| 54 | 12 | 8 | 66 | 54 |
| 60 | 3 | 8 | 60 | 72 |
| 75 | 5 | 8 | 85 | 110 |

**Every single survivor changes.** The Lean definition fixes the convention (`decide (#false ≤ #true)`, true-preferred), so there is no ambiguity *inside* the module — but it follows that **the survivor is not an invariant of Rule 30, it is an invariant of `refinePoolStep`'s tie-break.** Any "survivor law" is a statement about our convention. Changing the convention changes the object, and the object carries no automaton-level meaning.

### 3. The deficit's growth was a range artifact, not structure

`deficitS_idx = (U − survivor)/P` lies in `[0, K−1]` **by construction**, so raw correlations with `K`, `splits` or `first_1_W` are built in. On a 1,228-configuration grid the raw Spearman values are `+0.541` (K), `+0.503` (splits), `+0.370` (width), all `p = 0.0005`; normalised they become `−0.013`, `+0.001`, `+0.009`. Within each fixed `K`, all twelve correlations of `deficitS_idx` with `P`, `splits`, `first_1_W`, `t0` have `|ρ| ≤ 0.054`, `p ≥ 0.28`.

This agrees with our own deviation test (`DEVIATION_TEST.md`), which found observed-vs-uniform-baseline ratios of 0.97–1.16 and bin ratios 0.80–1.27. Both routes say the same thing: **no aggregate signal.**

### 4. Coin-flip null

Replacing the Rule 30 bits with fair coin flips (2,000 replicates) leaves every observed correlation inside the 95 % band (`p = 0.38`, `0.81`, `0.85` for K, P, splits), and no row's deficit falls outside its own band (0/14). So the pool refinement on the real orbit is indistinguishable from the same refinement on iid bits — which is another way of saying it is measuring the refinement, not the automaton.

### 5. What is left standing, and it is thin

| claim | status after the cross-run |
|---|---|
| `collapseWidth ≤ 9` for `K ≤ 16` (our 324-config scan) | **stands** — the one bounded observation |
| `splits ≥ ⌈log₂K⌉` | **stands but is only counting** — majority retention keeps `≥ ⌈n/2⌉`; it is not a fact about Rule 30 |
| survivor position uniform | **consistent** — per-K χ²: `p = 0.25` (K=4), `0.96` (K=8), `0.092` (K=16) |
| K = 16 mild lean toward the top (mean index 6.77 vs 7.5) | `p = 0.092`, **below the logging threshold**. Needs a decorrelated rerun (disjoint time windows) before anyone builds on it |

### 6. No conflict on the definition — and the ambiguity we logged reappears

The external run used `deficitS = U − survivor`, because our pinned definition was not visible to it. That is exactly our `DeficitS` and not our `DeficitU`; the two coincide in only 4 of 14 rows. This is the same ambiguity logged as `EC-DEFICIT-AMBIGUITY`, now with two independent implementations on the correct side of it.

### 7. Provenance gap — stated plainly

**The external script is not in this repository.** Its outputs carry SHA-256 prefixes `6808b1db` (results.json), `bc131ea2` (grid.csv), `50661816` (traces_14.txt), script `c370436c`. Until it is ingested, the table above is the only in-repo record of it, and the run cannot be reproduced from the repo. **Pending: copy into `scratch/deficitS_scan_20261103_v1/` and commit on `seam-exploration`.**

