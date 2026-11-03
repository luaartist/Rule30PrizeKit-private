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

