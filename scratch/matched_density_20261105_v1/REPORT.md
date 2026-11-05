# Matched-density measurement — does the forest respond to Rule 30 cell ARRANGEMENT?

Probe: `probe_matched_density.py`. Pilot: `pilot_matched_density.py`, cost in `pilot_cost.json`.
Date: 2026-11-05. **Initial measurement experiment.** Not a prediction task, not a periodicity
proof, not a verdict on `CQ01Empty` or on pigeonhole arguments.

## Provenance

| | |
|---|---|
| model | `C:/Users/walla/source/repos/springboard/models/grok_400_trees.py` |
| sha256 (raw bytes) | `1cded468a66e2f358dd1b9378e68932ebd11f6f5ffc1bea8bd1c6e41f1a97791` |
| LF-normalised sha256 | `83db0bd4…263f` (matches `MODEL_MANIFEST.md`; raw differs by 1,223,800 CRLF) |
| initial condition | single seed, `cell(0,c) = 1` iff `c == 0` |
| boundary | outside the cone reads 0 |
| rows | `t = 0 … 1199` |
| window | `c = -49 … +50`, 100 cells, centre column at feature index 49 |
| feature order | `features[k] = cell(t, -49+k)`, increasing `c` |
| encoding | raw 0/1, centred to `{-0.5, +0.5}` |
| shuffles | 100 per row, `random.Random(20261105 + t)`, duplicates **retained** (35 seen) |
| instrument | `forest_proxy.py` — reproduces the 400 trees exactly (16,000 comparison inputs, **0 mismatches**), returns stable per-tree terminal-node IDs |

**Pilot / runtime.** Pilot measured 0.33 ms/evaluation → 121,200 evaluations estimated at 41 s.
**Actual 352 s**, 8.6× the estimate, because the instrumented proxy also returns leaf IDs and maintains
400 × 101 histograms per row. The full 100-shuffle design was kept; nothing was silently reduced.

## Sanity checks (all passed)

```
all-zero vector x5, identical output and signature : True      ensemble 1.4407499375000001, 103 ids
all-one vector                                     : 1.1741424725000011, 348 ids
zero vs one SHARE leaf ids                         : 0
identity permutation reproduces signature + output : True (row 5)
uniform window unchanged by shuffling              : True
rows with zero shuffle variance                    : 0
density preserved in every control (asserted)      : True
```

**All-zero and all-one feature vectors land in disjoint leaf sets across all 400 trees** — 0 shared IDs.

## Ensemble response

```
density k over the 1200 windows: min 1, max 65, mean 49.06
|ensemble diff|  mean 0.07637179   max 0.28528543
signed diff      mean +0.02813137  min -0.28414615  max +0.28528543
```

Ensemble output range across the run ≈ `[1.04, 1.71]` (width ≈ 0.67). So mean absolute arrangement
effect **0.076 ≈ 11 % of the output range**, largest single effect **0.285 ≈ 43 %**.

Signed and absolute are separate as required: signed mean `+0.028` ≪ mean absolute `0.076`, so
**cancellation is substantial but not total** — a residual positive bias survives.

By 200-row block (`leaf changes` is a COUNT out of 400, not a fraction — label bug in the probe's
console output, corrected here):

| block | mean \|diff\| | mean signed | leaf changes /400 | hidden by equal value | mean k |
|---|---|---|---|---|---|
| 0–199 | 0.09391 | +0.00458 | 356.3 | 0.25 | 44.13 |
| 200–399 | 0.09418 | +0.00048 | 365.1 | 0.26 | 50.16 |
| 400–599 | 0.09274 | +0.00093 | 364.2 | 0.30 | 50.31 |
| 600–799 | 0.07891 | +0.06431 | 363.9 | 0.32 | 49.88 |
| 800–999 | 0.05245 | +0.05245 | 359.5 | 0.33 | 49.85 |
| 1000–1199 | 0.04604 | +0.04604 | 359.2 | 0.32 | 50.00 |

The absolute effect **halves** from early to late blocks while density stays near 50. Reported as
observed; unexplained, and confounded with the window/cone relation (for `t < 50` part of the window
lies outside the cone).

## Rank of the original among its own 100 controls

```
mean 59.12   min 0   max 100
rows in the 5 % / 95 % tails: 105 of 1200 (8.75 %, vs 10 % under exchangeability)
```

These **disagree in direction**: mean rank shifted up (`59.1` vs `50.5`) while the tail count is
slightly *below* expectation. Adjacent Rule 30 rows share almost all their cells, so rows are
dependent and neither number is a significance statement. Reported, not tested.

## Leaf signatures — the larger effect is here

```
mean trees changing leaf under density-preserving shuffle : 361.4 of 400  (90.3 %)
max                                                       : 384.2 of 400  (96.0 %)
leaf changed but prediction value equal                   : 0.30 trees per row  (rare)
```

**Averaging does not mask the sensitivity.** Only 0.3 of 400 trees per row change leaf while keeping
the same value, so leaf changes overwhelmingly come with real value changes; the ensemble average is
not hiding a hidden-only effect.

Per-tree leaf-distribution distance (TVD, original windows vs their shuffled controls), each tree
weighted equally, leaf IDs never pooled across trees:

```
TVD over all 1200 rows: mean 0.3878  median 0.4038  max 0.4962  min 0.1623
occupied leaves per tree: original mean 82.8 (max 202)   shuffled mean 238.5 (max 634)
```

Shuffled controls occupy **2.9× as many distinct leaves per tree** as the original windows.

| block | mean TVD | max TVD |
|---|---|---|
| 0 | 0.2447 | 0.4189 |
| 1 | 0.2135 | 0.4194 |
| 2 | 0.2113 | 0.3973 |
| 3 | 0.5719 | 0.8333 |
| 4 | 0.8803 | 0.9999 |
| 5 | 0.8980 | 0.9999 |

**Flagged as confounded — do not read this as a time trend.** TVD rises sharply in late blocks while
ensemble `|diff|` *falls*. The likely driver is occupancy: as samples accumulate, the original windows
concentrate on few leaves relative to their shuffles, and TVD → 1 mechanically as supports approach
disjointness. This is an estimator artifact, not growing sensitivity.

## Examples (largest and smallest, both reported)

```
largest |diff|
  t= 319 k=48 orig=1.65242785 mean=1.36714242 absdiff=0.28528543 rank=100 leafchg=367.1
  t= 101 k=53 orig=1.08314800 mean=1.36729415 absdiff=0.28414615 rank=  1 leafchg=371.0
  t= 588 k=46 orig=1.10805065 mean=1.38897905 absdiff=0.28092840 rank=  0 leafchg=379.8
  t= 485 k=60 orig=1.60889830 mean=1.33132467 absdiff=0.27757363 rank=100 leafchg=352.2
  t= 579 k=48 orig=1.63326180 mean=1.36006366 absdiff=0.27319814 rank=100 leafchg=360.0
smallest |diff|
  t= 305 k=55 orig=1.35249431 mean=1.35341334 absdiff=0.00091903 rank=51 leafchg=362.7
  t= 748 k=46 orig=1.37285951 mean=1.37354450 absdiff=0.00068499 rank=44 leafchg=358.8
  t= 649 k=50 orig=1.34275816 mean=1.34321140 absdiff=0.00045324 rank=52 leafchg=375.2
  t= 580 k=54 orig=1.33347156 mean=1.33375772 absdiff=0.00028616 rank=51 leafchg=360.6
  t= 739 k=52 orig=1.35798298 mean=1.35776387 absdiff=0.00021911 rank=49 leafchg=361.3
```

Even rows with the *smallest* ensemble effect show ~360/400 trees changing leaf. The ensemble output is
nearly identical while the internal signature is ~90 % different — the two measurements dissociate, in
the direction "the signature sees more than the average does".

## Answers to the three questions asked

**What changes under density-preserving shuffling?** Nearly everything, at both levels — mean absolute
ensemble change `0.076` (~11 % of output range, max ~43 %), and 90.3 % of trees changing terminal node.

**How large?** Large at both levels. Signed mean `+0.028` shows partial cancellation; leaf turnover of
90 % with only 0.3/400 hidden-by-equal-value shows the change is real, not cosmetic.

**Visible in the ensemble, the signature, or both?** **Both**, and the signature is the more sensitive —
rows with negligible ensemble difference still show ~90 % leaf turnover.

## Interpretation and limits

- This is **arrangement sensitivity at fixed density on these inputs**. Real and measurable.
- Mean rank (`59.1`) and tail count (`8.75 %`) **disagree in direction**, and rows are dependent, so
  **no significance claim is made**. Effect sizes, control distributions and consistency are reported.
- Position-specific feature preferences alone can produce this: the trees split on particular
  `features[i]` at fixed thresholds, so permuting positions changes which thresholds fire. This does
  **not** establish a learned Rule 30 invariant, a uniquely Rule 30 phenomenon, or predictive power.
  The same experiment on any non-uniform binary window would be expected to show arrangement
  sensitivity.
- The TVD block trend is an estimator artifact.
- The `|diff|` decline across blocks is real in the data, unexplained, and confounded.
- **No periodicity claim, no pigeonhole claim, no next-`010` prediction, no centre-bit prediction.**

## Files and instrumentation limits

`probe_matched_density.py`, `forest_proxy.py`, `pilot_matched_density.py`, `per_row.csv` (1,200 rows),
`per_tree.csv` (400 rows, TVD overall and per block), `summary.json`, `run_out.txt`, `pilot_cost.json`.

Limits, stated plainly: leaf IDs come from the proxy's parser, not from the original module (which has
no injection point). The proxy reproduces every tree's output exactly on 16,000 inputs (binary and
continuous), but it is a reimplementation, so a parser bug on an **untaken** branch would be invisible.
Leaf-ID stability within a run is guaranteed by construction; identity across runs is guaranteed only
while the source file is unchanged.