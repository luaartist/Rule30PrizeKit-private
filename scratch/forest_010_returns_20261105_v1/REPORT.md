# `010`-return process into the forest — real Rule 30 vs actual coins

Probe: `feed_010_returns.py`, output `summary_010_returns.json`. Date: 2026-11-05.
Measurement only. No retraining, no feedback into the automaton, no model modification.

## Why this experiment, and what it corrects

In the previous session I compared measured `010` return gaps against `geometric(1/8)` per-gap and
declared a 2.31× excess at gap 2. That null was **wrong**: overlapping word starts are dependent, so
`010` at `K` needs `X[K+2]=1` and `010` at `K+1` needs `X[K+2]=0` — gap 1 is impossible for a fair coin
too, and the correct `P(gap=1)=0`, `P(gap=2)=1/4`.

Here the control is generated the right way: **actual coin bit streams, run through the identical
`010` extraction code**. The dependence structure is therefore correct by construction, not assumed.

## Provenance

| | |
|---|---|
| real stream | Rule 30 single seed, centre column, boundary 0 outside cone |
| real stream check | bit-parallel build cross-verified against a naive list build (`match: True`, N = 600) and hand-checked at `t = 0..4` → `1,1,0,1,1` |
| extraction | positions `K` with `bits[K:K+3] == [0,1,0]`; gaps = successive position differences |
| control | iid fair bits from `random.Random(20261105 + j).getrandbits(1)`, same length, **same extractor** |
| length | 200,000 bits per stream |
| real result | 25,040 occurrences → 25,039 gaps, mean **7.9867** |
| coin streams | 5 independent, means 7.9723, 7.9877, 7.9567, 8.0633, 7.9697 |
| features | last 100 gaps per window; encodings `raw_gap` and `zscored_gap` reported separately |
| windows | 1,200 real, 1,200 coin (240 per coin stream) |

**Extractor sanity:** `gap == 1` absent in the real stream **and** in all five coin streams. That is
the overlap constraint, reproduced by actual bit streams — exactly the check that was missing before.

## Results — `raw_gap` encoding

```
real output: n=1200  mean 1.5709504481  sd 0.0146668116  range [1.5255880475, 1.5979222775]  803 distinct
coin output: n=1200  mean 1.5705871458  sd 0.0148439151  range [1.5255880475, 1.5973456425]  783 distinct

range overlap            [1.52558805, 1.59734564]   width 0.07175760
output histogram TVD     0.0800   (25 bins)
leaf-signature frac differing:
    real-vs-coin   0.0818
    real-vs-real   0.0840
    coin-vs-coin   0.0842
```

## Results — `zscored_gap` encoding

```
real output: n=1200  mean 1.4298254031  sd 0.0980591747  range [1.0334845775, 1.7185275500]  1200 distinct
coin output: n=1200  mean 1.4274020439  sd 0.0970346771  range [1.0386798150, 1.7416754575]  1200 distinct

range overlap            [1.03867982, 1.71852755]   width 0.67984773
output histogram TVD     0.0483   (25 bins)
leaf-signature frac differing:
    real-vs-coin   0.9375
    real-vs-real   0.9419
    coin-vs-coin   0.9384
```

## The measurement

**In both encodings the forest does not separate real `010`-returns from coin `010`-returns.**

The decisive comparison is the leaf-signature distance, because it is the more sensitive instrument
(the matched-density experiment showed the signature sees effects the ensemble average averages away):

| encoding | real-vs-coin | real-vs-real | coin-vs-coin | verdict |
|---|---|---|---|---|
| `raw_gap` | **0.0818** | 0.0840 | 0.0842 | cross **below** both within |
| `zscored_gap` | **0.9375** | 0.9419 | 0.9384 | cross **below** real-within, ≈ coin-within |

**Real-vs-coin is smaller than real-vs-real in both encodings.** Two consecutive real windows differ
by *more* than a real window differs from a coin window. There is no separation.

Ensemble output agrees: means differ by `3.6e-4` (`raw_gap`) and `2.4e-3` (`zscored_gap`) against
standard deviations of `1.5e-2` and `9.7e-2` — differences of 0.02 and 0.03 standard deviations.
The output ranges overlap almost completely (`raw_gap`: overlap width 0.0718 out of total span 0.0723,
i.e. **99 %**).

## Interpretation

The `010`-return-gap process, fed to this forest, is **indistinguishable from a coin-driven process of
the same construction**. This is the well-controlled version of the earlier comparison, and it settles
that specific question in the negative:

- It is **not** a claim that Rule 30's `010` returns *are* coin-like. Mean gaps are 7.9867 (real) vs
  7.9567–8.0633 (coins) — close, but this measures the predictor's discriminability, not the process.
- The correct reading is about the **readout**: this forest, at this window size, with these two
  encodings, does not distinguish the two gap streams. That is a property of the fixed ensemble, not
  of the dynamics.

## Limits, stated plainly

- **Windows are heavily overlapping.** 1,200 windows drawn with step ≈ 20 from 25,039 real gaps, so
  consecutive windows share ~80 of 100 gaps. The 1,200 windows are far from independent observations;
  no significance test is attempted and none should be read in.
- The coin streams are shorter in effective sample (240 windows each) than the real stream's 1,200,
  so the coin sample is spread across 5 seeds to avoid one lucky stream dominating.
- Only two encodings tested. A different feature map (e.g. gap counts in bins, or cumulative gaps)
  could behave differently — untested.
- The control is iid fair bits, which matches the `010`-return law of Rule 30's own bit density
  (≈ 0.5) but is not the only possible null.
- **No periodicity claim, no pigeonhole claim, no prediction claim, no verdict on `CQ01Empty`.**

## Files

`feed_010_returns.py`, `summary_010_returns.json`, `r_out.txt`. The forest proxy used is
`../matched_density_20261105_v1/forest_proxy.py` (identical instrument, verified there).