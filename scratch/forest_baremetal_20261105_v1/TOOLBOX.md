# Scratch tool box — generalisation, and the four narrowings applied

`toolbox.py`. **First a correction that invalidates part of the earlier runs:** I generated rows with
half-width `W = 200` over `T = 400` (and `T = 1700` in the first attempt). The light cone needs `W ≥ T`,
otherwise the centre value past `t ≈ W` is boundary-contaminated. The `T = 1700` run showed it starkly:
**0 positives in the test window**. Fixed to `W = T = 800`; all numbers below use the sound version.

Train `t ∈ [0,200]` (201 rows, 18 positives). Test `t ∈ [500,800]` (301 rows, 37 positives). Disjoint.

## The decisive result: the discrimination does not transfer

```
N1/M  best single tree chosen on TRAIN, then evaluated on TEST
      chosen tree #138   TRAIN AUC=0.7594   TEST AUC=0.4874
      test SE(AUC) ~ 0.0508  =>  TEST is 0.25 SE from chance
```

A tree scoring **0.7594** on the data it was selected from scores **0.4874** — chance — on held-out rows.
This is the held-out confirmation of what the multiplicity arithmetic suspected: the earlier "AUC 0.6616"
was selection, and here the same phenomenon is measured directly rather than inferred. **No 010 signal
transfers off the selection set.**

## The four narrowings, each measured

| narrowing | measurement | verdict |
|---|---|---|
| **N1** noninjective ≠ uninformative | 0 trees exactly separate the TRAIN labels; best held-out AUC 0.4874 | the *concern* was right in principle, but here no tree carries the label |
| **N2** "fewer trees lose information" | **greedy removal: 393 of 400 removed, 7 remain, still distinguishing all 502 rows** | **FALSE on this sample.** My earlier claim was wrong |
| **N3** "structure-blind" | 0 leaf-vectors shared by >1 row, so the alignment test is vacuous | **remains a hypothesis**, not a consequence of the counts |
| **N4** "aperiodic mean" | no repeated ensemble-mean value *detected* in the tested range | **not** aperiodicity — measured-range statement only |

N2 is the most surprising: **seven trees suffice** to separate all 502 rows. The ensemble is massively
redundant on this input distribution, which also means "add more trees" is the wrong direction.

## A bug I am not going to paper over

The 1-NN transfer line printed `precision=0.027 recall=1.000` against a test base rate of 0.123. That is
**arithmetically impossible**: with 37 positives among 301 rows, recall 1.0 forces `tp = 37`, hence
`precision ≥ 37/301 = 0.123`. A precision of 0.027 would require ≥1370 predictions from 301 rows.

So that line has a defect and **should be discarded, not interpreted**. Recorded rather than quietly
removed, because it is exactly the class of number that would otherwise get carried forward as a finding.

## Where this leaves the composite question

The reservoir bleed from the previous run is **not** affected by the light-cone bug only if it was
computed with sound parameters — it was not (`T = 400, W = 200`). So the `corr ≈ +0.485` and the
`AUC < 0.5` figures need re-running at `W ≥ T` before they can be believed. That is the honest status:
**unverified pending re-run**, not established.

## What survives, sound

- The forest distinguishes all rows on a **sound** light cone (502 rows, `W = T = 800`).
- **Seven trees** suffice for that — the ensemble is redundant, against my earlier claim.
- Held-out AUC is at chance for the best-selected tree — the signal is selection, now demonstrated by
  transfer rather than argued from multiplicity.
- "Structure-blind" and "aperiodic" were both overstatements and are now stated as hypotheses / measured-range
  claims respectively.

## The question that is still open and still worth chasing

> does a **simple readout** capture `010` behaviour on **new** rows?

On the 400-vector, no — held-out AUC is chance. But N2 says the vector is redundant (7 trees enough), and
the reservoir adds memory that the forest lacks. The untried combination is a **small, deliberately chosen
subset** (≤7 trees) feeding a **learned** readout on reservoir state, evaluated strictly held-out. That is
a genuinely different object from anything measured here, and nothing above rules it out.
