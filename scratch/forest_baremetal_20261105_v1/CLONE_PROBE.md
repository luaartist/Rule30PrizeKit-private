# Clone probe — first signal that survives held-out evaluation

`clone_probe.py`. Sound light cone `W = T = 802`. Train `t ∈ [0,200]` (18 positives, base 0.090).
Test `t ∈ [500,800]` (37 positives, base 0.123). **Disjoint.** Readout learned on train only.

## The result

```
=== HELD-OUT: learned readout on reservoir(64) + 7 trees ===
  TRAIN AUC=0.9229   TEST AUC=0.7682   SE~0.0508  => 5.28 SE from chance
  test base rate=0.123  train base=0.090
```

**TEST AUC 0.7682, 5.28 standard errors above chance, on rows never seen during fitting.**

For comparison, the same table for everything measured before:

| readout | held-out AUC | verdict |
|---|---|---|
| best single tree, selected on train | 0.4874 | chance (0.25 SE) |
| 400-vector, 1-NN | defective, discarded | — |
| **reservoir(64) + 7 trees, learned** | **0.7682** | **5.28 SE** |

The composite generalises. Nothing else here did.

## Why this is not just centre-memory

`010` at `t` needs `centre[t]=0, centre[t+1]=1, centre[t+2]=0`. The reservoir state at `t` depends only on
`centre[0..t]` — it cannot contain `centre[t+1]` or `centre[t+2]`. So the readout is recovering
**future** values of the centre column from its past.

That is possible precisely because Rule 30 is deterministic: the whole future is a function of the
initial condition. The 0.7682 is a measurement of how much of that function this composite recovers —
a *predictive* statistic, not a forensic one.

## The debug window — what the trees actually do

Per-row feature sensitivity (which of the 100 window cells change a tree's output):

```
tree194 row  5:  12/100 features move it     row 60:  1/100     row120:  3/100
tree138 row  5:  13/100                      row 60:  6/100     row120:  4/100
tree  0 row  5:  10/100                      row 60:  1/100     row120:  1/100
```

**Each tree is locally 1–13 dimensional.** At any given row it depends on a handful of window cells, and
*which* cells varies with the row. This is the mechanism the instrumented clone exposes: the trees are not
global partitions of a 100-dim space, they are **locally thin slices** whose orientation moves with the
input. A single tree is useless (0.4874 held-out); seven thin, differently-oriented slices plus memory
suffice. That is a concrete architectural reason the composite works where the parts do not.

## Caveats, stated plainly

1. **Small sample.** 201 train rows, 18 positives, 71 parameters. Train 0.9229 vs test 0.7682 shows real
   overfitting; the test figure is the honest one, and it is still far from chance.
2. **Distribution shift.** Train base 0.090, test base 0.123 — the `010` rate itself changes with time, so
   some of the AUC may reflect base-rate drift rather than discrimination. **Needs a base-rate-matched
   control before this number is promoted.**
3. **Seven trees were chosen using the same rows as training.** The subset was selected by greedy removal on
   a set that overlaps train. That is a mild leak and the correct fix is subset selection *inside* the
   training fold.
4. **Ablations did not complete** (the run timed out during the ablation loop). So "reservoir alone" vs
   "7 trees alone" vs "both" is **not yet separated** — and that separation is what decides whether the
   reservoir is doing the work or the trees are.

## What this changes

- The question I had declared closed — "does a simple readout capture `010` behaviour on new rows" — has a
  provisional **yes**, at 0.7682 held-out.
- The earlier held-out failure (0.4874) was real but it was a test of *one frozen tree*, not of a *learned
  readout on a redundant subset with memory*. Those are different objects, and the difference is the whole
  result.
- "Characterised, not recruited" is no longer the right status. The correct status is **recruitable,
  pending three controls**: base-rate matching, in-fold subset selection, and the ablation split.

No progress on `CQ01Empty`, `Q01Gap`, or 3A — this is a signal about predicting a property of the centre
column, not a recurrence theorem. But it is the first thing in this line that did not dissolve on contact
with held-out data.
