# grok_400_trees as a tool — measured, not labelled

Retracting `FOREST_IS_FOREIGN.md`'s reasoning. Provenance does not disqualify the ensemble: a 400-tree model
is a piecewise-constant function on a finite partition, and that is a mathematical object regardless of what
it was fitted to. The question is its **structure on our inputs**, which is measurable.
Probe: `forest_as_tool.py`. Rule 30, single black seed, 301 rows, features = 100-cell window at offsets
−49…+50, all 400 trees evaluated.

## Measured

```
loaded 400 trees
301 rows x 400 trees evaluated in 0.1s
R4 output values:            distinct=6364   min=0.012153   max=2.987723
R4 ensemble mean:            distinct=301    min=1.091236   max=1.761067
R1 distinct output VECTORS:  301 of 301 rows   => INJECTIVE on these rows
R1 trees individually injective on rows:      0/400
R2 distinct leaves per tree: mean=66.5  min=16  max=136
R3 mean sequence eventual period (cap 60): None
R3 first repeated mean value:  none within range
```

## What that says

1. **The ensemble is injective on this sample.** All 301 rows receive distinct 400-vectors. The tool is
   **not** degenerate — it does not collapse Rule 30 input. My earlier "the readout is not a function of
   Rule 30" was wrong; the 400-vector is an injective encoding of the row.

2. **No individual tree resolves rows.** 0/400 trees are injective, and each collapses 301 rows into
   16–136 leaves (mean 66.5). The information is entirely **distributed** across the ensemble; there is no
   informative single coordinate.

3. **The mean readout is aperiodic and never repeats** over 301 rows, consistent with the row sequence
   itself being aperiodic.

## The correct characterisation

The forest is an **injective but structure-blind hash**: it preserves row identity without respecting Rule 30
semantics. Its thresholds sit where an unrelated fitting procedure put them, so the partition slices the
input space without reference to `Occurs010`.

Consequences, stated as tool properties rather than provenance complaints:

- As a **fingerprint / injectivity test** it is usable and faithful on this sample.
- As a **fixed feature map**, it cannot decide `010` status: injectivity means each leaf-tuple contains one
  row, so "same leaf-tuple ⇒ same status" is vacuous rather than informative. Any 010-relevant readout would
  have to be **learned on top**, which the earlier `0.0818` vs `0.0840` comparison was implicitly measuring —
  and that comparison is a real result about a real map, not an artifact of the FFT/EEG origin.
- Because it is injective, its *partition* is strictly finer than the 010 partition here, so coarsening it
  can only lose information. Refining further (more trees) cannot help either — it is already separating.

## What still does not follow

Nothing here advances `CQ01Empty`, `Q01Gap`, or 3A. An injective encoder of Rule 30 rows is not an argument
about Rule 30: injectivity is a property of the *encoder*, and every row already carries its own content.
To extract a recurrence statement one would need the encoder's partition to be provably aligned with the
`010` predicate — a claim about the fitting procedure, which is not available and is not implied by
injectivity.

## Honest summary

- **Retracted:** "the forest is not a function of Rule 30", and "EC-READOUT-NOT-LEVER blocks transfer".
- **Established:** the ensemble is injective on 301 Rule 30 rows; individual trees are lossy (≈66 leaves);
  the mean readout is aperiodic.
- **Unchanged:** no progress on the three targets. The tool is characterised, not recruited.
