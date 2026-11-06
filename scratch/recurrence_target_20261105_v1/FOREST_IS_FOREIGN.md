# grok_400_trees.py is NOT a Rule 30 object — the forest line was measuring a foreign model

Direct inspection and execution of `scratch/throw_the_forest_20261105_v1/grok_400_trees.py`.

## What the file actually is

Its own header:

```python
# EEG Competition Challenge 1 - ALL 400 TREES for Grok
# Generated from competition_winning_ensemble.pkl
# Model 1: RandomForestRegressor - 200 trees
# Model 2: ExtraTreesRegressor - 200 trees
# WARNING: This file will be ~120 MB
```

And its body is 400 hand-flattened regression trees, each a nested `if features[j] <= c` cascade over
~100 features, every leaf returning a **float** (e.g. `return 1.410156`).

**These are EEG regression trees.** They were fitted to electroencephalogram features for a Kaggle-style
competition. They have no relationship of any kind to Rule 30.

## What the surrounding work did

`feed_rule30_to_forest.py` builds Rule 30 rows and feeds them in as feature vectors; `watch_implications.py`
collects statistics on the float outputs. From `feed_out.txt`:

```
model grok_400_trees.py  400 trees  imported
rule30: 401 rows, half-width 400
W2 distinct outputs over 300 steps: 300
W3 first repeat: none in 300 steps
```

Outputs cluster around `+1.4 … +1.6` — the model's EEG regression range — and are distinct at every step,
because a 400-tree regressor evaluated on wildly out-of-distribution inputs produces a continuously varying
real number. That is the expected behaviour of an unrelated model, not a signal.

## Consequences for every previously reported forest statistic

| reported finding | what it actually measures |
|---|---|
| "90.6 % of trees change leaf per row" | an EEG regressor traversing leaves under OOD input — expected, since each Rule 30 row is a different point |
| "0.0818 < 0.0840, does not separate real `010`-returns from coin returns" | the correlation of a foreign function's float output with a Rule 30 statistic. **No separation is expected and none is informative** |
| "arrangement-sensitive, 90.3 % leaf turnover" | sensitivity of an EEG model's partition to input arrangement — nothing about Rule 30 |
| `EC-READOUT-NOT-LEVER` "blocks transfer" | there is nothing to transfer. The composition is (EEG regressor) ∘ (Rule 30 input), which is not a function of Rule 30's structure |

Crucially, `RULE30_INTO_FOREST.md` already states: *"Date: 2026-11-05. Nothing here bears on `CQ01Empty`."*
That disclaimer was correct. The error was carrying "the forest is a lens, not a lever" forward as a
**mathematical** finding about tree methods, when it is a finding about a **mis-specified instrument**.

## Why this matters more than the individual numbers

This is the session's recurring failure in its purest form: a null result was read as a structural barrier.
But here the null is not subtle. Feeding Rule 30 into an EEG model and finding no separation is exactly as
informative as feeding it into a weather model. The readout cannot be evidence about Rule 30 because the
readout is not a function of Rule 30.

The prior conclusion — "varying formulations over the forest keeps returning to the same wall" — is
therefore **not evidence that the wall is real.** It is evidence that the instrument is unconnected. My own
earlier framing ("the tree encodes `d(even) = true` and the recursion") was wrong: it encodes EEG features.

## What this does and does not change

- **Does not** produce any progress on `CQ01Empty`, `Q01Gap`, or 3A.
- **Does not** resurrect the forest as a proof route — it removes it entirely as a route.
- **Does** retract "the forest is a lens, not a lever" as a claim about Rule 30. It is neither; it is
  unrelated.
- **Does** strengthen the information-deficit statement by removing one purported source of information.
  The remaining constraint stands on its own compiled basis: `not_universal_rigidity_recurrence` shows the
  skeleton is insufficient, and that was never a forest result.

## If a genuine tree instrument is wanted

It would have to be built **from Rule 30 data** — e.g. decision trees over free-bit prefixes with the
`T_W`-membership predicate as label. That is precisely the `T_W` construction already analysed, whose
frontier footprint was measured as unbounded. A foreign regressor cannot substitute for it, and this
attempt should not be repeated with another foreign model.
