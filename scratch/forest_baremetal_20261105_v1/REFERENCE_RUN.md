# Reference run — stable, attributed, reproducible

`reference.py` → `reference_predictions.json`. All five fixes implemented. **Test `[650,800]` untouched**
(only train `[0,200]` and validation `[300,500]` were evaluated).

```
in-fold selected trees: [122, 303, 289, 352, 48, 73, 157]

A0 known-bit       VAL=0.7756  VAL|c_t=0=0.5000   (constant -> exactly 0.5, not undefined)
A1 7 trees         VAL=0.5341  VAL|c_t=0=0.5195   (n=104)
A2 res+7           VAL=0.7798  VAL|c_t=0=0.5296   (n=104)
A3 A2+reset        VAL=0.7823  VAL|c_t=0=0.5175   (n=104)
A4 res only        VAL=0.7825  VAL|c_t=0=0.5154   (n=104)
```

## What the reference establishes

**1. Everything on the full validation set is the known bit.** A0 = 0.7756 with no learning at all.
Every composite arm lands ~~within 0.005 of it~~ **above it — corrected: A2 0.7798, A3 0.7823,
A4 0.7825 exceed A0, A4 by 0.0069, so "within 0.005" was false.** Nothing here is a *reliable*
improvement over the trivial rule: in `FRESH_HOLDOUT.md` A4 falls to 0.7723 against A0's 0.7738 on a
block no runner in this directory had read.

**2. Conditional on `c_t = 0`, every arm is chance** — 0.5195 / 0.5296 / 0.5175 / 0.5154. No demonstrated
positive future-pair discrimination by any configuration tested.

**3. The trees add nothing.** A4 (reservoir only, **no trees at all**) scores 0.7825 — the *highest* of any
arm, above A2 (res + 7 trees) at 0.7798. ~~With equal evidence the seven trees contribute zero.~~
**Corrected: a 0.0027 difference is not a zero, and the ordering does not replicate — on the fresh
block A3 (0.7820) beats A4 (0.7723).** What is supported is that no contribution from this subset
has been demonstrated.

**4. Memory does not help this pipeline.** A3 (reset every step) scores 0.7823 vs A2's 0.7798. Consistent
with §3 of the review: A3 is `s_t = B·c_t`, a redundantly parameterised known-bit readout, so it should sit
at baseline — and it does.

**5. The in-fold selection produced a completely different subset.** `[122, 303, 289, 352, 48, 73, 157]`
versus the previously hard-coded `[194, 138, 0, 12, 55, 201, 300]`. The old set cannot have come from
in-fold selection on this fold. Documented, and the whole-pipeline independence claim stays **unverified**
rather than false — which is what §6 of the review asked for.

## Corrections from the review, applied

| item | correction |
|---|---|
| Poincaré | needs **finite measure**, not finitely many states — irrational rotation is infinite-state. This branch already has finitely many sampled states. What is missing for the driver is a justified **faithfulness connection**, not finiteness. And no invariant-measure or particular-orbit recurrence argument is established here; I will not generalise that to "every recurrence theorem must import our premise" |
| A3 | **is** evidence in the memory comparison — it deliberately removes memory, so A2 vs A3 is evidence about whether retained state helped *this* pipeline. What it cannot show is that memory is generally useless or that the effect is exactly zero. Wording kept: "retained state did not improve measured performance on this split" |
| A3 optimisation | 64 copies of `c_t` and one `c_t` feature span the same linear score family, but gradient descent need not follow the same path. Equal lr/iters are controls, **not** guarantees of equal optimisation difficulty. Diagnostics still outstanding |
| provenance | hard-coded IDs show only that the old script did no in-fold selection; they do not prove the earlier selection used test data. Labelled **unverified** |
| midpoint probe | increments are `+0.5` and `−0.5`; the **resulting inputs are 0.5 in both cases**. Named diagnostic retained; Boolean flips to be added separately |

## Status of the claim

> On the corrected-cone experiment with in-fold selection and a saved reference, **no arm outperformed the
> known-current-bit baseline**, no arm showed future-pair discrimination conditional on `c_t = 0`, and the
> seven-tree subset contributed nothing beyond the reservoir, which itself contributed nothing beyond `c_t`.

The withdrawn future-prediction claim is **not** rescued by this pass. What the pass provides is a stable
artifact — `reference_predictions.json` with row indices, labels, `c_t`, all five scores, the selected tree
IDs, config, and seed — so the next creative change is measured against a stored file rather than against
several simultaneously altered mechanisms.

## Still outstanding (not fixed here)

- Training-loss / gradient diagnostics alongside predictions, per the optimisation caveat.
- Dependence-aware uncertainty (block resampling) — `holdout.py` uses a permutation screen and says so;
  labels overlap, so neither is exact inference.

## Addendum — the two code defects, fixed in this file

- `auc()` returned `0.5` when a class was absent, which hid an invalid evaluation. It now returns
  **`None`** and the printers render `n/a`. A constant score with both classes present still gives
  exactly 0.5, which is the legitimate A0-conditional case.
- The docstring claimed a Boolean-flip sensitivity that did not exist here. It now does:
  **`sensitivity_flip`** complements each cell (`0 <-> 1`), and the old probe survives as
  **`sensitivity_midpoint`** (0 -> +.5 and 1 -> -.5, i.e. both land on 0.5; not a flip).

Re-running after those changes reproduced every arm digit-for-digit and left `reference_predictions.json`
unchanged in `val`, `config` and `selected_trees`; the only addition is a top-level `sensitivity`
block with 9 cases, e.g.

```
tree122 row  5: boolean flip moves  14/100 [1, 4, 6, 7, 11, 18, 22, 29]  | midpoint moves 13/100
tree303 row 60: boolean flip moves   5/100 [5, 14, 42, 70, 77]           | midpoint moves  4/100
```

The two probes differ, and neither measures Rule 30: a flip moves a tree only if that cell sits on
its decision path.

