# Corrections to KNOWNTBIT_CONTROL.md

Review of commit `00a4bd0`. Six items accepted; three are outright errors in the committed report.
The numbers stand, the *interpretation* in several places must be narrowed, and one control is better
than I understood it to be.

## 1. ERROR — constant-score AUC is 0.5, not undefined

`auc()` awards half-credit to ties, and on the `c_t = 0` subset both classes are present (170 rows, 37
positives). A constant score therefore returns **exactly 0.5**.

Corrected row:

```
A0 | restricted to c_t = 0:  AUC = 0.5000 — constant score, no discrimination
```

Not "undefined". It would be undefined only if one class were absent, which is not the case. The table in
`KNOWNTBIT_CONTROL.md` is wrong on this row.

## 2. Overstated nulls — narrow three sentences

| committed wording | what the evidence supports |
|---|---|
| "no future information" | **no demonstrated positive future-pair discrimination by these fitted scores** |
| "memory contributes nothing" / "refuted by its own control" | **retained state did not improve measured performance of this configured model on this split** |
| "the faded-memory story is refuted" | **not supported by this experiment**; a linear centre-driven reservoir with this readout is one architecture among many |

None of these is an impossibility result. They are results about one pipeline and one split.

## 3. A3 is better than I described — and it explains itself

The reservoir update is linear: `s = Wm @ s + Bv * centre[t]`. Resetting **before** every update gives

```
s_t = B * c_t
```

So A3's 64 reservoir coordinates are **scaled copies of one current bit**. With a linear logistic readout,
A3 is functionally "seven trees + direct access to `c_t`", with redundant parameterisation.

That makes A3 a *good* control for a reason I did not state: its near-baseline performance is exactly what
you expect from a model exploiting the known bit. It is not evidence against memory in general — memory was
never present in that arm. My phrasing ("destroying retained state does not hurt") accidentally equated
"reset arm did fine" with "memory is useless", when the reset arm is simply a different model.

Also worth noting: this tests a **linear centre-driven** reservoir, not reservoirs generally.

## 4. ERROR — 0.7682 → 0.7287 is not a one-change comparison

The two scripts differ in three ways, not one:

| detail | `clone_probe.py` | `knownbit.py` |
|---|---|---|
| spatial feature offsets | −49 … +50 | −50 … +49 |
| optimizer iterations | 4000 | 1500 |
| learning rate | 0.05 | 0.08 |

The one-cell shift changes which physical cell each learned index reads, and the trees are fixed, so this
matters. **The drop cannot be attributed solely to the cone fix**, and the earlier 0.7682 is not
quantitatively decomposed by the rerun. What the rerun does support is the *within-run* A0–A4 comparison,
where every arm shares the same features, split, and optimizer.

## 5. ERROR — the debug rows were inside the cone; the real defect is different

Rows 5, 60, 120 with `W = 802` and radius ≤ 50 satisfy `t + |x| ≤ 170 < 802`, so **those measurements were
within the dependency-cone certificate.** My claim that they were under-protected is wrong. Late feature
rows lacked that certificate; the listed debug rows did not.

The genuine defect is in `sensitivity()`:

```python
g[k] += eps if g[k] < 0.5 else -eps      # 0 -> +0.5, 1 -> -0.5, i.e. both land near 0.5
```

This drives binary inputs to a **midpoint between values** — not a Boolean flip, and not necessarily a
valid Rule 30 perturbation. So the counts measure *response to an off-binary midpoint perturbation*. The
counts may be kept; the labels "Boolean flip", "local dimension 1–13", and "differently oriented slices"
must be withdrawn as descriptions of what was measured.

## 6. Subset-selection provenance still unresolved

`knownbit.py` hard-codes `seven = [194, 138, 0, 12, 55, 201, 300]`. The subset is **not** reselected inside
the training fold. So two claims remain separate, and only the first holds:

- ✓ the readout parameters were fitted only on training rows;
- ✗ the entire pipeline was selected without test information.

## Replacement conclusion

> On the corrected-cone experiment, the fitted composite did not outperform the known-current-bit baseline.
> Restricting evaluation to `c_t = 0` revealed no demonstrated positive future-pair discrimination, and
> resetting the reservoir did not reduce observed performance. The earlier claim of demonstrated future
> prediction is withdrawn. These findings concern the tested pipeline and split, not an impossibility result
> for the representation or for memory-based prediction.

## What the next pass must fix to make this a stable reference

1. Fixed feature alignment (one offset convention, declared).
2. Subset selection **inside** the training fold.
3. Fixed optimizer settings, declared, identical across arms.
4. **Saved prediction vectors**, so future comparisons are against a stored artifact rather than a
   re-run with several changed mechanisms.
5. `sensitivity()` fixed to perform genuine Boolean flips, or renamed to describe midpoint probing.

Only after that does a creative change have something attributable to be measured against.
