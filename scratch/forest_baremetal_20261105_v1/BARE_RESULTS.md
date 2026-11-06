# Bare-metal connection attempt — every mode, and how each fails

`baremetal.py`. 401 Rule 30 rows (single black seed, half-width 200), 400 trees, features = 100-cell window
at offsets −49…+50. Centre has 208 ones, 36 `010` triples. Every mode run bare, no plausibility filter.

## The failure surface

| mode | verdict | measurement |
|---|---|---|
| M1 mean → periodicity | `NO_PERIOD` | eventual period of ensemble mean = None (cap 80) |
| M2 400-vector → periodicity | **`NEUTRAL_RECODING`** | injective = **True**; vec-period = None |
| M3 collision → certificate | `NO_CERT` | 0 colliding vectors in 401 rows |
| M4 `010` vs mean | `NO_DISCRIMINATION` | AUC = 0.586 |
| M5 `010` vs best single tree | `DISCRIMINATES` | AUC = 0.6616 @ tree 194 |
| M6 per-tree injectivity | `LOSSY` | 0/400 trees injective |
| M7 centre vs readout | `NO_LINK` | agreement 203/401 = 0.506 (chance 0.5) |
| M8 Q01Gap input | `UNTESTABLE` | `u empty` has no local def; `Rule30GateTrap` absent |
| M9 3A driver | `UNTESTABLE` | no local `Psi`/`zrow`/`recon` route from a readout |
| M10 readout rank → pigeonhole | `NO_COLLISION` | 401 distinct ranks / 401 rows |

## The one structural finding: M2 is NEUTRAL, not blocked

The 400-vector is **injective** on this sample. Therefore:

> any periodicity theorem about the vector sequence **is** a periodicity theorem about the rows.

The recoding neither helps nor hurts. It is a bijection on the observed sample. This is the correct
statement of the forest's status and it replaces both earlier framings ("lens not lever" was a provenance
judgement; "not a function of Rule 30" was false). Neutral recoding is a real classification: it means the
forest cannot be the obstruction, and it cannot be the instrument either.

## Error mining: M5 is almost certainly selection bias

M5 reports AUC 0.6616 at tree 194. That looks like signal and is very unlikely to be.

Under the null, the standard error of an AUC estimate with `n₁ = 36` positives and `n₂ = 365` negatives is

```
SE ≈ sqrt((n₁+n₂+1) / (12·n₁·n₂)) = sqrt(402 / 157680) ≈ 0.0505
```

The maximum of **400** independent null draws sits near `0.5 + 3.0·SE ≈ 0.652`. Observed `0.6616 ≈ 3.2·SE`.

**The max-over-400-trees AUC is what pure noise produces.** Selecting the best of 400 candidates guarantees
a value near 3 SE above the mean; reporting it without the multiplicity correction is the error. M5 should
therefore be read as `NO_DISCRIMINATION` once the selection is accounted for — and notice that M4, the
*unselected* aggregate, gives 0.586, consistent with chance.

This is the mode-harness doing its job: it surfaced a candidate result and the multiplicity arithmetic
killed it before it became a finding.

## Where each framework actually breaks

- **CQ01Empty** — breaks at M8/M9: the objects (`u empty`, `Psi`, `zrow`, `recon`) have no local definition
  reachable from the forest, and the forest's readout cannot address support at all. Support is a property
  of the reconstructed left row; the readout is a real number per row. There is no bridge, and M2 shows the
  forest would be neutral even if there were one.
- **Q01Gap** — breaks at M8: requires `Rule30GateTrap`, absent from the tree and from `lakefile.toml`. Not a
  forest failure; an unavailable-input failure.
- **3A** — breaks at M9: needs the driver at reconstruction time 1 by depth. The forest reads spatial rows at
  one time. Wrong axis *and* wrong object, and no `recon` link exists locally.

## Net

- The forest is classified **NEUTRAL_RECODING** — injective on sample, lossy per tree, no link to the centre.
- No certificate mode produced anything (M3, M10 both empty).
- The only apparent signal (M5) is a multiplicity artifact.
- Two of three frameworks are `UNTESTABLE` here, and that is an input-availability fact, not a result about
  the frameworks.
