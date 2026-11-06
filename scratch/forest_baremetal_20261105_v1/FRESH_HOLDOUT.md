# Test 6 — fresh block beyond row 800: A4's edge does not transfer, and the alpha probe is degenerate

`holdout.py` → `holdout_predictions.json`. 653 scored rows (VAL, DEV, FRESH), every readout fitted
on `TRAIN [0,200]` only, one optimizer (1200 full-batch iterations, lr 0.08) shared by every arm.

```
LEDGER  T=1300  W=1360 (cone guard W >= T+r = 1350)  reservoir D=64 pole=33/40
        train=201 rows (18 pos)

  VAL  [300,500]   n=201  pos= 25  c_t=0:104  (used in development)
  DEV  [650,800]   n=151  pos= 18  c_t=0: 82  (previously exposed)
  FRESH[900,1200]  n=301  pos= 38  c_t=0:157  (NEVER READ before)
```

**Why `FRESH` is genuinely fresh, stated narrowly.** Every other runner in this directory stops at
`t = 800`: `knownbit/reference/oracle/a4_coeffs` use `T=802` and evaluate `<= 800`;
`toolbox` evaluates `<= 800`; `baremetal/res_forest` use `T=400`. So the split of claims is

- "not evaluated by any runner in this directory" — **true** for `[900,1200]`
- "never previously exposed during development" — **true** for `[900,1200]`, and **false** for
  `[650,800]`, which `knownbit.py` covered as part of `[500,800]`.

The cone certificate grows with the horizon: `W = 1360 >= T + r = 1350`, so the radius-50 window
never touches the boundary of the lattice for any evaluated row.

## 1. The arms

| arm | VAL AUC | VAL \| c=0 | DEV AUC | DEV \| c=0 | FRESH AUC | FRESH \| c=0 | p |
|---|---:|---:|---:|---:|---:|---:|---:|
| A0 known bit | 0.7756 | 0.5000 | 0.7594 | 0.5000 | **0.7738** | 0.5000 | 1.0000 |
| A1 7 trees (frozen) | 0.5341 | 0.5195 | 0.5418 | 0.5243 | 0.5221 | 0.5290 | 0.5867 |
| A1L 7 trees (legacy) | 0.5698 | 0.5641 | 0.4691 | 0.4705 | 0.5578 | 0.5641 | 0.2349 |
| A2 res + 7 trees | 0.7798 | 0.5296 | 0.7197 | 0.4514 | 0.7642 | 0.5223 | 0.6842 |
| A3 A2 + reset | 0.7823 | 0.5175 | 0.7644 | 0.5217 | 0.7820 | 0.5345 | 0.5067 |
| A4 res only | **0.7825** | 0.5154 | 0.6959 | 0.3681 | **0.7723** | **0.4967** | 0.9505 |

The one number that matters: on the block no runner here had read, **A4 (0.7723) sits *below* the
known bit (0.7738)**, and its conditional score is **0.4967 with p = 0.95** — indistinguishable from
chance and on the wrong side of it. The `+0.0069` VAL increment that motivated the whole A4
decomposition does not survive: on fresh rows it is `-0.0015`.

The `DEV` column shows why one block cannot settle this: A4 goes `0.5154 -> 0.3681 -> 0.4967`
across three blocks of the same process. That is the variance of a chance-level statistic, not a
signal that changed strength, and it is visible only because the same frozen candidate was scored
on three disjoint blocks.

Nothing is significant. Across the 6 arms x 3 blocks the smallest permutation p is 0.0870 (A4 on
DEV, a block that was already exposed); the smallest value anywhere, 0.0385, belongs to P1 below —
it is *below* chance, on an exposed block, and does not replicate.

## 2. The AUC decomposition, checked exactly instead of assumed

`AUC = q + (1-q)*AUC_{c_t=0}` holds **only when every `c_t = 0` row outranks every `c_t = 1` row**,
i.e. when the score is a monotone function of the known bit. Measured on the stored artifact:

| arm | AUC | AUC \| c=0 | q+(1-q)cond | separation holds |
|---|---:|---:|---:|---|
| A0 known bit | 0.775568 | 0.500000 | 0.775568 | **yes** |
| A4 res only | 0.782500 | 0.515443 | 0.782500 | **yes** |
| A2 res + 7 | 0.779773 | 0.529620 | 0.788864 | no |
| A3 A2+reset | 0.782273 | 0.517468 | 0.783409 | no |
| A1 7 trees | 0.534091 | 0.519494 | 0.784318 | no |

So for A0 and A4 the identity is exact to `1e-9`, confirming the Wolfram reconstruction of 0.7825.
For A1/A2/A3 it fails, by up to 0.009 — which is itself the informative part: **those scores are not
known-bit proxies**, and their full-set AUC cannot be read off from `q` and the conditional value.
The `sep` column is therefore a diagnostic for *which regime a score is in*, not a formality.

Note the converse case: the controls have `AUC = 1.0` with `sep = False` (the 4-cell oracle, the
exact ANF score, the quadratic lift). Perfect discrimination with **no** known-bit separation is
exactly what a genuine predictor looks like. A4 has the opposite profile: known-bit separation,
no conditional discrimination.

## 3. Positive controls — the fresh block is valid, and the information is there

| control | VAL | DEV | FRESH |
|---|---:|---:|---:|
| C1 4-cell oracle `0100/1001` | 1.0000 | 1.0000 | **1.0000** |
| C2 exact cubic ANF score | 1.0000 | 1.0000 | **1.0000** |
| C3 quadratic lift on 4 cells, **fitted on TRAIN** | 1.0000 | 1.0000 | **1.0000** |
| C4 linear readout on all 100 cells | 0.5518 | 0.6332 | 0.6203 (cond 0.4708) |

Three consequences, in order of strength:

1. **Alignment and labelling are correct at row 1200**, not just near the development rows. The
   oracle was verified over `[0,800]`; it is now verified at 1.0 on `[900,1200]` as well. The null
   in §1 is a real null, not a mislabelled block.
2. **A learner fitted only on `[0,200]` transfers perfectly to `[900,1200]`.** C3 is a logistic
   readout on the 11-feature quadratic monomial lift of four cells; it scores 1.0 conditionally on
   rows it has never seen, 700 rows later. The target is learnable *and* stationary at this offset —
   it is the readout class of A1-A4, not the problem, that fails.
3. **Linear access to the whole spatial row does not help** (C4: 0.4708 conditional). The barrier is
   linearity, not locality or missing information.

## 4. The alpha probe, done literally and done properly

The requested probe was "refit with `alpha_j = 0` for `j >= 1` and see whether the conditional AUC
moves at all". **It cannot move, and that is a derivation, not an experiment.**

`z_t = b + sum_j alpha_j c_{t-j}` with `alpha_j = w^T W^j B`. Setting `alpha_j = 0` for every
`j >= 1` leaves `z_t = b + alpha_0 c_t`, which takes the **same value on every row with `c_t = 0`**.
A constant score on the conditional subset gives AUC exactly `0.5`, always.

The constraint is satisfiable, so this is not a vacuous restriction — it is a vacuous *test*:

```
constrained witness w*: ||w*||=1, alpha_0=+3.854416,
                       max|alpha_j| for 1 <= j <= 63 = 1.55e-10,
                       rank{W^j B, 1<=j<=63} = 38 of 64
max |w*^T s_t - alpha_0 c_t| over all blocks = 4.66e-10
```

A pure-current readout exists to machine precision, and it *is* the known bit. The empirical
confirmation is P0 (logistic on `c_t` alone): conditional AUC **0.5000** on all three blocks, with
full-set AUC identical to A0 at every printed digit.

The informative substitutes, run instead:

| probe | VAL \| c=0 | DEV \| c=0 | FRESH \| c=0 | FRESH p |
|---|---:|---:|---:|---:|
| P0 current `c_t` only | 0.5000 | 0.5000 | 0.5000 | 1.0000 |
| P1 history `s_{t-1}` (free coefficients, no `c_t`) | 0.5570 | 0.3403 | 0.5228 | 0.6727 |
| P3 free taps `c_t..c_{t-15}` | 0.4552 | 0.3707 | 0.5336 | 0.5337 |
| P4 free taps `c_{t-1}..c_{t-15}` | 0.4542 | 0.3516 | 0.5287 | 0.6007 |
| P2 = A4 `s_t` | 0.5154 | 0.3681 | 0.4967 | 0.9505 |

**History carries no transferable future-pair information under a *free* linear readout either.**
P1 gives 0.5570, then 0.3403, then 0.5228 — the sign flips between blocks. If history held even a
weak fixed relation to `c_{t+1}, c_{t+2}`, a 64-parameter readout on `s_{t-1}` trained for 1200
iterations would not reverse direction twice. P4 removes `c_t` entirely and behaves the same way.
So the 38.5% weight share A4 puts on history is used for something other than the future-pair
question — the dissociation in `A4_DECOMPOSED.md` survives, now on a block that was never read.

Caveat kept explicit: the null is for *linear* readouts of a *linear* reservoir driven by `c_t`.
A nonlinear readout of the same state, or a reservoir driven by the spatial row, is a different
information condition and is not tested here.

## 5. What the exponential decay bound is and is not (Path A, stated precisely)

`|alpha_j| <= ||w|| * ||B|| * rho(W)^j` follows immediately from `alpha_j = w^T W^j B` and
`||W^j|| <= rho(W)^j`, with measured `||w|| = 1.092363`, `||B|| = 7.194027`, `rho = 0.825`:

| j | actual \|alpha_j\| | bound |
|---:|---:|---:|
| 0 | 6.314029 | 7.858490 |
| 1 | 0.156590 | 6.483254 |
| 4 | 0.734162 | 3.640448 |
| 8 | 0.109980 | 1.686439 |
| 12 | 0.004347 | 0.781244 |
| 15 | 0.007668 | 0.438680 |

The bound is valid and loose; it certifies that a **linear readout of this reservoir** cannot depend
on inputs more than `log(1e-3/(||w||||B||))/log(0.825) = 47` steps back to within `1e-3`.

What it does **not** do: say anything about the memory of Rule 30's center column. `W` is a
reservoir we chose, with `rho = 33/40` borrowed from the pole; the decay is a property of that
choice. Reading it as "Rule 30 has finitary memory" would be exactly the substitution of
architecture for dynamics this line of work has been trying to avoid. Path A, done this way,
delivers a bound on an instrument, not on the object.

## 6. Verdict, in the narrowest wording the data supports

- On a block no runner here had read, **no arm outperforms the known-current-bit baseline**, and
  A4 is 0.0015 *below* it.
- **No arm shows conditional future-pair discrimination that transfers**: FRESH conditional AUCs run
  0.4967-0.5641 with permutation p >= 0.2349 (A4: 0.4967, p = 0.9505).
- The fresh block is **validated by three positive controls at AUC 1.0**, one of which is a small
  learner fitted on `[0,200]` only.
- The `alpha_j = 0` probe is **degenerate by construction**; the history-only probes with free
  coefficients show no stable signal.

That is a null on this pipeline, on a validated fresh block, with the mechanism located in
`ORACLE.md`: the label needs at least one **pairwise interaction** (an affine readout is provably
insufficient — the reason 100 raw cells give 0.4708), and a quadratic readout recovers it exactly.
Every arm here applied a linear readout to features that do not contain the needed product.

**Not established**: infinitely many returns, `3A`, `CQ01Empty`, or anything about the aperiodicity
of the center column. A null on one architecture family is not a theorem about Rule 30.


