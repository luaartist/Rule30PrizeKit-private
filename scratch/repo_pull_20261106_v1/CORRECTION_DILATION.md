# Correction: `p_u(n) = 3n` is WRONG — the dilation argument wins

`dilation_test.py`, `N = 120,000`.

## The refutation, in one table

```
    n    p_u(n)      3n     verdict
    8        19        24    ok
   14        39        42    ok
   20        58        60    ok
   30       113        90    3n too low
   40       208       120    1.7x
   60       628       180    3.5x
   80      1936       240    8.1x
  100      5445       300   18.2x
  120     13304       360   37.0x
  140     28145       420   67.0x
  160     50112       480  104.4x
  161     51303       483  106.2x
```

**`p_u(161) = 51,303`, not 483.** Your dilation inequality `p_u(5m+1) ≥ p_{3,5}(m)` holds with enormous
slack: `51,303 ≥ 8,800` at `m = 32`, and `p_u(161) ≥ 3·p_{3,5}(32) = 26,400` also holds.

## Why I got it wrong, and the irony

The `3n` fit came from `n ≤ 25` at `N = 4000`. Your diagnosis is exact: mean post-onset gap is
`ḡ = (4269·3 + 21429·5)/25,698 = 4.668`, so a window of `n = 14` spans only `⌊14/4.668⌋ = 3` gaps —
I was reading `p_{3,5}(1..3) = 2, 4, 7` through a binary lens and calling it linear.

And the irony is sharp: **in the same message where I corrected `n^2.25 → n^4.8` for the gap code, I
asserted `3n` for `p_u` — the identical horizon-limited fit error I was criticising.** Even the
`N=4000` measurement of `p(20) = 57` vs `58` at `N=120,000` shows `n=20` was already marginally
clipped.

## What the real curve looks like

```
  n   p_u(n)   ratio per +10   p_u(2n)/p_u(n)   % of ceiling
 20       58                     3.586            0.0
 40      208       1.841         9.308            0.2
 60      628       1.740        21.185            0.5
 80     1936       1.757        25.884            1.6
100     5445       1.642        17.091            4.5
120    13304       1.540         8.480           11.1
140    28145       1.429         4.205           23.5
160    50112       1.301         2.384           41.8
180    73682       1.186         1.624           61.5
200    93062       1.106         1.285           77.7

local log-log exponent: 2.15 (n=20-60), 4.24 (60-100), 4.89 (100-140), 3.36 (140-200)
```

**The class is undetermined at this `N`.** The local exponent *rises* to 4.89 and then *falls* — and the
fall coincides exactly with the ceiling binding (23.5% → 41.8% → 61.5% → 77.7%). Up to `n = 120` (11%
of ceiling) the per-step growth factor decays smoothly `1.088 → 1.044`, i.e. **subexponential but far
above any fixed low-degree polynomial**. Separating `n^a` from `exp(c√n)` from `λ^n` needs `N` orders
of magnitude larger than 120,000.

## Your saturation critique of `m^4.8` — confirmed

```
   m    p_full   p_half    ratio    hapax   distinct
   4         9        9    1.00        2         9
   8        35       35    1.00        6        35
  16       335      310    1.08       49       335
  24      2270     1811    1.25      598      2270
  32      8800     5743    1.53     4457      8800
```

At `m = 32`, **4,457 of 8,800 distinct words occur exactly once (50.6% hapax)**, and doubling the sample
moves the count by 1.53×. Both diagnostics say `m = 32` is **horizon-limited**, so `Θ(m^4.8)` is an
artifact of a biased `{3,5}` sample with `p₃ = 1661/10^4 ≈ 1/6` — exactly your argument that each
`k`-weight class saturates at a different `m` and manufactures a fake polynomial slope.

**So `Θ(m^4.8)` is withdrawn.** It replaces one horizon-limited fit (`n^2.25`) with another.

## The corrected structural picture

| sequence | status |
|---|---|
| `u_empty` column 1 | **growth class undetermined**; `3n` refuted (104× short at n=160) |
| gap code `{3,5}` | **growth class undetermined**; `m^4.8` withdrawn (hapax 50.6%) |
| `R(k,0)` row 0 | `p(n) = 2^n` to n=12 — but ceiling-bound at n≈16 |

## Level-2 desubstitution: the answer

`r_j` = number of `5`s between the `j`-th and `(j+1)`-th `3` in the post-onset `{3,5}` sequence.
`4,269` threes → **4,268** level-2 gaps.

```
alphabet of r_j: {0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
                  15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 31, 33}
```

**`r = 2` is absent** — the only missing value below 23. So `3553` in gap space never occurs across
4,268 samples, while under the Markov model (`5→3` with `q = 0.2`) you would expect
`4268 × 0.8² × 0.2 ≈ 546` occurrences. **That is a genuine second-order forbidden pattern**, not
sampling.

```
counts (abridged): 3: 2581   5: 466   9: 230   7: 213   10: 162   11: 103
                    4: 85     1: 62    8: 62    13: 72   12: 46    6: 48
                    0: 1
```

`r = 3` dominates at **60.5%** (2581/4268) — the typical level-2 "letter" is `35553` in gap space.

## Where the single `(3,3)` sits

```
'33' pairs at post-onset gap index: [(1, 3, 3)]     <- gap indices 1 and 2
r_j = 0 occurs at: [0]                              <- the FIRST level-2 gap
i.e. position 0 / 4268  = 3.9e-05 of the sequence
```

**The only `33` is `r_0`, the very first level-2 symbol** — the second and third post-onset gaps
(`151 → 154 → 157`). So the level-2 sequence begins `0, 3, 3, 3, ...` and `33` never recurs.

## Why this is worth noting even though the complexity fits failed

- **The Level-1 → Level-2 reduction is exact and unsaturated**: `r_j` has only 4,268 samples but
  `r = 2` absent is not a horizon artifact (expected 546, observed 0).
- **`no 33` at Level 1 becomes `r_0` alone at Level 2** — the forbidden symbol appears once, at
  position 0, then never again. That is a *transient*, not a constraint, and it explains why a naive
  "keep desubstituting" would mis-fire at the second level.
- **The `r`-distribution is strongly structured** (`3` at 60%, `5` and `9` and `7` following, `2`
  absent), which is a real combinatorics problem independent of the failed exponents.

## Honest status

`CQ01Empty`, growth statement, `Q01`, `3A`, `Problem1`: **not claimed**.

Two complexity exponentiations withdrawn in this session (`n^2.25`, `m^4.8`), one linear claim refuted
(`p_u = 3n`). The one thing this pass adds that is *not* horizon-limited is the Level-2 alphabet fact
`r = 2` forbidden, which is testable against any proposed S-adic decomposition independent of
complexity asymptotics.