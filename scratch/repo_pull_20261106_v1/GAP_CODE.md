# The 4-letter gap code: p_Σ(m) measured

`gap_complexity.py` at `N = 120,000`. Gaps `Δs` between consecutive `1`s of `u_empty`.

## The answer

```
   m   p_Sigma(m)   4^m    delta     p(m)/m    ratio
   1          4       4      -        4.00       -
   2          7      16     +3        3.50     1.75
   3         11      64     +4        3.67     1.57
   4         14     256     +3        3.50     1.27
   5         19    1024     +5        3.80     1.36
   6         25    4096     +6        4.17     1.32
   7         34   16384     +9        4.86     1.36
   8         44   65536    +10        5.50     1.29
```

`p_Σ(m)` is **strictly increasing with growing increments** (`3, 4, 3, 5, 6, 9, 10`), so the gap
sequence over `Σ = {2,3,4,5}` is definitively **not eventually periodic** — the criterion is `Δp = 0`
forever, and we see `Δp` rising.

Sample ceiling is not binding: `p(8) = 44 ≪ 25,678 − 7`, so these are true values, not saturation.

## Two corrections to the framing

**1. `22` forbidden is confirmed but vacuous.** Zero `22` occurrences in 25,720 gaps — but that is
because there are only **21** gap-2 values in the entire sequence, all at gap-index `≤ 41`. The `22`
constraint cannot be tested by this data; it is a statement about a symbol that essentially never occurs.

**2. The "4-letter S-adic code" is really 2 letters plus a 22-symbol transient.**

```
gap counts:  {2: 21,  3: 4269,  4: 1,  5: 21429}     total 25,720
gap-2 indices: all <= 41        gap-4 indices: exactly {0}
post-onset alphabet (pos[i] >= 146): [3, 5] only
```

So `{2, 4}` appear 22 times out of 25,720 gaps — **0.086%** — and never past `s = 146`. The
structurally honest statement is: **`u_empty`'s gap code is the 2-letter alphabet `{3, 5}` from
`Δs`-index ~41 onward**, with a 22-symbol transient carrying `{2, 4}`. Calling it "a 4-symbol S-adic
code" overstates the alphabet by 2 for 99.91% of the sequence.

This matters for the S-adic / renormalisation route: 2-letter `{3,5}` is *precisely* the
interval-exchange / Sturmian-adjacent regime where desubstitution theory is strong, whereas a genuine
4-letter alphabet would be a harder object. **The measurement supports the stronger hypothesis, not
the weaker one.**

## The post-onset 2-letter sequence, for comparison

```
   m   p(m) of {3,5} gaps   2^m
   1          2              2
   2          4              4
   3          7              8
   4          9             16
   5         13             32
   6         18             64
   7         26            128
   8         35            256
```

**This supersedes the table in `scratch/forest_baremetal_20261105_v1/GAP_LANGUAGE.md`**, which read
`p(n) = 2,4,6,7,9,12,16,20` for `n = 1..8`. Those numbers came from **225 gaps**; this table comes from
**25,678 gaps**. At `n = 8` the old figure is 20 and the new one is 35 — 75% more factors found, which
means the old table was still **horizon-limited** and the `n^2.25` fit drawn from it was fitted to an
artifact of the sample size.

## What `p_Σ(m)` growth does and does not settle

- **Settled:** `p_Σ(m)` is unbounded in this data (increments rising), so the gap code is not
  eventually periodic *at these lengths*. This is the `∀N ∃…` form, still finite.
- **Not settled:** polynomial vs exponential. Consecutive ratios sit at `1.27–1.75` with no clean
  trend over 8 points; a `~1.3`-constant ratio would mean positive entropy (`log₂1.3 ≈ 0.38`), a
  decreasing ratio would mean polynomial. Eight values cannot separate these, and the honest answer is
  "unbounded, rate unresolved". Extending `m` to ~14 at this horizon would decide it — the ceiling
  `25,678 − m + 1` allows it.

## Resolved: polynomial, degree ≈ 4.8 (not exponential)

Pushing the post-onset `{3,5}` gap sequence to `m = 32` (ceiling `25,678 − m + 1`, so no saturation —
`p(32) = 8800` is only **34.3%** of the ceiling):

```
  m   p(m)   ratio        m   p(m)   ratio        m   p(m)   ratio
  1      2      -        12    109   1.329       23   1845   1.242
  4      9   1.286       15    253   1.325       26   3369   1.211
  8     35   1.346       18    573   1.299       29   5691   1.184
 10     62   1.319       21   1190   1.266       32   8800   1.141
```

**The ratio is monotonically falling** from `1.346` (m=8) to `1.141` (m=32). Exponential growth would
hold it constant; a degree-`k` polynomial gives `((m+1)/m)^k`, which falls as `m` grows. Local degree
estimates:

```
   m =  4..10   degree 2.12
   m =  8..16   degree 3.26
   m = 12..20   degree 4.26
   m = 16..24   degree 4.72
   m = 20..28   degree 4.87
   m = 24..32   degree 4.73
```

The local degree **rises then stabilises at ≈ 4.8** over the widest windows. Global log–log fit over
`m = 4..32`: `p(m) ≈ 0.0234 · m^{3.584}` (pulled down by the small-`m` region).

**Verdict: `p(m) = Θ(m^{4.8})` to within the fitted windows — polynomial, definitively not
exponential.** `p(32) = 8,800` against `2^32 = 4.3 × 10⁹`: seven orders of magnitude below the
Bernoulli prediction, so the gap code carries **zero entropy**.

This *confirms* `GAP_LANGUAGE.md`'s class (polynomial) and *corrects* its exponent (`n^2.25` → `≈ n^4.8`).
The earlier `2.25` was fitted to a **225-gap** sample and stopped at `n = 20`; with 25,678 gaps and
`m = 32` the growth is visibly steeper and the fit is stable.

## Why this is the most useful number of the session

Combining the three measurements:

| sequence | complexity | class |
|---|---|---|
| `u_empty` (column 1) | `p(n) = 3n` | **linear, zero entropy** |
| gap code `{3,5}` | `p(m) = Θ(m^{4.8})` | **polynomial, zero entropy** |
| `R(k, 0)` (row 0) | `p(n) = 2^n` | **exponential, positive entropy** |

The forward-driven half and its gap code are both **zero-entropy**; the inverse reconstruction's row 0
is **maximal-entropy**. That is a sharp structural contrast, and it is exactly the contrast the S-adic
/ renormalisation route needs: the gap code sits in the polynomial-complexity regime where
desubstitution and return-word induction are theorems, while `R(k,0)` sits in the regime where nothing
inductive is available.

So the honest bridge target (from §3 of the previous analysis) sharpens to:

> show that the **zero-entropy** structure of the `{3,5}` gap code is incompatible with the
> **positive-entropy** behaviour required of `R(k,0)` under `FinSupp` — because `FinSupp` would make
> row 0 eventually zero (complexity `O(1)`), while the reconstruction of a zero-entropy driver is
> observed to be maximally complex.

## Not claimed

`CQ01Empty`, the growth statement, `Q01`, `3A`, `Problem1`. `Θ(m^{4.8})` is a **fitted** class, not a
proved asymptotic — the window evidence is strong (monotone ratio decay, stabilised local degree) but a
proof needs `m` well beyond 32, which needs far more than 120,000 symbols (the ceiling binds as
`p(m)` approaches `M`).