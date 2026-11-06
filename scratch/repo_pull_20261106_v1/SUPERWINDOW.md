# p-shifts complete the span: 34-bit super-window exact, and all of k = 29..38 clear

`scan_qp2.wl` (section 1), `sec2.wl` (section 2). Wolfram Engine only.

## 1. The 34-bit super-window absorption table: **exact, all 34 offsets**

`s ≥ 170`, `q_s·u_{s+d}` for every `d ∈ [-15, 18]`:

```
d        -15 -14 -13 -12 -11 -10  -9  -8  -7  -6  -5  -4  -3  -2  -1   0
mism     0   0   0   0   0   0   0   0   0   0   0   0   0   0   0   0
d          1   2   3   4   5   6   7   8   9  10  11  12  13  14  15  16  17  18
mism       0   0   0   0   0   0   0   0   0   0   0   0   0   0   0   0   0   0

TOTAL mismatches across all 34 offsets: 0
```

Your `no-3553` super-window claim is **exact**. The reasoning checks out on the data:

- `d ∈ {-5, 0, 3, 8}` → `q_s` (14-bit pinned window, gaps `5-3-5`)
- `d ∈ {11, 16}` → `p_s` (`353` island forces `3535`)
- `d ∈ {13, 18}` → `q_s ⊕ p_s` (`no 3553` forces `355` to become `3555`)
- `d ∈ {-8, -13}` → `p_{s-8}`, `d ∈ {-10, -15}` → `q_s ⊕ p_{s-8}` (left mirror)
- everything else in `[-15, 18]` → `0`

**No new generators.** That is the important structural statement: the pinned window extends from 14 to 34 bits using only `q_s`, `p_s`, `p_{s-8}` and `1, u`.

## 2. `k = 29..38` in Span(1, u_0..26, q_0, p_0..12): **20 of 20 columns at 0 mismatches**

```
k     even [rank/cols/mism]     odd [rank/cols/mism]
29    {40, 42, 0}               {40, 42, 0}
30    {40, 42, 0}               {40, 42, 0}
31    {40, 42, 0}               {40, 42, 0}
32    {40, 42, 0}               {40, 42, 0}
33    {40, 42, 0}               {40, 42, 0}
34    {40, 42, 0}               {40, 42, 0}
35    {40, 42, 0}               {40, 42, 0}
36    {40, 42, 0}               {40, 42, 0}
37    {40, 42, 0}               {40, 42, 0}
38    {40, 42, 0}               {40, 42, 0}
```

**Every remaining NOT row clears, including k = 36.** Verified over all s ∈ [170, 39965].

Two honest notes on the numbers:

1. `rank(A) = 40` of `42` columns, so the coefficient vector is **not unique** (2-dimensional
   null space). But the verification is full-range: 0 mismatches over ~39,800 independent positions
   with a 42-function basis. A combination matching everywhere *is* the function.
2. My earlier run with `DMAX = 20` left k = 35, 36, 37 uncleared (1533 / 1533 / 672 mismatches).
   Those were **not** real failures — 21 `u`-terms were not enough lag. With `DMAX = 26` they vanish.
   Same lesson as the `d=10` and `k=36` cases: a negative result is only as good as the span you
   searched.

## 3. Reconciling with the earlier "k=36 is refuted" verdict

Both statements are true and they are different statements:

```
R(36,2s+1) = L(u) ⊕ p_{s+6}                     FALSE  (17107 mismatches)
R(36,2s+1) in Span(1, u_0..26, q_0, p_0..12)     TRUE   (0 mismatches)
```

What I refuted was **a single-p-shift** representation. Your structural point — that the `353`
island is the surviving nonlinearity — stands; it just is not localised at one shift `d`.

This also matches the `q`/`p` asymmetry measured earlier:

| object | shift-equivalent mod Span(1,u)? | how many columns |
|---|---|---|
| `q_s = u_s u_{s+3}` | **yes** (Law b) | 1 |
| `p_s = u_s u_{s+11}` | no law | ≥ 9, and `p_0..p_12` suffices for k ≤ 38 |

## 4. Where this leaves the post-onset cone

Within `s ≥ 170`, up to depth `k = 38`, every `R(k,t)` lies in

```
Span( 1, u_{s+0..26}, q_s, p_{s+0..12} )
```

i.e. **42 generators for 76 columns**. The nonlinearity of the entire measured post-onset cone is
carried by **13 bits** (`q` plus 12 shifts of `p`), not by a growing tower. That is a real compression
and it is what your hierarchy predicted.

## Not established

`CQ01Empty`, the growth statement, `Q01`, `3A`, `Problem1`. Two specific gaps remain:

1. `p_{s+d}` has no difference law, so unlike `q` it needs a growing number of shifts as `k` grows.
   The `p_0..p_12` window is adequate for `k ≤ 38`; whether it stays bounded is open and is exactly
   the question of whether the `353` island count stays bounded in lag.
2. This describes the **actual** `u_empty` on `s ≥ 170`. Nothing here constrains which `{3,5}`-gap
   sequences are admissible, so no `FinSupp` or periodicity conclusion follows.