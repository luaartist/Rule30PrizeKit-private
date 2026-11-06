# Both haymakers, run in Wolfram Engine

`haymakers.wl` (H1), `haymaker2.wl` (H2), `finsupp_dir.wl`. Wolfram Engine only.

## Headline answer to your question

> **The `{3,5}`-gap ideal extends the affine collapse from `k = 6` to `k = 11` (both parities), and the
> even column `R(k,2s)` stays affine to `k = 15`.**

All forms validated numerically on real post-onset data, `s ∈ [146,600]`: **0 mismatches on all 24
forms through k = 12.**

## Haymaker 2 — ANF mod distances 1,2,4,7

```
k   degE degO  result    even form              odd form
1    0    1    AFFINE    1                      1 + v0
2    1    1    AFFINE    v0                     v0
3    1    1    AFFINE    1 + v0                 1 + v1
4    1   -1    AFFINE    v1                     0
5    1    1    AFFINE    1 + v0                 1 + v1 + v2
6    1    1    AFFINE    v0 + v1 + v2           v2
7    1    1    AFFINE    1 + v2                 1 + v2 + v3
8    1   -1    AFFINE    v2 + v3                0
9    0    1    AFFINE    1                      1 + v2 + v4
10   1    1    AFFINE    v2 + v4                v2 + v4
11   1    1    AFFINE    1 + v2 + v4            1 + v3 + v5
12   1    2    non       v3 + v5                v2v5        <- odd breaks
13   1    2    non       1 + v2 + v4            -
14   1    2    non       v2 + v3 + v5 + v6      -
15   1    2    non       1 + v6                 -
16   2    2    non       -                      -           <- even breaks
```

**Without the ideal:** affine only to `k = 6`, degree 2 from `k = 7/8`.
**With the ideal:** `E` affine to `k = 15`, `O` affine to `k = 11` — 9 and 5 columns further. Non-affine
degree caps at **2**.

Your claims checked:

| claim | verdict |
|---|---|
| `R(7,2s) = 1 + v2` post-onset | ✓ **exact**, 0 mismatches over s∈[146,600] |
| `R(7,2s) = R(3,2s+4)` | ✓ shifted-copy search returns `E3+2`, `E5+2` for k=7 |
| `R(4,2s+1) = 0` (from `no 11`) | ✓ |
| `u_s ∧ u_{s+2} = 0` kills the k=7 quadratic | ✓ — exactly why E(7) is affine |

Bonus collapses: `R(8,2s+1) = 0`, `R(9,2s) = 1`, `R(10,2s) = R(10,2s+1) = v2+v4`, `R(15,2s) = 1+v6`.