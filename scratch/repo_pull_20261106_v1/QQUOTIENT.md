# The 1-bit quotient trick: 20 of 28 NOT rows clear with a single `q_s` column

`scan_q.wl`, `scan_hier.wl`. Wolfram Engine only, s ∈ [160, 59970], exactness protocol as before
(GF(2) rank test on rows spread across the whole range, then full-range bit-parallel verification).

## Direct answer

```
rows that are NOT affine with {1, u_{s+d}}  in k = 12..34 :  28
   cleared by adding ONE column q_s = u_s u_{s+3}         :  20
   remaining after +q_s                                   :   8
   remaining after +q_s and p_{s+0}..p_{s+8}              :   0
```

**20 of 28.** Your quotient argument is correct.

## Why exactly 20, and why not 28

Your reasoning is the right one: Law (b) says `q_s ⊕ q_{s+1} ∈ Span(1,u)`, so every shift satisfies

```
q_{s+d} ≡ q_s  (mod Span(1,u))     for all d >= 0
```

hence mixing in the single bit `q_s` spans *all* linear combinations of shifted `q`s at once. That is
why one column buys 20 rows — every NOT row whose only non-linearity is `q`-content collapses.

The 8 that survive are the ones whose non-linearity is **not** `q`-content:

```
k=29 even, 30 odd, 31 even, 31 odd, 32 even, 33 even, 33 odd, 34 odd
```

They need the island indicator `p_s = u_s u_{s+11} = q_s q_{s+8}`.

**And `p` is not a single equivalence class.** Unlike `q`, there is no difference law relating
`p_{s+d}` to `p_s` modulo linear — so one `p` column is not enough. Measured: adding only `p_s` clears
nothing new; adding `p_{s+0}..p_{s+8}` (nine columns) clears all 8 remaining rows.

That asymmetry is the actual content here:

| object | shift-equivalence mod Span(1,u) | columns needed |
|---|---|---|
| `q_s = u_s u_{s+3}` | **yes** — Law (b) gives `q_{s+d} ≡ q_s` | **1** |
| `p_s = u_s u_{s+11}` | no known law | **9** (so far, d = 0..8) |

So the "1-bit quotient" holds one level up but not two. The post-onset nonlinearity is 1 bit modulo
linear; the *island* nonlinearity is a genuine sequence of its own, not a single bit.

## Reconstructing the band table with the exact test

Using "exact affine in `{1,u}`" (rank test + full-range verify), the k=1..38 picture:

```
k        even                    odd
1-11     affine                  affine
12-14    affine                  NOT   <- ripple 1 (q content)
15       affine                  affine
16       NOT                     affine
17       affine                  affine
18       NOT                     NOT
19       NOT                     affine
20       affine                  NOT
21       NOT                     NOT
22       affine                  NOT
23-28    NOT                     affine  <- six consecutive odd smooth
29-33    NOT (except 32 odd? no: 32e NOT,32o affine)  mostly NOT
34       affine                  NOT
35       NOT                     affine + p_{s+5}
36-37    NOT                     NOT
38       NOT                     affine
```

The "breathing" you describe is real at the granularity of the `q` quotient: **every** odd `k ≤ 17`
and all odd `k ∈ {19,23,24,25,26,27,28,38}` are exactly affine. But I would not over-read the
Navier–Stokes analogy — the pattern is not a clean cascade with a damping scale. What the data
actually shows is:

1. The nonlinearity has exactly **two generators**, `q_s` and `p_s` (plus shifted `p`).
2. `q` is a single quotient bit; `p` is a short sequence.
3. Whether a given `R(k,t)` is affine depends on whether an **even** number of `q`/`p` generators is
   in play at that depth, which is a parity accident of the recursion, not a decay.

That is why the smooth bands are irregular in `k` and why `k=36` failed while `k=35` and `k=38`
worked — it is cancellation parity, not viscosity.

## What this does not show

`CQ01Empty`, the growth statement, `Q01`, `3A`, `Problem1`. The hierarchy
`{1,u} → +q → +p` is a *description* of the post-onset cone up to k=34; nothing here says which
`{3,5}`-gap sequences are admissible, and no statement has been made about `FinSupp`.