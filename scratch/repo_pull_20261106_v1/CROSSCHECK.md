# Cross-check of the hand-derived post-onset table — all confirmed, one boundary correction

`crosscheck.wl`, `quadcheck.wl`, `diag13.wl`, `chk_k17.wl`. Wolfram Engine only.
Range: **s ∈ [150, 59988]** (bit-parallel over 120,001 physical steps), 59,839 steps.

## 1. The three requested checks — 0 mismatches

```
R(8,2s+1) = 0        0
R(9,2s)   = 1        0
R(11,2s)  = R(13,2s) 0
```

## 2. The whole table — 24 rows, 0 mismatches

Even steps (`s ∈ [150,59988]`): `1`; `u_s`; `1+u_s`; `u_{s+1}`; `1+u_s`;
`u_s+u_{s+1}+u_{s+2}`; `1+u_{s+2}`; `u_{s+2}+u_{s+3}`; `1`; `u_{s+2}+u_{s+4}`;
`1+u_{s+2}+u_{s+4}`; `u_{s+3}+u_{s+5}`; `1+u_{s+2}+u_{s+4}` — **all 0**.

Odd steps: `1+u_s`; `u_s`; `1+u_{s+1}`; `0`; `1+u_{s+1}+u_{s+2}`; `u_{s+2}`;
`1+u_{s+2}+u_{s+3}`; `0`; `1+u_{s+2}+u_{s+4}`; `u_{s+2}+u_{s+4}`; `1+u_{s+3}+u_{s+5}` — **all 0**.

Your `k = 1..13` table is **exact**, including the two walls, both syzygies, and the
`k=12,13` quadratic.

## 3. Corrected `k=13` odd — your fix is right

```
R(13,2s+1) = u_{s+2} + u_{s+3}u_{s+6}       0 mismatches
```

My earlier `25651` mismatches were against **your original** `1+v_{s+3}+v_{s+6}+v_{s+2}v_{s+5}`,
which was indeed wrong (you had dropped `v_{s+4} ⊕ v_{s+5}`). The 2-term collapse is correct.
Cross-check with my independent symbolic ANF at k=13: `1 + v2v5 + v3 + v4 + v5 + v6` — and

```
1 ⊕ q_2 ⊕ v_3⊕v_4⊕v_5⊕v_6  =  (q_2⊕q_3) ⊕ v_4⊕v_5⊕v_6 ⊕ v_3⊕v_4⊕v_5⊕v_6 ⊕ v_2
                            =  q_3 ⊕ v_2     -- identical, via law (b) at s+2
```

Two independent derivations agree.

## 4. The degree-1 collapses at k = 15, 16, 17 — all 0 mismatches

```
R(14,2s)   = u_{s+2}+u_{s+3}+u_{s+5}+u_{s+6}        0   (degree-1 resurrection)
R(14,2s+1) = u_{s+4}+u_{s+6}+u_{s+2}u_{s+5}         0
R(15,2s)   = 1 + u_{s+6}                            0
R(15,2s+1) = u_{s+2}+u_{s+3}+u_{s+7}                0   DEG-1
R(16,2s+1) = u_{s+2}+u_{s+5}+u_{s+7}                0   DEG-1
R(16,2s) OR R(15,2s) = 1                            0   (OR-saturation wall)
R(17,2s)   = 1+u_{s+2}+u_{s+5}+u_{s+7}              0   DEG-1
R(17,2s+1) = 1+u_{s+4}+u_{s+5}+u_{s+8}              0   DEG-1
```

My raw symbolic reducer (only distances `1,2,4,7` stripped) gave `degO = 2` at k=15,16 —
your point exactly: the reducer was *incomplete*, not wrong. Applying laws (b) and (c) collapses
`v_2v_5 ⊕ v_3v_6 = q_2⊕q_3` and `v_2v_5 ⊕ v_4v_7 = q_2⊕q_4` to linear, and both k=15 and k=17 come
back to pure degree 1 in **both** parities.

## 5. `q_s = u_s u_{s+3}` difference laws — all 0

```
(a) q_s == gap-3 indicator                        0
(b) q_s ⊕ q_{s+1} = 1 ⊕ u_s ⊕ … ⊕ u_{s+4}        0
(c) q_s ⊕ q_{s+2} = u_s ⊕ u_{s+5}                 0
(d) q_s q_{s+1} = 0                               0
    q_s q_{s+2} = 0                               0
```

Your parity derivation is right: the count of 1s in `[s,s+4]` is `1 + q_s + q_{s+1}` because
`q_s` and `q_{s+1}` are mutually exclusive (no `11`), and `q_s ⊕ q_{s+2}` telescopes by XORing (b).

## 6. **Boundary correction: the pinned window holds for `s ≥ 160`, not `s ≥ 150`**

Your cubic absorption law and the 14-bit pinned window are **not** valid for all `s ≥ 150`:

```
=== cubic absorption: q_s * u_{s+d} ===        (range s >= 150)
d=-5  1     d=-4  0     d=-3  1     d=-2  0     d=-1  0
d= 0  0     d= 1  0     d= 2  0     d= 3  0     d= 4  0
d= 5  0     d= 6  1     d= 7  0     d= 8  1

=== pinned 14-bit window, q_s = 1, count 2145 ===
window mismatches  2
  s=152 : {1,0,0,0,0,1,0,0,1,0,0,1,0,0}   <- 1 at s+6, not s+8
  s=155 : {0,0,1,0,0,1,0,0,1,0,0,0,0,1}   <- 1 at s-3, not s-5
```

**All four absorption mismatches come from those same two positions.** They sit at gap indices
152 and 155 — inside the 146–157 onset neighbourhood — so the previous/next gaps are not yet both 5.

Restricted to `s ≥ 160`:

```
=== cubic absorption, s >= 160 ===   all fourteen d  ->  0
=== pinned window, 2143 instances ===  window mismatches  0
```

So the correct statement is:

> **For every `s ≥ 160` with `q_s = u_s u_{s+3} = 1`, the window `u[s−5..s+8]` is exactly
> `10000100100001`, hence `q_s·u_{s+d} = q_s` iff `d ∈ {−5,0,3,8}` and `0` otherwise.**

2,143 instances, 0 exceptions. The 2 failures are onset-transient artifacts, not counterexamples to
the mechanism — but the quantifier needs `s ≥ 160`, not `s ≥ 150`.

## 7. What this means for the degree argument

Your "degree never grows" argument now has a complete verified base:

1. `E(k)` affine for `k ≤ 15`, `O(k)` affine for `k ≤ 11`, both affine again at `k = 15, 16, 17`.
2. The only quadratic monomial that ever appears is `q_s = u_s u_{s+3}`, and law (b)/(c) rewrite every
   `q_{s+d}` as `q_s ⊕ (linear)`.
3. Cubic products are absorbed by the pinned window (`q_s·u_{s+d} ∈ {0, q_s}`), so no degree-3 term
   can survive.

So **within the post-onset cone, every `R(k,·)` is affine in `q` plus a linear form** — the
nonlinearity is one bit of information, not a growing tower.

## What is still not established

`CQ01Empty`, the growth statement, `Q01`, `3A`, `Problem1`. This is a statement about the *actual*
`u_empty` on `s ≥ 160`, verified over 59,839 post-onset steps. It says nothing about which `{3,5}`-gap
sequences are possible, and the `FinSupp` vanishing direction measured earlier (`t > K_max ⟹ R = 0`,
i.e. the **bottom** of the slice) is still the wrong one to close the loop.