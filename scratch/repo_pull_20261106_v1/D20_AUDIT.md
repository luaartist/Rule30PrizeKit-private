# d=20 / k=36 audit: your algebra confirmed, my FinSupp axis was wrong, k=36 is refuted

`chk_d20_k36.wl`, `span36.wl`, `scan_affine.wl`, `plusp.wl`. Wolfram Engine only, s ∈ [160, 59970].

## 1. The six distance identities: **all 0 mismatches**

```
d=11: u_s u_{s+11} == q_s q_{s+8}                              0   (29 hits)
d=13: u_s u_{s+13} == lin8_0 + q_{10} + p_0 + p_2              0
d=15: u_s u_{s+15} == u_0 + lin8_0 + q_{10} + p_2              0
d=16: u_s u_{s+16} == p_0 + p_5                                0   (29+29=58)
d=18: u_s u_{s+18} == lin8_0+lin8_10+p_0+p_2+p_5+p_7           0
d=20: u_s u_{s+20} == u_0+lin8_0+lin8_10+p_2+p_7               0
```

`p_s := u_s u_{s+11}` has **29** occurrences and `d=16 = p_0 ⊕ p_5` is exact — your
`no-3553` flanking argument is right, and your count arithmetic `58 = 2 × 29` checks out.
`q_s q_{s+8} = u_s u_{s+11}` pointwise is also exact: 4 variables collapse to 2 by cubic
absorption, which answers why the ANF never showed a degree-4 monomial.

## 2. You are right about the FinSupp axis — I tested the wrong object

My `finsupp_dir.wl` set `a(t) = 0 for t > K_max`: that is `FinSupp a`, a **temporal** cutoff on
column 1, giving `R(k,t) = 0 for t > K_max` — the **bottom** of the slice. `FinSupp (Psi R)` is a
**spatial** cutoff on row 0 at `t = 0`, which propagates forward as `R(k,t) = 0 for k > K_max + t`,
i.e. `2k > m + K_max` on the null slice — the **top**. Different objects; my test did not address
your claim. Confirmed with a genuine row-0-FinSupp configuration:

```
synthetic row-0 FinSupp (R[k,0]=0 for k>Kmax=20), slice evolution to m=120:
   TOP half (2k > m+Kmax) nonzeros      :  0      <- your claim holds exactly
   BOTTOM half nonzeros                 : 2423
```

**One correction to the conclusion you drew from it**, though. Seeing nonzero cells in the top half
of the *real* `u_empty` is not a refutation of `FinSupp (Psi empty)` — it is the same
goalpost-moving bound as before. Measured directly: `R(k,0) = 1` at **53 of the 99 depths k ≤ 99**
(k = 1,2,6,7,9,10,14,16,22,23,27,31,36,37,40,...). So any `K_max` consistent with this data must be
`≥ 99`, and the bound grows with depth. That is `K_max ≥ depth`, exactly the situation of CQ01Empty
itself — not a refutation.

## 3. `k = 36` odd: **refuted**. The claim fails.

```
R(36,2s+1) vs your L_36 (pure linear)          17078 mismatches
R(36,2s+1) vs your L_36 + p_{s+6}              17107 mismatches
R(36,2s+1) in span{1,u}, rows spread, rank test:  NOT in span
R(36,2s+1) + p_{s+d} affine, d = 0..8:            no d works
```

Two independent methods (symbolic ANF evaluated numerically, and a GF(2) rank test on rows spread
across the whole range) agree: `R(36,2s+1)` is not affine and is not "affine ⊕ p" for any single `p`
shift. Your `L_36` coefficient list is wrong, and the collapse argument has a specific flaw:

> You paired the six `q`s as `(q_6⊕q_7) ⊕ (q_8⊕q_11) ⊕ (q_12⊕q_13)` and said "every pair collapses
> via Law (b)". But (b) is `q_p ⊕ q_{p+1}` and (c) is `q_p ⊕ q_{p+2}`. `q_8 ⊕ q_11` is a **gap-3**
> pair — neither law applies to it as a single step.

(It is *reducible* by chaining `q_8⊕q_9⊕q_9⊕q_11`, but then the coefficients of `q_9, q_10` enter and
the remaining terms no longer cancel as claimed. The numeric test is the arbiter, and it fails.)

## 4. The structure you described **does** exist — at k = 35, not 36

Searching "R(k,2s+1) ⊕ p_{s+d} affine in u" over k ∈ {35,36,37,38}, d ∈ {−1..8}:

```
k=35, dP=5 : 0 mismatches
   R(35,2s+1) = u_{s+4}+u_{s+5}+u_{s+7}+u_{s+8}+u_{s+9}+u_{s+13}+u_{s+15}+u_{s+17}
                ⊕ p_{s+5}
k=38, dP=-1: 0 mismatches  (plain affine, no p needed)
k=36, k=37 : no d works
```

So there *is* a depth where exactly one `p` term and nothing else survives — it is **k = 35**, with
the island read at `s+5`. This is a genuinely interesting object (an "affine + one island indicator"
column), it is just one column earlier than claimed.

## 5. Scan: which depths are functionally affine in u?

Your ANF reducer counts monomials; this measures **functional** degree by an exact GF(2) rank test
plus full-range verification. `NOT` = not in span{1,u} at all.

```
k    even          odd
1-11 affine        affine
12   0             NOT
13   0             NOT
14   0             NOT
15   0             affine
16   NOT           affine
17   0             affine
18   NOT           NOT
19   NOT           affine
20   0             NOT
21   NOT           NOT
22   0             NOT
23   NOT           affine
24   NOT           affine
25   NOT           affine
26   NOT           affine
27   NOT           affine
28   NOT           affine
29-33 NOT          NOT
34   0             NOT
35   NOT           affine + p_{s+5}
36-37 NOT          NOT
38   NOT           affine
39-44 NOT          NOT
```

Two things this settles:

1. **Functional affineness is irregular, not monotone.** It holds for every odd k ≤ 17 and for
   odd k ∈ {19, 23, 24, 25, 26, 27, 28, 38}, and for even k ≤ 15, 17, 20, 22, 34. It fails in between.
   So "the degree never grows" is true of the *ideal-quotient monomial basis* but **not** of the
   function: `R(36,·)` has no affine form at all.
2. Your `nE`/`nO` collapse at k=20 is real for the **even** column (k=20 even is affine, 0 mismatches)
   while k=20 **odd** is `NOT`. The monomial count dropping is not by itself evidence of a collapse.

## 6. The `k=16 → 17` OR wall, symbolically

Your argument is right and my ANF reproduces it: `EV[16]·v_6 = v_6` because every other term has a
variable within distance 1 or 2 of `v_6` and dies in `validQ`, hence
`EV[16] ∨ EV[15] = EV[16] ⊕ (1⊕v_6) ⊕ (EV[16]⊕v_6) = 1`. This needs only `no d=1` and `no d=2`,
as you said. Verified numerically: 0 mismatches.

## Not established

`CQ01Empty`, the growth statement, `Q01`, `3A`, `Problem1`. The `K_max ≥ 99` finding above is a
goalpost, not a refutation.