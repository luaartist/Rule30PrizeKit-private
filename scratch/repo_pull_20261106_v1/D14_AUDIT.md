# d = 1..14 audit: three corrections, the full kill-set, and where d = 11 enters

`chk_d14_k18.wl`, `d10_fix.wl`, `killset.wl`, `k36.wl`. Wolfram Engine only, `s >= 160`.

## 1. Your two catches are both right

**(a) My `(d)` check was vacuous.** I wrote `q_s q_{s+1} = 0` and labelled it `no 33`. But
`q_s = u_s u_{s+3}`, `q_{s+1} = u_{s+1}u_{s+4}`, so `q_s q_{s+1}` is a subset of `u_s u_{s+1} = 0` —
true for any sequence with `no 11`, regardless of gaps. Same for `q_s q_{s+2}`. Measured:

```
q_s q_{s+1} = 0   0   (vacuous)
q_s q_{s+3} = 0   0   <- the REAL no-33 law, all s >= 160
q_s q_{s+13} = 0  0   <- no 3553, all s >= 160
```

**(b) The two exceptions are `r_0 = 0`.** s=152 and s=155 are the single post-onset `(3,3)`
(1s at 152, 155, 158), so `q_152 q_155 = 1` and the pinned window breaks there and only there.

## 2. Full distance table — 11 of 12 exact, **`d = 10` is wrong**

```
d=1..2,4,6,7,9,12,14   = 0                                        0
d=3   u_s u_{s+3}  = q_s                                          0
d=5   u_s u_{s+5}  = u_s + q_s                                    0
d=8   u_s u_{s+8}  = 1+u_s+u_{s+2}+u_{s+4}+u_{s+6}+u_{s+8}  DEG-1  0
d=10  u_s u_{s+10} = u_s + q_s + q_{s+5}    <- CORRECTED           0
       (your u_s+lin8+q_s)                                     2143   REJECTED
```

`d=10` fails at exactly 2143 positions = the number of `q_s = 1`. Derivation:

```
u_s u_{s+10} = (u_s+q_s)(u_{s+5}+q_{s+5})        [gap-5 indicator at s and at s+5]
  q_s u_{s+5} = 0     (1s at s,s+3,s+5 -> gap 2)
  q_s q_{s+5} = 0     (1s at s,s+3,s+5,s+8 -> gap 2)
  u_s q_{s+5} = q_{s+5}   (q_{s+5}=1 pins a 1 at s)
 => u_s u_{s+10} = u_s + q_s + q_{s+5}                            [0 mismatches]
```

Since `q_s + q_{s+5} = lin8` (your `d=8` law), the 2-term form is `u_s u_{s+10} = u_s + lin8`.
Your version carried an extra `q_s`, which is exactly wrong where `q_s = 1` (truth is 0 there).

## 3. The COMPLETE kill-set — my reducer was incomplete, as you suspected

Measured directly (`u_s u_{s+d}` identically 0, d = 1..24, s >= 160):

```
kill-set: {1, 2, 4, 6, 7, 9, 12, 14, 17, 22}
alive   : {3, 5, 8, 10, 11, 13, 15, 16, 18, 19, 20, 21, 23, 24}
counts  : 3->2143, 5->10676, 8->4286, 10->8533, 11->29, 13->6371,
          15->6419, 16->58, 18->8455, 19->1, 20->4306, 21->1394, 23->7922, 24->2
```

The kill-set is exactly the positive integers **not** expressible as a sum of 3s and 5s with no two
consecutive 3s — which follows from your parity observation. With only `{1,2,4,7}` removed, my
reducer left `6, 9, 12, 14, 17, 22` as spurious generators; that is why `diag13.wl` said `degO = 2`
at k=15,16 and why it needed your (b)/(c) rescue.

## 4. THE ANSWER: `d = 11` first appears at **k = 36**, odd column

```
=== quadratic monomials in R(36, 2s+1) ===
v5v8  v5v10  v7v10  v6v11  v8v13  v6v14  v11v14  v12v15  v13v16  v6v17  v9v17
                                                            ^^^^^ distance 11

numeric validation of the ANF at k=36:  EV36 0 mismatches,  OD36 0 mismatches
```

Depth sweep (full ideal, to k = 38):

```
k <= 35 : no distance-11 pair monomial
k = 36  : odd {3,5,8,11}          <- first appearance
k = 37  : even {3,5,10}     odd {3,5,8,10,11}
k = 38  : even {3,5,8,10}   odd {3,5,8,10,11}
```

**First depth k = 36, in `R(36,2s+1)`, monomial `v6v17 = u_{s+6}u_{s+17}`.**

Two qualifications:

1. It is a **degree-2 pair product at separation 11**, not the degree-4 object `q_s q_{s+8}`.
   `u_{s+6}u_{s+17}` is the "353 island" read from `s+6` (gaps 3,5,3).
2. **`q_s q_{s+8}` as a 4-variable product never appears at any depth <= 38.** The ANF never exceeds
   degree 2, because your pinned-window absorption law (`q_s * u_{s+d} in {0, q_s}`) collapses every
   cubic. So the honest phrasing is: *distance 11 enters the degree-2 layer at k = 36; the degree-4
   layer is empty.*

## 5. Everything else you predicted: confirmed

`k=18` (0 mismatches each):
```
R(17,2s) OR R(16,2s) = 1 + q_{s+4}
R(18,2s)   = u_{s+4}+u_{s+5}+u_{s+8}+q_{s+4}
R(18,2s+1) = 1+u_{s+2}+u_{s+3}+u_{s+5}+u_{s+8}+q_{s+4}
```

`d=8` is genuinely **degree 1** — the striking row of your table, confirmed.

## 6. On the `s_0 = 160` origin shift

Your causality point is right and it is the correct reframing: `R(k,t)` depends only on
`a(t..t+k-1)`, so at `t = 320` the whole backward cone sits at `s >= 160`, putting `r_0 = 0` and all
pre-onset transients outside it. That legitimises every "for `s >= 160`" statement above.

What it does not change is the `FinSupp` direction I measured: for a driver truncated at `K_max`,
`R(k,t) = 0` whenever `t > K_max`, which in slice coordinates is `k < m - K_max` — the **bottom**.
The half-width claim (`k > floor((m+K_max)/2)`) is not satisfied by `recon` (36 nonzero cells in the
claimed-dead top half, 0 in the bottom). Shifting the origin relabels `K_max -> K_max + 320` but does
not move which end of the slice dies.

## Not established

`CQ01Empty`, the growth statement, `Q01`, `3A`, `Problem1`. Every statement here concerns the actual
`u_empty` on `s >= 160`.
