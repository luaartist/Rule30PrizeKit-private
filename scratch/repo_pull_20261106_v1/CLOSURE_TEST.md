# Closure test: `p` is necessary and sufficient through k = 46; `m_21` is not needed

`k39_48.wl`. Wolfram Engine only, s ∈ [170, 29960], 273 sample rows (grid + all shifted
island positions + sampled `m` positions), full-range verification by bit-parallel XOR.

## 1. Direct answer: yes, Level 3 clears k=36 and k=37 — and all of k=35..46

```
k    L3 even  L3 odd      k    L3 even  L3 odd
35      0        0         41      0        0
36      0        0         42      0        0
37      0        0         43      0        0
38      0        0         44      0        0
39      0        0         45      0        0
40      0        0         46      0        0
```

Level 3 is `Span(1, u_{s+0..30}, q_s, p_{s+0..16})`. It was already known to cover k ≤ 38
(`sec2.wl`); it now covers to **k = 46**.

Add Level 4 (`m_{s+0..12}`, `m_s = u_s u_{s+21}`) and the counts are **identical** — `m` contributes
nothing up to k = 46.

## 2. Ablation: is `p` actually necessary?

This is the test that matters, and it is clean:

```
k    L2 even  L2 odd      L3 even  L3 odd      (L2 = {1,u,q};  L3 = +p_{0..16})
29     NOT       0           0        0
30      0      NOT           0        0
31     NOT     NOT           0        0
32     NOT      0            0        0
33     NOT     NOT           0        0
34      0      NOT           0        0
35     NOT     NOT           0        0
36     NOT     NOT           0        0
37     NOT     NOT           0        0
38     NOT      0            0        0
39     NOT     NOT           0        0
40     NOT     NOT           0        0
```

**`p` is not decorative.** Without it, 12 of the 24 columns in k = 29..40 are unrepresentable; with
it, every one is exact. So the `353` island generator is load-bearing, exactly as your hierarchy
predicted, and it enters at k = 29.

Summary of the necessary hierarchy so far:

| level | generators | first failure |
|---|---|---|
| 1 | `1, u` | k = 12 |
| 2 | `+ q_s` | k = 29 |
| 3 | `+ p_{0..16}` | **none ≤ 46** |
| 4 | `+ m_{0..12}` | not needed ≤ 46 |

## 3. The uncomfortable methodological fact: three phantom negatives

Every *negative* result in this line has been an artifact of the basis searched, not a mathematical
fact:

| "NOT" verdict | why it was wrong |
|---|---|
| `d=10` fails (2143) | span was `{1,u,q}` shifted-wrong; **formula** was wrong, not the structure |
| `k=36` not affine (17078) | tested single `p_{s+6}`; multiple shifts work |
| `k=35,36,37` NOT | `DMAX = 20` too few lags; clears at `DMAX = 26` |
| `k=35..46` L3 = 8..32 | sample omitted shifted island rows; rank-deficient solve |

Four instances of the same failure mode. The consequence is that **no "NOT" in this line should be
trusted until it survives widening both the lag window and the sample at the exceptional positions.**
The only negatives I now regard as solid are the ablations above, because they were run with the same
enriched sample that makes the positives work.

The mirror-image risk is that the positive results are getting cheap: with 49 columns and ~30,000
verification points, "0 mismatches" is over-determined and therefore meaningful — but it establishes
**sufficiency, not necessity and not derivation**. Adding `m_{0..12}` changed nothing, which shows the
test is not simply rewarding larger bases; still, a larger basis would eventually fit anything.

## 4. What would distinguish mechanism from fit

Your three-tier table is the right frame. Concretely, the next pass must convert fitting into
derivation:

1. **Derive, don't fit.** The reductions in the absorption table are consequences of `no 33` and
   `no 3553` acting on gap compositions. They should be proven symbolically from the gap laws, with the
   numeric check as a regression test rather than the evidence.
2. **Test the coefficient vector for uniqueness.** For each k, report `rank(A)` vs `#columns`. Where
   rank equals the number of columns the representation is canonical; where it is deficient the 0 is
   one witness among many and carries less information.
3. **Test the p-window growth.** The real open question, and the one the data can answer: `p_{0..16}`
   covers k ≤ 46, and the recon at depth k reads lags up to roughly `k/2`. So the needed `p`-window
   appears to grow like `k/2 − 14`. If that is genuinely required, then the description is *"finitely
   many generator families, growingly many shifts"* — your §4 formulation, and a strictly weaker
   object than a fixed finite-dimensional state. If instead the `p`-window saturates at some fixed
   width, that is a much stronger closure claim.

Right now (1) and (2) are not done and (3) is unresolved: it has not been shown whether the `p`-window
must keep growing, only that 17 shifts suffice to k = 46.

## 5. Honest scope

What is established: on the actual `u_empty`, for `s ≥ 170` and `k ≤ 46`, every reconstructed column
`R(k,t)` lies in `Span(1, u_{s+0..30}, q_s, p_{s+0..16})` — 49 generators covering 92 parity-columns —
and each of `q`, `p` is necessary.

What is not: any closure theorem, any statement about which `{3,5}`-gap sequences are admissible, and
nothing about `CQ01Empty`, `3A`, `Q01`, or `Problem1`. The compression is a description of one
trajectory, and a description of one trajectory cannot by itself decide whether that trajectory is
eventually periodic.