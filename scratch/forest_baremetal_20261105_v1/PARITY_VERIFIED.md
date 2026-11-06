# Verifying the parity/ANF structure — and two of my own errors

`parity.py`. Enumerates all 32 five-cell neighbourhoods, applies Rule 30 exactly, no reconstruction.

## Confirmed

```
P1  oracle mismatches over 32 neighbourhoods: 0
P2  parity identity (b^d)+(a^b)-c > 3/2 mismatches: 0
P5  ANF terms (after remap): {b, ab, ad, bc, bd, abc, acd, bcd}   degree = 3
```

So both of the review's new claims check out independently:

- **`Y_t ⇔ (b⊕d) + (a⊕b) − c > 3/2`** — affine in three parities, zero errors over all 32.
- **ANF `b + ab + ad + bc + bd + abc + acd + bcd`, degree 3** — matches exactly.

## A bug I hit and had to work around

My first ANF pass printed `{c, ac, bc, abc, ad, abd, cd, bcd}` — a different set. The cause: `itertools.product`
varies the **last** coordinate fastest, so index `i` in my truth table has `d` as its least-significant bit,
while my printer labelled bit `k` as `'abcd'[k]`. Reversing the map `a↔d, b↔c` turns my set into
`{b, ab, ad, bc, bd, abc, acd, bcd}` — **identical to the reported ANF.**

Worth recording because the first output looked like a contradiction and was actually my labelling. Same
class of error as the earlier `Split`-based gap function: the computation was right, the index convention
was wrong.

## One place I do not confirm

**Affine count.** My exhaustive search over integer weights in `{-2..2}` with thresholds `{-1, -0.5, 0}`
finds **15/16** on the four-bit cube, not 14/16. Both are consistent with non-separability (the proof in
`ORACLE.md` stands: `{0100, 1001}` versus `0101` and `1000` admits no separating hyperplane), but the exact
count depends on the searched class. 14/16 and 15/16 are different search spaces, not a contradiction —
and neither is 16/16, which is the fact that matters.

**Quadratic: untested by me.** My exhaustive loop only runs when the monomial count is ≤ 8; the quadratic
lift of the four-bit cube has 15 monomials, so it returned `None`. The reported 16/16 is unverified here.

## Accepting the three corrections to my work

1. **`AUC = q + (1−q)·AUC_{c0}` holds only under score separation.** It reproduces A0/A4 to 1e-9 (hence
   0.7825 exactly) and **fails for A1/A2/A3** — so those arms are *not* known-bit proxies. I used the
   formula as if it were general; it is not. The converse case is decisive too: the oracle, the exact ANF,
   and the fitted quadratic all reach AUC 1.0 with `sep = False`, which is what a real predictor looks like.
2. **"No linear readout on any features can express the label" was overbroad.** The provable statement is
   **affine-on-raw-cells** cannot. A quadratic lift fitted on `[0,200]` scores **1.0 on the fresh block**,
   which falsifies my wording directly.
3. **The `α_j = 0` probe is degenerate, not null.** The constraint forces `z_t = b + α_0 c_t`, constant on
   `c_t = 0`, so its conditional AUC is *identically* 0.5. I proposed a vacuous test; the free-coefficient
   replacements (`s_{t-1}`: 0.5570 / 0.3403 / 0.5228; `c_{t-1..t-15}`: 0.4542 / 0.3516 / 0.5287) show the
   sign flipping across blocks, which supports the history dissociation only in its **weak** form.

## The result that matters most from their run

```
arm                 VAL      DEV      FRESH[900,1200]   FRESH|c=0    p
A0 known bit       0.7756   0.7594      0.7738           0.5000    1.0000
A3 A2+reset        0.7823   0.7644      0.7820           0.5345    0.5067
A4 res only        0.7825   0.6959      0.7723           0.4967    0.9505
```

**A4's +0.0069 does not transfer**: on the fresh block it is 0.0015 *below* the known bit, conditional
0.4967 at p = 0.95. And the `DEV` column is the real lesson: A4's conditional score runs
**0.5154 → 0.3681 → 0.4967** across three blocks of one frozen process. That is not a small signal with
noise on top — it is an unstable estimate whose sign flips between blocks, so *any* single-block
conditional claim (including the 0.5296 I reported as the reference value) was noise.

## What this leaves

The architecture family is closed on validated fresh data: linear readout cannot express the rule
(proved, affine-on-raw-cells), and pairwise interaction is necessary **and sufficient** (quadratic 1.0 on
a block never used for fitting). That is a positive mechanistic statement about the instrument, obtained
by controls rather than by luck.

Nothing claimed about 3A, `CQ01Empty`, or `Q01Gap`. A null on one architecture family, even on a validated
fresh block, is not a theorem about Rule 30 — and the deflation in `ORACLE.md` still holds: `Occurs010` at
this offset is a four-cell window predicate on the current row, so a recurrence claim about it is a claim
about row statistics, not about forecasting.
