# Canonical audit: rank is 49/50, not 50 — the erosion table is not well defined

`canonical_audit.wl`, `nullspace.wl`. s ∈ [170, 29960], Level-3 basis
`{1, u_{s+0..30}, q_s, p_{s+0..16}}` = 50 columns, 221 sample rows.

## Answer to Q1: **nullspace dim = 1, not 0**

```
rows 221   columns 50   rank(A) 49   nullspace dim 1
null vector:  u_5 u_7 u_9 u_10 u_11 u_12 u_13 u_14 u_15 u_16 u_17 u_18
              u_19 u_20 u_21 u_22 u_24 u_26  p_5  p_15
```

So `rank(A) = 49`, not 50. **The Level-3 representation is not canonical**; every solution has
exactly one free bit. The obstruction is a genuine linear identity on the measured range:

```
u_5 ⊕ u_7 ⊕ u_9 ⊕ u_10 ⊕ … ⊕ u_26 ⊕ p_5 ⊕ p_15  ≡  0
```

Dropping any one of those 20 columns would give a basis of rank 49 with unique coordinates. The
identity itself is a real finding — it links the `353` island indicators `p_5, p_15` to a long
consecutive block of `u` lags — but it means the coefficient vector is one witness among two.

## Answer to Q2: `width_u` reaches **21**, and neither span is witness-independent

Measured `width_u = d_max − d_min` from the `LinearSolve` witness:

```
k=37 even  17        k=43 odd  21
k=38 even  18        k=44 even 21
k=39 odd   19        k=45 even 21
k=41 even  19        k=45 odd  18
k=42 even  20        k=46 even 18
```

So `width_u` does **not** stay ≤ 16 through k = 46 — it reaches 21 at k = 43, 44, 45. And `d_min` is
not monotonically eroding; it fluctuates (0 at k = 37, 41–45 even; 6 at k = 39 even and k = 38 odd).

Worse for the erosion law: **both spans change when you take the other witness.** Adding the null
vector flips the reported span for essentially every `(k, parity)`:

```
k      par  witness A (u-span, q, p-span)   witness B
37     e    {0, 17}, 1, {6, 6}              {0, 26}, 1, {5, 15}
38     o    {6, 18}, 0, -                   {5, 26}, 0, {5, 15}
44     e    {0, 21}, 1, {6, 6}              {0, 26}, 1, {5, 15}
45     o    {4, 22}, 0, {4, 10}             {4, 26}, 0, {4, 15}
…  (the two witnesses differ on all 92 (k, parity) pairs)
```

Both witnesses reproduce `R(k,t)` with 0 mismatches, so they are the same *function* — they disagree
only on the decomposition. Therefore `d_min(k)`, `d_max(k)`, `width_u(k)` and `p_min(k)` **are not
well-defined quantities in this basis.** The bottom-lag erosion table cannot be read off a
rank-deficient fit.

## What this does and does not break

**Broken:** the erosion-law explanation of why `m_21` never appeared. The argument was
"`Δ(k)` stays ≤ 16–18 < 21", but the measured `Δ` reaches 21 and is witness-dependent, so the premise
is not established. The claim that the spans are canonical (`rank = 50`, `nullspace = 0`) is false.

**Intact:** the sufficiency result. All 92 columns k = 1..46 still verify at **0 mismatches** in the
Level-3 span, and `m_21` genuinely contributes nothing.

**The right instrument for the `Δ` question** is not the fitted spans but the monomial ANF with the
full kill-set — that is what `killset.wl` / `canonical`-independent counts do, and it reported
max monomial distance 3, 5, 8 up to k = 30 and the first distance-11 at k = 36. A canonical answer
needs the identity above removed first, then a re-run of that ANF sweep.

## Concrete next steps, in order

1. **Remove the dependency.** Drop `u_26` (or `p_15`) and re-run; confirm rank 49 = #columns and that
   every column still verifies. Only then are spans meaningful.
2. **Impose a canonical form.** Among the two witnesses, define the span as the intersection or the
   minimum — e.g. require the representation to have minimal `d_max`. State the rule.
3. **Then** measure the erosion and answer the `m_21`/`Δ` question. The current numbers cannot answer
   it.

## Honest status

Established: within the measured range, all `R(k,t)` for `k ≤ 46` lie in a 49-dimensional space of
functions of `u`, `q`, `p`; that space is not unique and its coordinate description is not canonical.

Not established: the erosion law, the `Δ(k)` growth rate, any closure theorem, and — unchanged —
anything about `CQ01Empty`, `3A`, `Q01` or `Problem1`.