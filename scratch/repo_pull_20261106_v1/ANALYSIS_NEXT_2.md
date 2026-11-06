## 4. Where to move from D2

D2 is `Q01Gap`: no finite-support left row has complemented free bits eventually `{3,5}`-gapped. Since
`u_empty`'s gaps **are** eventually `{3,5}`, D2 gives `CQ01Empty` outright. The question is what a proof
would have to use.

The gap-language measurement is the only non-trivial input available:

```
gap-sequence factor complexity: 2, 4, 6, 7, 9, 12, 16, 20, 26, 33, 42, 52, …, 157   (n = 1..20)
growth ≈ n^2.25,  p(n)/n rising 1.75 → 7.85,  measured well below saturation
```

So the bridge to attempt is not "prove Q01Gap from scratch" but a **complexity transfer**:

> **If `FinSupp(R)`, what is the largest factor complexity the complemented free bits can have?**
> If the bound is sub-polynomial, `n^2.25` refutes `FinSupp(Ψ empty)` directly — that *is* `CQ01Empty`,
> without needing the full gap-language classification.

Not circular, because the two statements differ: `CQ01Empty` is about **one** sequence, `Ψ(empty)`; the
transfer is about the **class** of finitely supported `R`, and could be attacked by counting — finitely
supported `R` admits finitely many bounded descriptions, so if `R ↦ (free bits)` were complexity-preserving
the image would be *compressible*, and `n^2.25`-complexity words are not.

**The honest weakness, stated up front:** "finitely many descriptions" does not bound *sequence*
complexity, because Rule 30 amplifies a finite seed into a complex sequence — that is the whole difficulty
of the problem. So this route only works if the **free-bit map** (not the CA evolution) is contractive.
That is a real claim, not obviously true, and it is the thing to test before investing in D2.

## 5. Next, in order

1. **Measure minimal lags.** For each `k`, bisect the window to find `D_min(k)` and `NP_min(k)`. Small
   change to the existing script. Answers the decisive question directly: **does `NP_min` saturate while
   `D_min` keeps growing?** Everything in §2–§3 rests on that curve, and nothing else does.
2. **Derive `p`'s necessity symbolically** from `OR = ⊕ ⊕ ∧`. The single product `R_{k+1}R_k` is what `p`
   absorbs, so `p`'s shift should equal where `R_{k+1}` and `R_k` first overlap. That *predicts* the lag 11
   instead of discovering it, and a predicted-then-confirmed shift is a mechanism; a fitted one is not.
3. **Only then** test the complexity transfer of §4.

I would not extend past `k = 46`. That is the wrong axis, and with the residual-multiple diagnostic a
genuine failure is now distinguishable from a basis failure — so a failure at `k = 47` would be informative
only after step 1 exists.

## 6. Scope

Established: on the actual `u_empty`, `s ≥ 170`, `k ≤ 46`, every parity-column of `R(k,·)` lies in
`Span(1, u_{s+0..30}, q_s, p_{s+0..16})`, with `q` and `p` each necessary by ablation.

Not established: any closure theorem, which `{3,5}`-gap sequences are admissible, any complexity transfer,
and nothing about `CQ01Empty`, `3A`, `Q01`, `Problem1`.

A description of one trajectory cannot decide whether that trajectory is eventually periodic. That is why
step 1 — a *shape* result about the lag window — is worth more than another ten columns of coverage: it is
the first measurement in this line whose answer would be a structural fact rather than a fit.
