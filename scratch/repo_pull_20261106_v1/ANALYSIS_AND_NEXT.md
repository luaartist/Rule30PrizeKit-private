# Analysis: what the closure test shows, and where to go from D2

## 1. The four false negatives are one failure mode

Not four mistakes — one:

> the test asked about a space **smaller than the answer needs**, and the deficiency surfaced as a
> *residual count* rather than as an error.

It left a signature that was already in the output:

```
k=35..46 first run: residuals 8,16,8,8,24,16,32,24,32,8,32,32   — all multiples of 8
island p hits: 8
```

**The residual was always the island-hit count.** A structural failure would not track the number of
sample rows at exceptional positions; a rank deficiency does exactly that, because the span fails where the
missing generator is needed. Diagnostic rule for this line:

> if the residual is a multiple of the exceptional-row count, the basis is wrong, not the claim.

That catches all four and costs one line. The fix is not "widen until it fits" — it is to make the residual
report its structure.

## 2. One cell of the hierarchy is mis-stated, and it hides the best number

| level | first failure | evidence |
|---|---|---|
| `{1,u}` fails k=12 | strong | |
| `+q` fails k=29 | **strong** | ablation, same enriched sample |
| `+p` clear to k=46 | sufficiency only | over-determined, no derivation |
| `+m` not needed ≤46 | **weak / mis-stated** | see below |

`m_s = u_s u_{s+21}` has lag 21. At `k = 46` the reconstruction reads lags to ≈23, so lag-21 products
**are** eligible. `m` was not excluded by the horizon — it simply didn't help. Meanwhile `p_s = u_s u_{s+11}`
has lag 11.

**So at k = 46: linear lag needed = 30, quadratic lag needed = 11.**

That asymmetry is the most interesting number in the run and the hierarchy summary does not surface it. The
quadratic corrections have **shorter range than the linear terms** — the nonlinearity is more local than
the linearity. If it persists, the object is *linear part with growing lag, quadratic part with bounded
lag*, which is much stronger than "finitely many families, growingly many shifts."

## 3. Three independent lines all say degree 2, one interaction

| line | statement | degree |
|---|---|---|
| centre dynamics | `Δc = l ⊕ r ⊕ (c ∧ r)` — one product, exact | 2 |
| four-cell oracle | not affine-separable; **quadratic lift suffices**, AUC 1.0 on fresh rows | 2 |
| this closure test | `R(k,·) ∈ Span(1, u, q, p)`, `p_s = u_s u_{s+11}` | 2 |

Three unrelated measurements, same answer. And the reason `p` is load-bearing while `m` is not follows:
`OR` introduces **one** product per step, always of the type `u_s · u_{s+shift}` with a fixed shift. `p` is
the reduction of that product; no second product family is ever created, so `m` has nothing to absorb.
**That is a mechanism, not a fit**, and it is what to prove.
