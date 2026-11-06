# The degree-2 residual: confirmed exactly, but it does not linearise the system

## The identity is exact, not empirical

```
R1  c_{t+1} = L ^ c ^ R ^ (c&R)              0 violations in 2000
R2  c_{t+1} ^ c_t = L ^ R ^ (c_t & R)        0 violations in 2000
R3  eps density = 0.252874                   (reported 0.253013)
```

It follows from `p|q = p ⊕ q ⊕ (p∧q)` applied to `c_{t+1} = L ⊕ (C|R)`, so it is a **tautology of
Rule 30's definition**, not a discovered regularity. Worth stating plainly: the reported 0-in-19999 was
never going to fail, and its value is as a convention check on `L = x_t(−1)`, `R = x_t(+1)`.

## The difference form is the useful residue

```
Δc_t := c_{t+1} ⊕ c_t = x_t(−1) ⊕ x_t(1) ⊕ (c_t ∧ x_t(1))
```

Exact, local, degree 2. Three consequences worth naming:

1. **If `c` is eventually periodic with period `P`, then `Δc` is eventually `P`-periodic.** So attacking
   eventual periodicity of `Δc` is a legitimate route, and `Δc` has an explicit three-cell form.
2. **The nonlinearity budget is exactly one pairwise term.** Not "Rule 30 is nonlinear" — the centre's
   update is *affine in `(L, C, R)` plus a single product*.
3. That product is `c_t ∧ x_t(1)`, with measured density **0.2529**. If it were eventually zero the column
   would be driven by the affine part alone.

## The coincidence worth recording

The oracle work found that the four-cell `010` label is **not affine-separable** and that a **quadratic
lift suffices** (1.0 on a fresh block). The dynamics side now shows the centre's update is affine plus
**one** pairwise term. Both sides are obstructed at exactly degree 2, by exactly one interaction.

That is the same structural fact seen twice: any linear readout fails for the same reason the local
dynamics needs one product. Whether that is deep or coincidental is open — but it is the sharpest
correspondence found in this whole line, and it is falsifiable (a different offset's label, or a different
CA, would break it).

## Where my own extrapolation failed

I expected, from the Rule-150 Green function, that `c_t = R150_t ⊕ (parity of ε_0..ε_{t−1})`, since the
coefficient `[x⁰](1+x+x²)^m mod 2` is **1 for every `m`** (verified, m = 0..39, all ones).

```
R5  c_t = R150_t ^ (parity of eps)     1019 deviations in 2001   FAILS
```

**The failure is correct and my premise was wrong.** `Δc_t = L_t ⊕ R_t ⊕ ε_t` does *not* close into a
linear system, because `L_t` and `R_t` are themselves Rule-30 cells with their own nonlinear evolution.
The identity is **local**, not a linearisation. Treating `L ⊕ R` as a known linear drive is exactly the
error the reported Rule-150 surrogate already flagged (agreement 0.506, divergence by `t = 2`).

Worth keeping the near-miss visible: the Green-function fact is true, it just does not apply, and the only
thing that caught it was running R5 rather than reasoning it through.

## What is and is not established

| claim | status |
|---|---|
| centre update = affine(L,C,R) + one product | **exact, verified** |
| `Δc_t = x_t(−1) ⊕ x_t(1) ⊕ (c_t ∧ x_t(1))` | **exact, verified** |
| ε density ≈ 0.253 | measured |
| eventual periodicity of `c` forces it of `Δc` | immediate from the difference form |
| Rule-150 linearisation of the whole system | **FALSE** — R5, 1019/2001 |
| `Problem1`, `Q01Gap`, `CQ01Empty`, 3A | **untouched** |

## Accepting the rest of the report

The connector discipline is the right standard and I want to name why: **generator vs kernel literal
`centerBits`, bit-for-bit over all 16,384 bits** is the check that would have caught both my ANF bit-order
bug and the reported `Split`/`format`-width bugs, by construction rather than by review. Two instrument bugs
that each "looked like a real structural fact" — `010` in 0 of 4000 rows from a mask seeded with the row,
and 99,698 vs 4,697 from `format`'s minimum-width — are the same species as my 0.7682: plausible, confident,
wrong, and caught only by a control that could not pass if the convention were off.

The frontier result (`T0 = 89998` at `N = 10⁵, Pmax = 10⁴`, versus the Lean theorem's `P ≤ 4096, T ≤ 8192`)
is a genuine measured slack in an existing theorem, with a witness per period — that is a real output. The
counting bound (`P + T ≥ 98747`, tracking `N`, never closing) is correctly labelled as never closing, and
the plateau signature (no plateau to `n = 22`) is the discriminator rather than the magnitude.

Nothing here is transferred from the reservoir/tree line, and the adaptor's self-check (`T0 = 4697` both
ways) is the right shape: pointing `--trace` at `u_empty` will test the trace, not the tool.
