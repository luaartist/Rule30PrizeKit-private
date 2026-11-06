# Edge frame verified, and a provable bound that sharpens the barrier target

## Connectors all pass

```
V1  frame identity D_(t+1)(d) = rule(D_t(d-2), D_t(d-1), D_t(d)):   0 disagreements in 300 x 301
V2  cell(t,t) = 1 for all t in [1,700]:                            0 failures
V3  cell(t,p) = 0 for p > t:                                       0 violations
V4  D_t(d) = 0 for d > 2t: 0 violations;   D_t(2t) = 1 for all t:  True
```

The frame identity is exact by substitution: with `p = d−(t+1)`, the three arguments `p−1, p, p+1`
become `d−t−2, d−t−1, d−t`, i.e. `D_t(d−2), D_t(d−1), D_t(d)`. No `t` remains on the right.

## A PROVABLE lower bound on `T_D`

Two facts, both verified above and both elementary:

1. `cell(t, t) = 1` for all `t ≥ 1` — the rightmost cell of the light cone is always black, because
   its left neighbour is `1` and its other two inputs are `0`: `rule(1,0,0) = 1`.
2. `cell(t, p) = 0` for `p > t` — nothing outruns the light cone from a single-cell seed.

Together: `D_t(2t) = 1` and `D_t(d) = 0` for `d > 2t`.

Now suppose a period `P` holds at time `t`. Compare the two states at position `2(t+P)`:

- `D_t(2(t+P)) = 0`, since `2(t+P) > 2t`
- `D_{t+P}(2(t+P)) = 1`, by fact 1

These disagree whenever `2(t+P) ≤ D`, i.e. whenever the position lies inside the window. Hence

> **no period `P` can hold at time `t` unless `t + P > D/2`, i.e. `T_D + P_D > D/2`.**

**This is the constant 0.5, proved, not measured.**

## The consequence for the stated upgrade target

The report proposes proving `T_D ≥ c·D` for an explicit `c > 0` as the way to convert the measured
barrier into a theorem. **That target is too weak.**

Diagonalisation needs the centre at time `t`, which sits at offset `D = t`. Certifying it requires the
width-`D` frame to be periodic by time `≤ t`: `T_D + P_D ≤ D`. So the barrier is the inequality

```
T_D + P_D > D          for every D          [constant > 1]
```

For any `c ≤ 0.5` the bound `T_D ≥ cD` is **already provable** (above) and does not come close: with
`c = 0.5`, `T_D + P_D ≥ 0.5·D + 1 < D` for every `D > 2`, so diagonalisation would still go through.

So the real gap is the interval between the **provable 0.5** and the **needed 1.0**, and the measurement
sits inside it:

| D | T_D | P_D | (T+P)/D | > 1? | > 0.5? |
|---|---|---|---|---|---|
| 32 | 36 | 8 | 1.375 | ✓ | ✓ |
| 64 | 91 | 8 | 1.547 | ✓ | ✓ |
| 128 | 171 | 8 | 1.398 | ✓ | ✓ |
| 256 | 319 | 8 | 1.277 | ✓ | ✓ |
| 512 | 654 | 16 | 1.309 | ✓ | ✓ |

Reproduced independently; consistent with the reported `(T₅₁₂, P₅₁₂) = (654, 16)` exactly.

**So the single remaining gap is sharper than "prove `T_D ≥ c·D` for some `c > 0`".** It is:

> prove `T_D + P_D > D` for all `D` — equivalently `T_D ≥ (1 − o(1))·D`.

That is a specific, falsifiable target, and it is the *right* one. Proving `c = 0.6` would be progress on
the constant but would **not** close the barrier; proving `c = 1` would.

## What the provable 0.5 buys

It already rules out the most tempting diagonalisation attempt: a *fixed-width* edge argument relabelled
along the diagonal. If someone tried to slide `D` with `t` using the light-cone fact alone, the bound
`T_D + P_D > D/2` shows the window is still filling at that rate — half the needed margin, and provably so.
The remaining factor of 2 is where any real work must go.

## Not established

`Y_t = 1` infinitely often (the density statement about the centre), bounded gaps, 3A, `CQ01Empty`,
`Q01Gap`, `Problem1`, and any rate beyond "infinitely often". The corollary remains a **row-statistics**
statement about fixed offsets, not about the centre.

## Two things from the report I want to keep

- **The falsifiable prediction** — six of the sixteen four-cell words (`0011, 0101, 0110, 1000, 1010, 1110`)
  never appearing in the eventual edge texture out to offset 509. That is a claim that can be checked
  against a larger offset and would distinguish "the edge is periodic" from "the edge is restrictive".
- **The inward-moving mechanism.** Everything here supplies words at fixed offsets from a frame that
  recedes at one cell per step. A mechanism travelling *toward* the centre, or a block that reproduces
  itself at fixed distance from the centre, would be a genuinely different source — and the `Δc` identity
  (`c_{t+1} ⊕ c_t = x_t(−1) ⊕ x_t(1) ⊕ (c_t ∧ x_t(1))`) is the only candidate I know of that reads the
  centre symmetrically rather than from one side.
