# From the local identity to an unbounded occurrence theorem

`edge_occurrence.py` → `eo_certificate.json` (`--tmax 3000 --dmax 512`, run ≈ 0.8 s).

## Where the identity stops

`ORACLE.md` proved, exhaustively over 32 neighbourhoods and over 801 rows:

```
Y_t := 1{c_t = 0, c_{t+1} = 1, c_{t+2} = 0}
    <=> (x_t(-2), x_t(-1), x_t(0), x_t(+1)) in {0100, 1001}
```

That is a predicate on a four-cell window of the **current** row. No amount of staring at it yields a
statement about infinitely many `t`: the identity is local and static, and "returns" is global and
temporal. Something has to supply the dynamics. This file supplies it from the only rigid part of the
system, the left edge.

## The route: anchor the frame at the edge

`Rule30Jen` already proves the two facts needed:

```lean
cell_eq_false_of_lt : p < -(t : Int) → cell t p = false     -- nothing left of the edge
cell_left_edge      : cell t (-(t : Int)) = true            -- the edge cell is black
```

Define the edge-anchored frame `D_t(d) := cell t (d − t)`, so `d` counts cells rightward from the
leftmost black cell. Then `D_t(d) = false` for `d < 0`, and substituting `p = d − (t+1)` into
`cell (t+1) p = rule (cell t (p−1)) (cell t p) (cell t (p+1))` gives

```
D_{t+1}(d) = rule (D_t(d−2)) (D_t(d−1)) (D_t(d))
```

**with no `t` on the right-hand side.** The edge frame obeys an autonomous recursion.

**Connector** (S0): this recursion agrees with the full lattice on every compared cell —
`0 disagreements over 400×41`. The first rows, offsets 0–20:

```
t= 0  100000000000000000000
t= 1  111000000000000000000
t= 2  110010000000000000000
t= 3  110111100000000000000
t= 4  110010001000000000000
t= 5  110111101110000000000
t= 6  110010000100100000000
```

## The theorem

> **Theorem.** For every `D` the sequence `t ↦ (D_t(0), …, D_t(D))` is eventually periodic.
> There are `T_D`, `P_D` with `P_D > 0` such that `D_{t+P_D}(d) = D_t(d)` for all `t ≥ T_D`, `d ≤ D`.
>
> *Proof.* By (i) the state `s_t = (D_t(0),…,D_t(D))` determines `s_{t+1}` through the fixed map
> `F(x)_d = rule(x_{d−2}, x_{d−1}, x_d)` (with `x_k = 0` for `k < 0`). So `s` is an orbit of a
> deterministic map on the finite set `{0,1}^{D+1}`; some `s_i = s_j` with `i < j` by pigeonhole, and
> from there the orbit cycles. ∎

This is the same finite-state step that `Rule30Jen.pigeonhole` and `between_periodic` already use, so
the proof needs no new machinery — only the reindexing, which S0 checks numerically.

Measured `(T_D, P_D)`:

| D | 1 | 3 | 8 | 16 | 32 | 64 | 128 | 512 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `T_D` | 1 | 2 | 2 | 16 | 36 | 91 | 171 | 654 |
| `P_D` | 1 | 2 | 4 | 4 | 8 | 8 | 8 | 16 |

The computed `(T_D, P_D)` is then checked as an *equation*, not just as a repeated state: at `D = 512`,
`D_{t+16}(d) = D_t(d)` holds with **0 violations** for every `t ∈ [654, 702]` and every `d ≤ 512`. That
is 49 × 513 = 25,137 cell equalities, each one a place the claim could have failed.


> **Corollary (unbounded occurrence).** Let `W` be a word of length `L` and `d ≥ 0`. If for some
> `t₀ ≥ T_{d+L−1}` the block `(D_{t₀}(d),…,D_{t₀}(d+L−1))` equals `W`, then `{t : that block = W}`
> is infinite.

Because a projection of an eventually periodic sequence with period `P` is eventually periodic with
period `P`, **one** full-width computation certifies every offset: at width 512 the cycle is
`T* = 654, P* = 16`.

## What the corollary buys, concretely

For each four-cell word, the offsets (out of 510) at which it occurs infinitely often:

```
  0100   [3, 11, 18, 22, 24, 29, 31, 34, 35, 36] ...   (n=238)   <- the identity's word
  1001   [1, 6, 9, 10, 12, 13, 19, 23, 27, 30] ...      (n=233)   <- the identity's word
  1011   ...                                            (n=240)
  0011   NONE        0101  NONE        0110  NONE
  1000   NONE        1010  NONE        1110  NONE
```

So **the two words of the local identity occur in infinitely many rows** — at 238 and 233 distinct
fixed offsets from the left edge. That is the unbounded occurrence theorem, obtained from the
identity's vocabulary plus the edge's rigidity.

A side observation worth recording because it is falsifiable: six of the sixteen four-cell words
(`0011, 0101, 0110, 1000, 1010, 1110`) never occur anywhere in the eventual edge texture out to
offset 509. The edge is not merely eventual-periodic, it is *restrictive* — and that restriction is a
checkable prediction for any wider computation.

**Verification (S4), against lattice rows rather than the recursion** — 9 predicted repeats, each at a
position one period further left:

```
t= 654  position   -651  block 0100  ok
t= 670  position   -667  block 0100  ok
t= 686  position   -683  block 0100  ok
...
t= 782  position   -779  block 0100  ok
every predicted repeat holds : True
```

A separate check at the minimal offset shows the true local period is 2, not 16 (`P*` is conservative
because it is inherited from the full width): blocks at offset 3 are `0100` at `t = 2, 4, 6, 8, …`,
each one cell further left than the last.

## The boundary, measured rather than asserted

The occurrences **march left**: offset `d` is position `d − t`, so a repeat one period later sits `P*`
cells further left. The provable supply of the word is a wave *leaving* the centre at one cell per
step. That is why it says nothing about `Y_t`, which is the same word read at the centre, offset
`d = t` — a target that moves away at exactly the speed the wave travels.

S3 turns that into a number. Certifying offset `D` costs `T_D + P_D` time, and the cost ratio
`(T_D + P_D)/D` settles at ≈ 1.3 and stays there:

| D | 16 | 32 | 48 | 64 | 128 | 512 |
|---|---:|---:|---:|---:|---:|---:|
| `(T_D+P_D)/D` | 1.250 | 1.375 | 1.646 | 1.547 | 1.398 | **1.309** |

The budget at time `t` is `t` steps. The centre demands offset `D = t`, which at this ratio costs
`1.3·t > t`. **The requirement is never within budget**, and no amount of extra computation fixes it:
adding time moves the centre further out at the same rate as the certification cost. So the fixed-`D`
argument cannot be diagonalised, and the corollary stays a statement about rows.

Two caveats kept explicit: the ratio is *measured*, not proved monotone (that monotonicity is the one
remaining gap in this step); and `dmax = 512` means nothing is claimed about offsets beyond 509 —
censored, not infinite.

## What is established

| # | statement | status |
|---|---|---|
| 1 | the edge recursion equals `cell t (d − t)` on all compared cells | connector, 0 disagreements over 400×41 |
| 2 | for each `D`, `t ↦ (D_t(0..D))` is eventually periodic | **theorem** (finite-state), `(T_D,P_D)` tabulated to `D=512` |
| 3 | `0100` occurs in infinitely many rows: 238 distinct fixed offsets | **corollary**, from 2 + a witnessed occurrence |
| 4 | `1001` likewise: 233 offsets | **corollary** |
| 5 | six of sixteen 4-cell words never occur in the edge texture out to offset 509 | measured, falsifiable |
| 6 | the predicted repeats hold in lattice rows | verified end-to-end |
| 7 | cost ratio `(T_D+P_D)/D ≈ 1.3`, so the centre is out of budget | measured barrier |

## What is not established

- **`Y_t = 1` infinitely often.** This is the centre-column statement, and item 7 is the reason this
  route cannot reach it. Passing from "infinitely many rows contain the word" to "infinitely many
  rows contain it at the centre" *is* the density statement about the centre column.
- **Bounded gaps in the centre column, `3A`, `CQ01Empty`, `Q01Gap`, `Problem1`.** None of them are
  touched; an occurrence theorem about the edge says nothing about eventual periodicity.
- **How often** these occurrences happen, beyond "infinitely often". No rate is claimed.

## What would actually upgrade this

1. **Prove the cost ratio monotone** (or `T_D ≥ c·D` for an explicit `c > 0`). That would close item 7
   into a theorem: *no fixed-width edge argument can reach the centre column*. Cheap to state, and
   it is the honest form of "this route is exhausted".
2. **A second, centre-inward mechanism.** The edge supply is a wave moving away. Anything that moves
   *toward* the centre at bounded speed, or a self-reproducing block at a fixed offset from the
   centre, would be a genuinely different source. That is the thing to look for next.
3. **Density, done properly.** Any statement of the form "the centre block equals `0100` with
   positive frequency" subsumes everything here and is not reachable from the edge.

The relation to the earlier work: the row census in `FRESH_HOLDOUT` and S7 of `CQ_PROBES` found
`101/111/010` present in ≈ 99.9% of rows and asked why that number was never zero. This theorem
supplies the mechanism for the "never zero" part — the word recurs at 238 fixed offsets, periodically
in `t`, so rows containing it can never run out — and it also shows why that mechanism does *not*
explain per-row incidence: the supply is anchored to a moving frame and is word-specific (six words
never appear there), so it constrains a diagonal family of positions, not the row as a whole.



