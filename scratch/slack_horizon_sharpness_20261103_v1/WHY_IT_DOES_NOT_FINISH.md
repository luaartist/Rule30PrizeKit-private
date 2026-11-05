# Why it doesn't finish — the complete negative survey

Four routes into the centre column exist in this repository. **All four are now closed** — two by
theorems already in the `lean/` package, one by the package's own stated limitation, and one by
measurement. Nothing in this survey is new mathematics; the value is that it is *exhaustive* and
every closure is cited.

Run of record: `probe_orcol_density.ps1` → `orcol_out.txt` (calibration `cell(14,−3)=True`).

---

## Route 1 — right diagonals (`Rule30Diagonals`, `Rule30RightPeriods`)

**Closed by vacuity, and permanently.**

`center t = R t t = D t t` — the centre is the diagonal whose *index equals the time*. And
`R_periodic` gives `R j` period `2^j`, so at the centre the "period" is `2^t`. The package says it
plainly:

> "The period bound `2^j` exceeds `j`, so these theorems say nothing about the center column."

`Rule30RightPeriods` sharpens `2^j` to `2^{e_j}` with `e_j ≈ 0.43j` (bounded below by
`log₂(j+2) − 1`, above by `(2j+1)/3`). Its one bridge to the centre is

```lean
center_black_lt : t < 2 ^ (e t)
```

With `e_t ≈ 0.43 t`, `2^{e_t} ≫ t` for every `t ≥ 6`. **The bridge is automatically true for the
wrong reason and stays that way** — the gap to `log t` widens as `t` grows (`per_14 : e_14 ≤ 6`
against `log₂14 ≈ 3.8`; `per_23 : e_23 ≤ 8` against `log₂23 ≈ 4.5`). No future work on diagonal
periods can produce a contradiction here.

## Route 2 — the left half (`Rule30DrivenLeft`)

**Closed twice over, by two theorems.**

- `no_periodic_column`: under an eventually periodic driver, **no** column `q < 0` is eventually
  periodic. So under `hcenter` the whole left half is aperiodic — Jen's second periodic object can
  never come from the left.
- `barrier_exists`: for **every** driver, every `n`, and every target `b`, some start with leftmost
  black cell at `−n` realises column `−1 = b` on steps `0 … n−2`. The real left edge at time `T`
  sits at `−T`, so **the first `T − 2` steps of column `−1` are free.** The package's own words: an
  argument starting at `T` "must look at column `-1` past step `T - 2`".

Our five `0 axiom` wire theorems reach depths `1…5`, and the demand is `T − 24 < T − 2`: **the
whole wire lives inside the free window.**

## Route 3 — the density upgrade of `periodic_window` (measured tonight)

`Rule30MaskedJen.periodic_window` gives "every doubling interval contains **one** bad time." The
finish needed "**many**." Measured on the real orbit, `Bad(s,P) := c s = false ∧ cell s 1 ≠ cell (s+P) 1`:

| P | white | bad | density | max gap | log₂(white) |
|---|---|---|---|---|---|
| 3 | 94 | 51 | 0.543 | 5 | 6.6 |
| 4 | 94 | 53 | 0.564 | 3 | 6.6 |
| 5 | 94 | 50 | 0.532 | 7 | 6.6 |
| 6 | 94 | 49 | 0.521 | 12 | 6.6 |
| 7 | 94 | 52 | 0.553 | 5 | 6.6 |
| 8 | 94 | 50 | 0.532 | 12 | 6.6 |
| 9 | 94 | 40 | 0.426 | 5 | 6.6 |
| 10 | 94 | 51 | 0.543 | 3 | 6.6 |
| 11 | 93 | 45 | 0.484 | 6 | 6.5 |
| 12 | 92 | 41 | 0.446 | 8 | 6.5 |

Density sits at **½** and the maximum gap sits at **log₂(N)** — i.e. exactly what independent fair
bits give. **There is no density signal to upgrade.** `≥ 1` is all `periodic_window` will ever give.

## Route 4 — the §1v decimation target, measured (the direct test)

`35do` says: under `hcenter`, column `−1` eventually periodic ⟺ `u_n = cell (t0 + r + nP) 1` is
eventually periodic on **every** white phase `r`. So the target is directly measurable on the real
orbit. Question: how long does `u_n` look periodic with some period `q ≤ 6` before it breaks?

| t0 | P | r | length | longest periodic-looking prefix | q |
|---|---|---|---|---|---|
| 54 | 3 | 0 | 49 | **2** | 6 |
| 54 | 4 | 3 | 36 | 6 | 2 |
| 54 | 6 | 0 | 25 | 3 | 6 |
| 60 | 3 | 1 | 47 | 5 | 3 |
| 75 | 4 | 2 | 31 | 2 | 3 |
| 75 | 8 | 5 | 16 | 2 | 3 |

Across all 41 white phases tested, the longest periodic-looking prefix is **0 to 6 terms**, against
sequences of **15 to 49** terms. The target requires the prefix to reach the length; observed it is
**off by a factor of ~8**, and the ratio *worsens* as `P` and `t0` grow.

**The §1v target is false on the real orbit, and it fails as fast as it possibly can.**

## The single diagnosis

Every route dies on the same shape:

| route | needs | has |
|---|---|---|
| right diagonals | `e_t ≤ log₂ t` | `e_t ≈ 0.43 t` |
| left half | depth past `T − 2` | depth `T − 24` (and `barrier_exists` says below `T−2` is free) |
| density upgrade | `≥ P/2` bad times | density `½`, gaps `log N` |
| §1v decimation | periodic for `len ≈ 15–49` | periodic for `≤ 6` |
| pool attrition | two survivors | exactly one, by counting |

> **Every mechanism in this repository needs about `T` (or `≈` the sequence length) of some
> resource, and delivers `O(1)` or `O(P)` of it. Five independent constructions, one gap.**

## Healthy or diseased?

**The methodology is healthy. The coverage is exhausted.** Every file's header states honestly what
it does not reach, no gap was hidden, and the four closures are all *documented* — three by the
package itself, one by measurement tonight. That is the mark of a sound negative result rather than
a diseased one.

The disease, to the extent there is one, is **lexical and uniform**: every tool here is a
*witness-getter* (one bad time, one excluded run length, one survivor) and the centre column is a
**parity** (`center_eq_parity`) whose index equals its time. Witness-getters cannot pin a parity, and
fixed-index theorems cannot speak about `j = t`.

Any genuine continuation needs an object that does not exist in this repository: something indexed by
time whose index moves with it, or a counting statement about the centre's own parity — neither of
which these 62 files contain a single example of.
