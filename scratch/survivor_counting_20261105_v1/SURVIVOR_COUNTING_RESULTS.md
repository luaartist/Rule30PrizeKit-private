# Survivor counting & spacing — the zeta hypothesis, tested

Probe: `probe_survivor_counting.py`. Definitions taken verbatim from
`Wolfram-30-Notes/notes/strategy-tests/strategy_tests.py`, so this is the **same survivor** as the
strategy-comparison note: `Psi empty k = row0[k] = recon aPsi k 0`.

Date: 2026-11-05. Depth 300,000. Nothing here changes the status of `CQ01Empty`.

## The target, stated precisely

For `B(N) = #{1 ≤ k ≤ N : Psi(empty)(k) = 1}`, `CQ01Empty` is exactly `B(N) → ∞`. Any proved
`B(N) ≥ c log N` or `B(N) ≥ c N^α` (`c > 0`, `α > 0`, all large `N`) would close the milestone. The
question tested here is whether the survivor's counting and spacing statistics are *structured*
enough for such a law to be proved from them.

## Result: the statistics are iid Bernoulli(½), to measurement precision

Survivor at depth 300,000: **150,164 black cells, density 0.500547.**

### C1 — the exponent is 1

```
log-log fit, N = 1000 … 300000:   alpha = 0.9981,  c = 0.5118
```

`B(N) ≈ 0.512 · N`. Linear growth, no correction needed.

### C2 — the log bound holds with enormous slack

```
min over sampled N of  B(N)/log N  =  76.15
```

So `B(N) ≥ 76 log N` throughout. Both sufficient inequalities hold empirically, with room to spare.
**The counting target is not the obstacle.**

### C3 — the gap law is exactly geometric, with NO repulsion

Black-gap counts vs the iid lattice prediction `P(gap = g) = 2^{-g}`:

| `g` | observed | iid expected | ratio |
|---|---|---|---|
| 1 | 75,064 | 75,081.5 | **1.000** |
| 2 | 37,787 | 37,540.8 | 1.007 |
| 3 | 18,602 | 18,770.4 | 0.991 |
| 4 | 9,397 | 9,385.2 | 1.001 |
| 5 | 4,604 | 4,692.6 | 0.981 |
| 6 | 2,368 | 2,346.3 | 1.009 |
| 8 | 575 | 586.6 | 0.980 |
| 10 | 147 | 146.6 | 1.002 |
| 11 | 74 | 73.3 | 1.009 |

**Ratio 1.000 at `g = 1`.** That is the decisive number for the zeta hypothesis: Montgomery's
prediction has `g(s) ≈ (π²/3)s² → 0` as `s → 0`, i.e. **strong suppression of small gaps**. The
survivor shows *none* — adjacent blacks occur at exactly the iid rate.

### C4 — autocorrelation is zero at every lag

Normalised `C(h) = corr(x_k, x_{k+h})` on the indicator sequence:

| `h` | 1 | 2 | 3 | 5 | 10 | 20 | 50 | 100 | 200 |
|---|---|---|---|---|---|---|---|---|---|
| `C(h)` | −0.0013 | 0.0000 | −0.0012 | −0.0041 | −0.0011 | +0.0029 | +0.0029 | +0.0006 | +0.0005 |

**`|C(h)| < 0.005` at every lag up to 200.** No short-range, no long-range structure. This is the
Montgomery-style pair-correlation quantity, and it is a delta function at `h = 0`.

### C5 — density is stationary across the whole range

| window | density |
|---|---|
| 1–37,500 | 0.502667 |
| 75,001–112,500 | 0.502747 |
| 112,501–150,000 | 0.497920 |
| 187,501–225,000 | 0.499227 |
| 262,501–300,000 | 0.502907 |

Spread 0.4979–0.5029, i.e. ±0.3 % of ½, with no trend.

### Control

Three iid `Bernoulli(½)` sequences, same statistics: `alpha = 0.988, 1.002, 0.992`;
`P(gap=1) = 0.4977, 0.4985, 0.5015`. **The survivor sits inside the iid control range.**

## The lattice caveat, handled

Integer supports cannot produce a gap below 1, so `s = gap/mean_gap` has minimum `1/mean_gap ≈ 2`.
The Montgomery form `g(s) ~ (π²/3)s²` is a *continuous-support* statement; on a lattice the region
where it differs from a constant is partly unreachable by construction. That is why C3 compares
against the **exact discrete prediction `2^{-g}`**, not a continuous curve. The comparison is
lattice-correct, and it still shows no repulsion.

## What this establishes

| hypothesis | verdict |
|---|---|
| white/black cells show zeta-like **gap repulsion** | **REFUTED** — `ratio = 1.000` at `g = 1` |
| zeta-like **pair correlation** (`g(s)` non-trivial) | **REFUTED** — `C(h) < 0.005` at all lags |
| a **counting law** `B(N) ≥ cN^α` holds | **TRUE with `α ≈ 1`, `c ≈ 0.51`** — but it is the iid law |
| the counting target `B(N) → ∞` is reachable | **empirically satisfied, 76× slack on the log bound** |

**So the counting route is not blocked by the data — it is blocked by the absence of structure in the
data.** The law that holds is `B(N) ~ N/2`, which is the law an iid fair coin satisfies. Proving it
for a deterministic sequence means proving pseudorandomness at the level of indicator statistics,
which is at least as hard as the original problem and gives no lever the existing machinery lacks.

This is the **third independent instance** of the same pattern in this project:

| domain | statistic | iid-null verdict |
|---|---|---|
| pool refinement | survivor position, deficit | indistinguishable from iid bits |
| `orCol` density / gaps | bad-time density, max gap | density ½, gaps `log N` |
| survivor indicator (this probe) | `α`, gap law, autocorrelation | `α ≈ 1`, `2^{-g}`, `C(h) ≈ 0` |

## The useful residue

1. **`EC-ZETA-REPULSION`** — the zeta analogy predicts suppressed small gaps; the measured ratio at
   `g = 1` is 1.000. Any future proposal invoking Riemann-zero statistics must survive this number.
2. **`EC-COUNTING-IS-IID`** — `B(N) ≥ cN^α` is provable-in-principle from a statistic the survivor
   shares with an iid coin. Since the statistic is not Rule-30-specific, a proof through it would not
   be a proof about Rule 30.
3. **Why the distraction is tempting**: `B(N)/log N ≥ 76` looks like strong evidence of abundance. It
   is — but abundance is not structure. `0.5N` black cells with geometric gaps is exactly what
   randomness gives, and randomness is the thing we cannot model.

## What would still work

The counting target survives as a *target*; what fails is proving it from gap statistics. A route
that could work needs a **structural** lower bound — something like "each `010` forces a black cell at
`K+4`" (kernel-checked) together with a **guarantee that `010` recurs**. That is precisely the
`Unbounded010` obligation, and it is where this probe sends you back to. **Statistics are exhausted;
the recurrence argument is not.**

## Note on the two events

`s = 146` (start of the 3/5-gap regime) and `s = 153` (break of the period-7 stretch) remain
separate reported events with no proved causal link, as the vessel proposal's §3 records. Nothing in
this probe bears on either.

## Status

- **`CQ01Empty` unchanged.** Open: `Unbounded010` for `aPsi` or the gate driver.
- Probe and this report in `scratch/survivor_counting_20261105_v1/`.
- The zeta-spacing hypothesis is **refuted for this survivor at this depth**, with the exact number
  that refutes it.