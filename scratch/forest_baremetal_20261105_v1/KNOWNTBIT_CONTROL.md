# Known-bit control: the 0.7682 was `c_t`, not future information

`knownbit.py`. Cone guard fixed to `W ≥ T + r` (`W = 862`, `T = 802`, `r = 50`) — the earlier runs used
`W = T`, which under-protects because the trees read a spatial window, not just the centre.

**One consistent ledger**, resolving the earlier mismatch:

```
LEDGER  train=201 pos=18 (0.0896)   test=301 pos=37 (0.1229)
```

The two figures were train and test, not two runs — but that was never stated and should have been.

## The control

Every positive of `Y_t = 1{c_t=0, c_{t+1}=1, c_{t+2}=0}` has `c_t = 0`, so `s_t = 1 − c_t` discriminates
with no prediction at all. With `q = P(c_t = 1 | negative)`:

```
A0  known-bit  1 - c_t :   q = 0.4962   AUC = 0.7481   formula 0.5 + q/2 = 0.7481
```

**The formula matches to four decimals.** The known bit alone scores **0.7481**.

## Every arm, on the same rows

| arm | TRAIN | TEST | **TEST restricted to `c_t = 0`** (170 rows, 37 pos) |
|---|---|---|---|
| A0 known-bit | — | 0.7481 | undefined (constant 1 — carries nothing by construction) |
| A1 7 trees static | 0.5841 | 0.4700 | 0.4777 |
| A2 res + 7 trees | 0.8746 | **0.7287** | **0.4615** |
| A3 A2 + reset each step | 0.8306 | 0.7555 | 0.5147 |
| A4 res only | 0.8437 | 0.7154 | 0.4351 |

## Three separate conclusions, all negative

**1. The composite is at or below the trivial baseline.** A2 scores **0.7287** on the full test; the
known bit alone scores **0.7481**. My earlier 0.7682 was within the band the known bit already explains.
The "predictive" claim is withdrawn.

**2. Conditional on `c_t = 0`, everything is chance.** 0.4777 / 0.4615 / 0.5147 / 0.4351 — A1 through A4
all sit inside noise around 0.5. **There is no future information.** Once the known bit is removed, the
composite predicts nothing about `c_{t+1}, c_{t+2}`.

**3. Memory contributes nothing.** A3 (reservoir zeroed every step, same budget) scores **0.7555**, which is
**higher** than A2's 0.7287. Destroying all retained state does not hurt. So the reservoir's memory is not
doing the work in any arm, and the "faded memory gives it a sequence" story is refuted too.

## What this means for my previous message

The claim "the composite recovers future centre values from the past, at 5.28 SE from chance" is
**withdrawn in full**. It was the known bit `c_t = 0`, which the label contains by construction. The
correct statement of what I measured is:

> the composite discriminated `010` at AUC ≈ 0.73–0.77 on held-out rows, but no better than the trivial
> rule `1 − c_t`, and conditional on `c_t = 0` it was at chance; the reservoir's state contributed nothing,
> as a reset-every-step ablation matched or beat it.

That is a null result, properly controlled — and it is the *fifth* time this session that a number survived
inspection only until the right baseline was computed.

## The debug-window claim is also weakened

The sensitivity counts (1–13 features per tree per row) were measured with `W = T`, i.e. on partially
boundary-contaminated rows. They need re-measuring on the corrected cone before "locally 1–13 dimensional"
is stated as anything. The architectural story was a candidate mechanism; the reset ablation — the one
control that could have supported it — refutes the memory half of it.

## What still stands

- The forest is injective on sampled rows (sound cone, 502 rows) and **seven trees suffice** for that.
- The forest does **not** classify `010` on new rows (A1 TEST 0.4700, `c_t=0` restricted 0.4777).
- The composite's apparent held-out performance is **entirely** the known bit.
- No memory advantage, no future prediction, no component attribution to rescue.

`CQ01Empty`, `Q01Gap`, 3A: unchanged.
