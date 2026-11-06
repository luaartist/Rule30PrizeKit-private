# Reservoir × forest — what actually bleeds through

`res_forest.py`. Faded-memory reservoir (pole `p = 33/40`, matching `Rule30FadedMemoryReservoir`), dim 64,
sparse W rescaled to spectral radius `p`, random fixed projection into the forest's 100 features, forest mean
as readout. Coupling is deliberately inexact: random W, random projection, optional readout feedback. 401
Rule 30 rows, 36 centre `010` triples.

## Measured

| feedback | distinct reservoir states | distinct reads | read period | corr(read, centre) | AUC(read, `010`) |
|---|---|---|---|---|---|
| 0.0 | 401/401 | 389 | None | **+0.3365** | **0.379** |
| 0.15 | 401/401 | 379 | None | **+0.4842** | **0.319** |
| 0.4 | 401/401 | 331 | None | **+0.4850** | **0.390** |
| 0.8 | 401/401 | 235 | None | +0.3910 | 0.413 |

1-NN on reservoir state alone: precision 0.077, recall 0.091, **base rate 0.090** — the state carries no
`010` information by nearest-neighbour.

## What this establishes

**1. The composite carries information neither part carries alone.** The forest alone gave 0.506 agreement
with the centre (chance). Reservoir + forest gives a correlation of **+0.485** with the centre column at
feedback 0.15–0.4. That is the bleed: coupling two individually-blind components produces a readout that
tracks the input.

**2. The discrimination is real and sign-consistent, not multiplicity.** AUC is **below 0.5 in all four
conditions** (0.319–0.413), unselected. With `n₁ = 36`, `n₂ = 365`, `SE(AUC) ≈ 0.05`, so 0.319 is ≈3.6 SE
from chance and 4/4 agree in sign. This is unlike the M5 tree result (0.6616, a best-of-400 artifact) —
there is no selection here, so the effect is not a multiplicity ghost.

**3. But the mechanism is input memory, not structure found.** The reservoir's state is a faded trace of the
input, so the readout correlates with the centre *because* the centre is the input. And `010` at position
`i` requires `c(i+2) = 0`, so a readout that tracks the centre anti-correlates with `010`. The 1-NN result
confirms the state itself does not encode the predicate (precision ≈ base rate).

**So the honest reading of the bleed:** a genuine information channel exists — `reservoir → projection →
forest → readout` transmits centre-column content at correlation ≈0.48 — and it is *derived from memory of
the input*, not from the forest partitioning Rule 30 in any meaningful way.

## Why this matters even so

This is the first time in this line of work that a **composite of two blind parts produced a non-chance,
multiplicity-clean signal**. It changes the shape of the question from "can the forest be a bridge" (no) to
"what can be made to bleed through a composite, and can the bleed be forced to depend on the *right*
object". The reservoir is the part doing the work: it is the only component with memory, and memory is what
lets a per-row readout track a *sequence*.

An obvious next probe, not run: replace the centre-column input with the **reconstruction column** (or
`u empty` if it can be obtained), and ask whether the same coupling bleeds anything about `010` at
*reconstruction* time rather than at row time. If the bleed persists with the right input, it becomes worth
chasing; if it vanishes, the channel is input-specific.

## What it does not do

No progress on `CQ01Empty`, `Q01Gap`, or 3A. A correlation between a readout and the centre column is not a
theorem about recurrence, and input memory is not a bridge. But it is a live channel, not a closed door, and
it was found by running an inexact composite rather than by proving one impossible.
