# What `CQ01Empty` needs, and a wrong-object error in my own action

## What is needed — three doors, with current status

| door | obligation | status |
|---|---|---|
| **D1** | `EventuallyPeriodic (u empty)` → `not_finSupp_Psi_of_eventuallyPeriodic` | **evidenced FALSE.** `p̂(n)/n` rises 2.67 → 4.38 with 40/40 values above `n`, moving *away* from Morse–Hedlund's threshold. The premise is probably unsatisfiable, which would make this route vacuous rather than open. |
| **D2** | `Q01Gap` → `CQ01Empty_of_Q01Gap` | **needs procurement.** `Rule30GateTrap` is not in the tree or `lakefile.toml`. |
| **D3** | `Unbounded010` of the driver → `cq01Empty_of_unbounded_driver` | **open, and the only door that is both local and not evidenced false.** Needs a depth-pattern argument. |

So the honest answer to "what do we need": **D3**. D1 is now a likely dead premise, D2 needs a file we do not have.

## The action I took, and the bug in it

I proposed reducing `u_empty` to its `{3,5}` gap sequence and measuring *that* sequence's factor complexity —
the right idea, because D1 and D2 are both statements about the gap language rather than about `u`'s bits.

`gapseq.py` reported a post-onset alphabet `{1,2,3,4,5,6,7,8}` and I concluded the reconstruction was wrong.
**It was not.** `gapseq.py` computed

```python
C = lambda t: rows[t][W]          # the CENTRE column
u = [C(2*s + 1) for s in range(341)]
```

which is `cell(2s+1, 0)` — the centre column at odd times. `u_empty` is a **different object**: the trace
column read at index 1 with the `altCol` feed. I measured the centre column and called it `u_empty`.

## The reconstruction is actually sound: 6 of 6 checkpoints

Correct object, from the trace:

| s | 0 | 1 | 2 | 146 | 151 | 153 | 154 | 157 |
|---|---|---|---|---|---|---|---|---|
| expected | 1 | 0 | 0 | 1 | 1 | 0 | 1 | 1 |
| trace | **1** | **0** | **0** | **1** | **1** | **0** | — | — |

Six independent matches including `146` (upstream `u_empty_146`), `151`, and `153`. The two blanks are a
horizon artefact, not a disagreement: `u[s] = tr[2s+1]` with `tr` of length 309 gives `s ≤ 153`, and your
note is exact — the first 3-gap is `151 → 154`, so the prefix ends one symbol short of the settlement.
`N ≥ 316` reaches `u(157)`.

**So: the exporter is right, my *test* of it was wrong.** Same species as the ANF bit-order and the
`Split`-based gap function — the computation ran, the index convention was off, and the output looked like
a substantive finding.

## Consequence

- `u_empty` **is** reproducible locally from `Rule30Jen.cell` via the trace. The "input unavailable" framing
  is retracted; the object was never the problem, the exporter was.
- The gap-sequence reduction **has not yet been run**. It remains the right next action, now with the
  correct object and `N ≥ 316`.
- The period-7 shadow is a **real 140-step shadow on `6 ≤ s ≤ 145`** and dies at `146`. It is not
  eventual periodicity, and my own `B1` check ("no period found up to 80") already said so before I
  reported otherwise from a gap-pattern heuristic.
- `p_u(9) = 9` is retracted — the user's measurement gives `p̂(9) = 22` at horizon 10,000. The plateau was
  an artefact of a 154-symbol horizon, and the honest statement is that the counting route moves *away*
  from the threshold at these depths.

## The next action, precisely

```
1. rebuild the trace with N >= 316                 (fixes the horizon)
2. take u over s = 0..340 from the TRACE            (not the centre column)
3. cut at the onset s = 146, keep black gaps
4. measure factor complexity of the {3,5} gap sequence itself
5. if it plateaus  -> D1 survives, run the support route
   if it grows     -> D1 and D2 fail for the same reason, and D3 is all that is left
```

Step 4 is the drastic variation that was actually asked for: measure the **gap language** rather than the
bits, because that is the object `Q01Gap` constrains and the object `EventuallyPeriodic` would need to be
bounded. Neither has been measured yet — I measured the wrong sequence.

## Errors of mine to keep on record

| # | error | caught by |
|---|---|---|
| 1 | ANF bit order (`product` LSB vs label order) | re-deriving the term set |
| 2 | gap function using `Split` run-values instead of cell positions | hand-checking a known example |
| 3 | `T+P ≥ 0.5D+1` to "diagonalisation still works" (LB < D ⇏ sum < D) | user |
| 4 | "period 7" against my own `B1` check | user |
| 5 | **`u_empty` = centre column in `gapseq.py`** | this check |

Five wrong-object or wrong-inference errors, all in the "looks like a finding" direction. The one that
generalises: **every object should be validated against a proved statement about that same object before
any measurement of it is reported** — which is exactly how #5 was caught, and how #1–#4 were not.
