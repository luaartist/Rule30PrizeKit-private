# Window-shop bench — closure hypotheses

Date: 2026-11-03
Base: `seam-exploration` @ `f43ac85` (module `§1v` complete, 35db–35dp, 0 `sorryAx`, 0 `Classical.choice`)
Companion: `Hypotheses.lean` — every hypothesis below is stated there with `sorry`. That file is a
**bench**, not a result. `sorry` is the point: it lets a hypothesis be stated, type-checked, and
compared against the module before anyone spends a night proving it.

## The structural fact that constrains every candidate

The module already contains an unconditional law:

```
bandAgree_imp_add_twenty_five_lt : BandAgree W t u → t < u → 54 ≤ u → W + 25 < u
```

and its corollary `not_periodicCenterSub25Witness : ¬(∃ W t u, BandAgree W t u ∧ u ≤ W + 25)`,
which holds with **no hypotheses at all**. Consequence, and it kills the obvious moonshot:

> Any hypothesis of the form "periodicity forces rows to agree past width `u − 25`" is
> **immediately self-defeating**: it would make `hcenter` false by an already-proved theorem. Such a
> hypothesis is not a new lever — it *is* the target, restated.

So the bench must not contain "force agreement past the threshold". The remaining openings are laws
about **a single point** (the pool survivor), about **complexity**, or about **rank**. Perplexity's
survey (2026-11-03) agrees: no known result improves on Jen's adjacent-column barrier, and the two
genuine openings are a centre-specific complexity bound or an algebraic argument converting the
diagonal rigidity into a contradiction.

## Bench

| id | hypothesis | shape | why it might close | kill criterion | status |
|---|---|---|---|---|---|
| H1 | `survivor_law` | `hcenter` forces a structural property `Q` on the unique pool survivor, and `Q` is impossible | §1t showed the pool collapses to one point; a law about that *point* is not implied by the rigidity law | if `Q` is equivalent to `¬hcenter`, it is a restatement | stated, `sorry` |
| H2 | `false_phase_complexity` | on a false phase, `n ↦ cell (T+r+nP) 1` has factor complexity `p(n) > n` for some `n` unless it is e.p. | this is exactly the decimated form of 35do; Morse–Hedlund turns complexity into eventual periodicity | needs a complexity *lower* bound nobody has | stated, `sorry` |
| H3 | `rank_deficiency` | a GF(2) rank inequality over the diagonal-agreement matrix, contradicting the `u−25` rigidity | Perplexity calls this "the most concrete algebraic avenue" | the OR term is nonlinear, so agreement is not linear over GF(2) without a new bridge | stated as a `def`, no proof attempted |
| H4 | `one_free_bit` | if the centre block has exactly one false phase, column `−1` is eventually periodic | one free residue class per period might be too little to carry aperiodicity | Perplexity: sparse-defect arguments need bounded gaps / uniform control, which unbounded defect radius denies | stated, `sorry` |
| H5 | `no_unbounded_radius` | the locality radius of some column is bounded | would immediately give finite-state closure of the seam | **false as stated** — radius is `\|c\|+1` (35de/35df); recorded so it is not re-proposed | stated `sorry`, marked DEAD |

## Deliberately excluded (and why), so they are not re-proposed

- "Force agreement past width `u−25`" — self-defeating, see above.
- "Column `+1` is eventually periodic" — killed by `not_adjacent` immediately; it is already known false under `hcenter`.
- "Column `+1` is eventually periodic on one false phase" — retracted in `§1u`; the correct form quantifies **all** phases (35do) and is an iff.
- "Find a fixed-lag recurrence certificate" — `§1u` 35cm gives `hcenter ∧ cert → False`, and no candidate object exists; constructing one needs the same missing ingredient.

## How to use the bench

1. State the hypothesis in `Hypotheses.lean` with `sorry`; type-check it (`lake env lean Hypotheses.lean`).
2. Check it is not equivalent to `¬hcenter`: if `hcenter → H` and `H → ¬hcenter` are both immediate from the module, it is a restatement, not a lever.
3. Only then attempt a proof. If it stalls, record the exact goal state here and keep the `sorry`.

Nothing in this folder is imported by the module or the lakefile. It is a window, not a wing.
