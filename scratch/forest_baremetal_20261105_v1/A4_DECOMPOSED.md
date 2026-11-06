# A4 decomposed — it is a history filter, and history is 38% of it

`a4_coeffs.py` → `a4_weights.json` (now saves `w`, `b`, `B`, `Wm`, `alpha`, so the mechanism is
inspectable from the artifact — the review's point that predictions alone could not expose it).

## The expansion

`s_t = W s_{t-1} + B c_t` unrolls to `z_t = b + Σ_{j≥0} α_j c_{t-j}` with `α_j = wᵀ W^j B`. So A4 is a
**learned linear combination of fixed history filters**, not 64 unexplained coordinates.

## Measured coefficients

| j | α_j | | j | α_j |
|---|---|---|---|---|
| 0 | **−6.314029** | | 8 | −0.109980 |
| 1 | +0.156590 | | 9 | −0.074298 |
| 2 | −0.267263 | | 10 | −0.061592 |
| 3 | +0.074498 | | 11 | −0.009566 |
| 4 | −0.734162 | | 12 | +0.004347 |
| 5 | −0.419360 | | 13 | −0.012509 |
| 6 | −0.300514 | | 14 | −0.010207 |
| 7 | −0.188594 | | 15 | −0.007668 |

```
|alpha_0| (current bit)        = 6.314029
sum_{j>=1} |alpha_j| (history) = 2.431151
history / current ratio        = 0.3850      -> current-bit-dominated
```

Decay is consistent with `W` having spectral radius 0.825 — as it must, since that is the pole.

## The two things this settles, and the one it opens

**1. My "everything A4 does is `c_t`" was too strong.** History carries **38.5%** of the current-bit
magnitude — not negligible. The fitted score is roughly 72/28 current/history in L1 terms.

**2. Yet conditional on `c_t = 0` the arm is at chance (0.5154).** So history is 28% of the weight and
contributes **zero** future-pair discrimination. That dissociation is the informative finding: the model
spends weight on history, and the history it uses does not encode `c_{t+1}, c_{t+2}` for this readout.

**3. Why history could still earn weight without predicting the future:** `c_t` is itself partially
recoverable from past bits, so a history term can sharpen the *current-bit* fit — improving the score's
overall fit while adding nothing to the future-pair question. That is a testable hypothesis, not a
conclusion, and it is the natural next probe: refit with `α_j = 0` for `j ≥ 1` and see whether the
`c_t = 0` conditional AUC moves at all.

## Numerical corrections from the review

**"No arm beats the known bit" was numerically incorrect.** A2 0.7798, A3 0.7823, A4 0.7825 are all above
A0's 0.7756 — A4 by 0.0069, so "within 0.005" was false. Corrected wording:

> Small positive validation AUC increments occur, but no reliable predictive improvement or tree
> contribution has been demonstrated.

And A4 beating A2 by 0.0027 does **not** establish that trees contribute zero — it is a small difference
without established uncertainty, not a zero difference.

**Selection objective changed.** The in-fold loop picks the remaining tree maximising
`max(train_auc, 1 − train_auc)`; already-selected trees never enter the criterion. That is **top-seven
individual training discrimination**, not greedy subset selection for joint injectivity or complementary
information. A valid declared procedure — but a different one, so a different subset does not show the old
subset was impossible. **Compare procedures, not IDs.**

**`[650,800]` is not historically untouched.** `knownbit.py` evaluated `[500,800]`, which contains it, and
those results shaped this development sequence. Correct split of claims:

- "not evaluated by this reference runner" — **true**
- "never previously exposed during development" — **false** for that interval

A genuinely fresh confirmation block must lie beyond `[800]` with its cone certificate extended accordingly
(`W ≥ T + r` grows with `T`).

## Implementation defects still present

- `auc()` returns `0.5` when a class is absent, which **hides an invalid evaluation**. Constant score with
  both classes present correctly gives 0.5; a single-class evaluation should return unavailable or raise.
- The docstring claims Boolean-flip sensitivity is implemented; **there is no sensitivity function in this
  file**. The report lists it as outstanding; the docstring must agree.

## Status

A4 characterised: a current-bit-dominated linear history filter (72/28), whose history share earns no
future-pair discrimination. That is a mechanism statement about this fitted model, not a claim that memory
is useless, not a claim that trees are worthless, and not an impossibility result.
