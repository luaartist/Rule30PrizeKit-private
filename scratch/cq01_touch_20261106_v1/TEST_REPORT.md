# Ten tests for the toy models

```
lake env lean CQ_Tests.lean     # T1..T5   (1.6 s, exit 0)
python tests.py                 # T6..T10  (exit 0, "all 10 tests pass")
```

Each test is a theorem or an assertion that can fail. One of them **did** fail on the first run, and
the failure was a real error in my own characterisation — see T8.

## Lean side

| test | what it pins down | result |
|---|---|---|
| **T1** `t1_bridge_grid` | the bridge at every `(t,p)` with `t ≤ 6`, `p ≤ 8`, against the library's `drv` — the *universal* claim, which no numerical re-derivation can check | pass, axioms `[propext]` |
| **T1b** `t1b_bridge_depth` | the bridge deeper in time at the observable index, `t = 2s+1 ≤ 9` | pass, `[propext]` |
| **T2** `t2_no_leak` | `B t < 2^(t+1)` for `t ≤ 20`: nothing above the light cone leaks into the packed row | pass, `[propext]` |
| **T2b** `t2b_support` | for `t < p`, *both* the library cell and the packed bit are `false` | pass, `[propext]` |
| **T3** `t3_prefix` | the 154-symbol prefix of the library's `u` equals the packed trace | pass, `[propext, Quot.sound]` |
| **T4** `t4_R2_library` | `R2 empty = [1,1,1,0,0,0,0,0]` computed by the library's own `R2`, not by the packed form | pass, **no axioms at all** |
| **T5** `t5_bounded_decidable` | period 7 is broken below 200 — a *bounded* existential **is** decidable | pass, `[propext]` |
| **T5b** `t5b_bounded_decidable` | the same for period 64, below 600 | pass, `[propext]` |

T5/T5b are the constructive half of the A6 correction: the obstruction is the unbounded quantifier,
not the decidability of bounded ones.

## Python side

| test | what it pins down | result |
|---|---|---|
| **T6** | Lean's `#eval` prefix (154 symbols, parsed out of `tests_out.txt`) equals the Python exporter's, symbol for symbol | pass |
| **T7** | falsification attempt: does the `{3,5}` post-146 gap law survive a **3× longer** horizon? 225 gaps below 1200, alphabet `[3, 5]` | pass |
| **T8** | the onset, under both conventions — see below | **found an error** |
| **T9** | frontier sharpness: for every `P ≤ 64`, `lastMismatch P 500` is a genuine break, is the *maximal* such index, and `L+1` survives the horizon | pass, 64/64 |
| **T10** | ledger consistency: split is 54/2/2; `sorryAx` mentions = 2 bearers + 2 downstream; bridged and test logs contain no `sorryAx` | pass |

### T8 — the test that failed, and what was wrong

My earlier claim was "the onset is **exactly** `s = 146`". The test found:

```
FAIL  T8  minimal onset with all later gaps in {3,5} is 146   got 145
```

The last gap outside `{3,5}` is `144 → 146`, of size 2. Its **start** is 144, so:

- the minimal **start-position** cut is **145**, not 146;
- an **endpoint** cut must be **147**, because the offending gap *ends* at 146 ("every gap ending at
  ≥146" is false — T8c initially failed on exactly that);
- the cut **146** used by the Lean theorem `gaps_are_3_or_5` (`p.1 < 146` guard) is **sound but not
  minimal**.

Corrected statement, now what the tests assert:

> The last gap outside `{3,5}` is `144 → 146`. Every gap starting at or after **145** is 3 or 5;
> every gap among black positions at or after **146** is 3 or 5 (the cut used in Lean); every gap
> *ending* at or after **147** is 3 or 5.

So "post-146" was right as a *start-position* cut and wrong as a claim of minimality. This is the
tenth error in the same family as `p(9) = 9`: a convention that was never stated, asserted as an
exactness claim. The test caught it; the docs above now state which cut is which.

## What the ten tests do and do not establish

- **Established:** the bridge holds as a universal statement on a grid and deeper in time; the support
  bound holds on both sides; the library's `u` prefix equals the packed trace and the Python export;
  the `R2` numbers are the library's own; bounded existence questions are decidable; the gap law
  survives 3× the horizon; the frontier is sharp for every `P ≤ 64`; the axiom ledger is internally
  consistent and the bridged/test files carry no `sorryAx`.
- **Not established:** any universal statement about the gap law beyond the horizon; the growth
  statement; `CQ01Empty`, `CQ01`, `Q01`, `Q01Gap`, `3A`, `Problem1`.
- **Boundary you named, still true:** Wolfram/Python re-derivation checks finite content, never a
  universal quantifier. T1/T1b are the only tests here that touch a universal claim, and only on a
  finite grid — the universal statement itself is proved in `CQ_Bridged.lean`/`CQ_Tests.lean`, not
  tested.
