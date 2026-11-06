# u_empty reconstructed: matches two checks, contradicts a proved theorem

`uempty.py`. I reconstructed `u_empty` from the in-repo trace definition and got something that looks
like a proof of `CQ01Empty`. **It is not, and the reason matters.**

## The reconstruction

From `EmptyRightClockWindow274.lean`:
`u empty s = emptyCol1Trace308.getD (2s+1) false` for `s ≤ 153`, with
`emptyCol1Trace308 := traceCol1 altCol 0 308 (altCol 0 :: buildRow empty 1 309)`.

`altCol` and `empty` are upstream, so one convention must be *inferred*. It is forced by the known value:

```
row_0 = [altCol 0] ++ [false]*309   =>   index-1 at t=1 is rule(altCol 0, false, false) = altCol 0
u empty 0 = trace[1] = altCol 0 = true       (known: u(0..2) = 1,0,0)
=> altCol t = (t even)
```

## Two independent checks pass

```
u(0..2) = [True, False, False]    expected [True, False, False]   -> MATCH
u(146)  = True                    expected True  (upstream u_empty_146) -> MATCH
```

The second is from a *proved upstream theorem*, not from my own chain. That is a strong check.

## And the reconstruction says u_empty is eventually periodic with period 7

```
u_empty = 10001010000101000010100001010000101000010100001010000101...

factor complexity p(n):  2, 3, 5, 7, 9, 9, 9, 9, 9, 9, 9, 9     for n = 1..12
black positions:         0, 4, 6, 11, 13, 18, 20, 25, 27, 32, 34, ...
black gaps:              4, 2, 5, 2, 5, 2, 5, 2, 5, 2, ...      -> settles to (5,2) repeating
```

From position 6 onward the black cells are exactly the positions `≡ 4` and `≡ 6 (mod 7)`. `p(n)` plateaus
at **9** for `n ≥ 5`, and `p(9) = 9 ≤ 9`, which is Morse–Hedlund's criterion. **If this were the real
`u_empty`, it would be eventually periodic, and `not_finSupp_Psi_of_eventuallyPeriodic` would give
`CQ01Empty` immediately.**

## It is not the real `u_empty`, and here is the proof

The upstream gate theorem `u_empty_gaps` states that after 146 the black gaps of `u_empty` are **3 or 5**.
My reconstruction gives gaps **5 and 2** — nothing of gap 3 anywhere, and a 2 that should not exist.

```
gaps in {3,5}: 21/43      (and the misses are all 2s, not 3s)
gaps starting at position >= 146:  [5]
```

**A proved theorem about `u_empty` and my reconstruction of `u_empty` cannot both be right.** The upstream
theorem has a kernel-checked proof; my reconstruction rests on two inferences (`empty` = all-false, the
shrinking-width trace as the right model) plus one forced constant. So the reconstruction is wrong.

Most likely cause: `stepRow` **shrinks** the row by one cell per step (adds 1 at the front, `stepTail`
removes 2), so a 310-cell window is exhausted after 308 steps. The apparent period-7 tail is plausibly a
finite-width artefact — the alternating left boundary dominating a window with no right boundary to
balance it — rather than a property of the infinite `u_empty`.

## Why this is the session's most instructive near-miss

Had I stopped at "u(146) = True matches upstream", I would have reported **`CQ01Empty` proved** on the
basis of a period-7 tail. The reconstruction passes:

- an endpoint check at `s = 0,1,2`,
- a kernel-checked upstream value at `s = 146`,
- an internal consistency check (factor complexity plateau),
- and it yields exactly the shape one would want.

Every signal pointed the same way. The only thing that caught it was comparing against **another proved
statement about the same object**, which disagreed on a structural detail (gap 2 versus gap 3-or-5).

That is a stronger control than any I used earlier in this session. Checking a reconstruction against a
*consequence* of the thing being reconstructed is what distinguishes "reproduces the numbers I happened to
verify" from "is the object".

## What stands

- The reconstruction method is documented and reproducible; the two matches are real.
- **The reconstruction is wrong**, established by conflict with `u_empty_gaps`.
- Therefore **`CQ01Empty` is NOT proved**, and nothing here bears on it.
- The eventual-periodicity route (`EventuallyPeriodic (u empty) → ¬ FinSupp (Psi empty)`) remains
  untested, because the object it needs is still unavailable locally in a trustworthy form.

## What would fix this

Obtain `altCol` and `empty` from upstream rather than inferring them, and obtain the trace by a route that
does not shrink the window — or better, take `u_empty` directly from the gate module. Until then, running
the adaptor on `u_empty` would test a suspect sequence and produce confident, plausible, wrong answers:
exactly the failure mode this session has recorded nine times.
