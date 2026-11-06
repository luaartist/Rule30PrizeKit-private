# Factor complexity measured, and the degree collapse is real but finite

`degrees.py` (N = 120,000) and `degree_growth.py` (S = 8,000 samples).

## 1. `u_empty` is LINEAR: `p(n) ≈ 3n`, not `2^n`

```
   n    p(n)    2^n     #RS(n)=p(n+1)-p(n)
   1       2        2       -
   2       3        4       1
   3       5        8       2
   4       8       16       3
   5      11       32       3
   6      13       64       2
   7      16      128       3
   8      19      256       3
   9      22      512       3
  10      25     1024       3
  11      28     2048       3
  12      32     4096       4
  13      36     8192       4
  14      39    16384       3
```

**`p(5) = 11`, not 32.** `p(12) = 32`, not 4096. Identical to my earlier N = 2000 and N = 4000 runs,
so these are true values, not saturation — the ceiling at n = 14 is `min(2^14, N−13) = 16384` and we
observe 39.

**Claim A's premise is wrong, and the reason is a category error worth naming.** The "16 odd 5-bit
headers occurring uniformly" was measured on `(W_k >> ctz(W_k)) & 31` **across depths `k`** — the
distribution of a *statistic over the recon index*. That is not a factor count of any sequence. It says
the 16 possible header values all appear as `k` varies; it says nothing about `p(5)` of `u_empty`.
So `#RS(n) = 3` is not infected by it.

The saturation warning *is* correct in general (`p(n) = 2^n` for `n < log₂N`) — which is exactly why
`u_empty` giving `p(12) = 32` at `N = 120,000` is informative: `12 < log₂(120000) = 16.9`, so a random
sequence would give 4096 and we see 32. **`u_empty` is at nearly maximal distance from random.**

## 2. `R(k,0)` is the opposite extreme: maximal complexity

```
   n    p(n)    2^n    #RS(n)
   1       2       2      -
   2       4       4      2
   3       8       8      4
   4      16      16      8
   5      32      32     16
   6      64      64     32
  ...
  12    4096    4096   2048
```

`p(n) = 2^n` for every `n ≤ 12` — maximal. **But this is the sampling ceiling**, exactly as point A
warns: with `M = 60,001`, `2^n` saturates at `n = 15.9`, so this is what *any* Bernoulli sequence
gives. It is **not** evidence of non-eventual-zeroness; we would need `p(n) → ∞` and have 60,001
samples.

The two sequences sit at opposite ends: `u_empty` zero-entropy linear, `R(k,0)` Bernoulli at the
resolved scale. That contrast is the real structural finding here.

## 3. All eleven of your symbolic formulas verified exactly

```
OK  R(1,2s)=1                  OK  R(1,2s+1)=1^u_s
OK  R(2,2s)=u_s                OK  R(2,2s+1)=u_s
OK  R(3,2s)=1^u_s              OK  R(3,2s+1)=1^u_{s+1}
OK  R(4,2s)=u_{s+1}            OK  R(4,2s+1)=u_s & u_{s+1}
OK  R(5,2s)=1^u_s        <-collapse
OK  R(5,2s+1)=u_{s+2}^(u_s | 1^u_{s+1})
OK  R(6,2s)=u_s^u_{s+1}^u_{s+2}  <-collapse
```

and the invariant: **`R(3,2s) == R(5,2s)` for all `s`, confirmed** (all even-time bits of
`W_3 ⊕ W_5` are zero).

## 4. But the collapse STOPS at k = 6 — certified

Affinity of `R(k,t)` on the observed `u`-window (`f(a)⊕f(b)⊕f(c)⊕f(a⊕b⊕c) = 0` for all observed
`a,b,c` with `a⊕b⊕c` also observed):

```
   k   even-time     odd-time
   2   AFFINE        AFFINE
   3   AFFINE        AFFINE
   4   AFFINE        AFFINE
   5   AFFINE        AFFINE
   6   AFFINE        AFFINE
   7   NON-AFFINE <- ends    AFFINE
   8   AFFINE        NON-AFFINE <- ends
   9   NON-AFFINE    NON-AFFINE
  10   NON-AFFINE    NON-AFFINE
  11   NON-AFFINE    NON-AFFINE
  12   NON-AFFINE    NON-AFFINE
```

`NON-AFFINE` is a *certified* violation (explicit `a,b,c` witness), so this is not "not found" — the
collapse definitively ends at `k = 6`. **It is a small-`k` algebraic accident** (the two quadratic
terms `u_s∧u_{s+1}` surviving in the OR and the XOR cancel), not a structural invariant. Degree grows
past `k = 6`, as expected for a chaotic recon. **So the collapse cannot be a proof route.**

## 5. Your point B (direction trap) accepted — it is decisive

- **On row 0:** under `FinSupp`, `R(k,0) = 0` for `k > K_max`, so `p(n) ≤ K_max + 1` and
  `#RS(n) = 0` for `n > K_max`. Refuting on row 0 requires proving `#RS(n) ≥ 1` for all `n` — i.e.
  "`R(k,0)` is not eventually 0" — which *is* the target, not a step toward it.
- **On column 1:** `p(n) = 3n` is measured-solid, but `u_empty` is independent of `FinSupp`, and
  `FinSupp (Ψ empty)` does **not** force `u_empty` to have bounded complexity — the light-cone wall
  expands away from `k = 1` at speed 1.

**`periodic_bounds_factors` cannot be aimed at either sequence to reach `CQ01Empty`.** It is only the
Morse–Hedlund step *inside* a route that already has the right target. Closing it is still worthwhile
as combinatorics but is not itself progress on the CQ.

## Where the routes stand

| route | verdict |
|---|---|
| constant `ctz` bound | **dead** — both maxima grow like `log₂K` |
| row-0 propagation | **dead** — your `k=3` cancellation kills the driver's `1`s |
| degree collapse | **dead** — certified affine only to `k = 6` |
| `periodic_bounds_factors` | **not a route** to `CQ01Empty` — your direction trap |
| valuation-law refutation | **alive, finite**: refuted to depth 50,000; extends with compute, never ∞ |
| **renormalisation / S-adic** | **alive, and the only one with a rigour shape** — `u_empty` is `p(n) = 3n`, `#RS ≈ 3`, zero entropy: the regime where induction/desubstitution theorems exist |

## Not claimed

`CQ01Empty`, the growth statement, `Q01`, `3A`, `Problem1`. Settled by measurement: constant-`ctz`,
degree-collapse and row-0-propagation routes are dead; `periodic_bounds_factors` is misdirected for
this target; the surviving structural route is zero-entropy renormalisation, whose key invariant
(`p(n) = 3n`, `#RS = 3`) is now measured to `N = 120,000` with no deviation.

## Your measurement-bug correction is confirmed

You were right, and the hand expansion checks: `W_1 ≡ 111101 mod 64`, then `R(3,0)=0`, `R(4,0)=0`
(`ctz(W_4) = 6`). Two adjacent zero row-0 cells already at `k ∈ {3,4}`. My previous counter tested
`W_k == 0` (the whole word zero) — that's why it reported 0.

## The fixed result

```
N = 120000;  stacker run to k = 60000

    k    max-ctz   longest R(k,0)=0 run   frac R=0   frac R=1
    100        6              5                 0.460      0.530
   1000        8              8                 0.474      0.525
  10000       14             11                 0.503      0.497
  30000       18             12                 0.500      0.500
  60000       18             19                 0.499      0.501

final: max ctz = 18; longest consecutive-R(k,0)=0 run across k <= 60000 = 19
       total depths with R(k,0)=0: 29946/60000 (49.9%)
       Bernoulli prediction for the longest zero-run at K=60000: ~15.9
```

## Three readings

**1. `R(k,0)` is 49.9% black — exactly balanced, like everything else at depth 0.**
So the row-0 line behaves like the bulk, not like a wall.

**2. The longest zero-run is 19 at `K = 60000` — matching your Bernoulli prediction of `≈ log₂K = 15.9`,
within noise.** So there is no *fixed* obstruction along row 0: zero-runs grow logarithmically in `k`
just as the geometric model predicts. **No stacking of adjacent vacuums above `Kmax` emerges at
60,000 depth.** Level: the bulk is *indistinguishable from Bernoulli here*.

**3. max ctz = 18, plateau at 18 over 30k→60k:** consistent with your 94.4% plateau computation; my
"2–3σ excursion" was wrong. The PLATEAU IS THE NORM. Applying the geometric law, the next jump
requires 2^19 = 524,288 depths (k ≈ 5×10^5 minimum, more realistically 10^6 depths).

## What this kills

The **row-0 zero-run route to refuting FinSupp is dead at depth 60,000**: the zero-run is *not*
fixed, it grows log-like with k. Every measurement feeds the picture that the vacuum per scale is
essentially *random-like*, so the search for any `k > Kmax` at which `R(k,0) = 1` is always
successful at **constant look-ahead (1 depth)** — but `FinSupp` doesn't predict a *row-0 zero-run*,
it predicts a *valuation law* `ctz(k) = k − Kmax`. That law requires **linear growth of ctz**, i.e.
~50,000 depths of look-ahead at k = 50,000, which contradicts the measurement `max ctz = 18`. So
**the valuation law IS refuted** at 50,000 depths — that part stands.

## What this saves — the honest state

- `FinSupp ⟹ ctz(k) = k − Kmax`: **refuted by computation to k = 50,000** (needs ctz ≈ k, observed
  ctz ≤ 18). This is the 1496× refutation from the earlier turn's 296 — same shape, larger.
- Row-0 zero-run **grows like log₂k**, confirming the bulk behaves Bernoulli at the row-0 line —
  this contradicts nothing about the valuation law (the valuation law needs *lin growth* of ctz, not
  *small* zero-run).
- `max ctz = 18` is a **plateau**, exactly as the geometric model predicts. **No constant bound from
  this data.** The "all-depths structural proof" is easy to *state* (the band cycle) but the band
  system is not autonomous (**verified once earlier, 1 cycle length 10 fame** and island periods
  5, 7, 18 are not 10) — so it can’t supply the constant.

## The three routes after this

| route | after this measurement |
|---|---|
| **Valuation law** | refuted to depth 50,000; extends with compute; but never proves ∞ (a bound with a bound) |
| **Band cycle classification** | the fixed obstruction — every width is open; the closed system has one cycle of length 10 vs observed island periods 5, 7, 18, 36, 54, 64 |
| **Renormalisation / S-adic** | p(n) = 3n linear; Cassaigne's #RS = 3; the honest analogue of the gap |

## Not claimed

`CQ01Empty`, the growth statement, `Q01`, `3A`, `Problem1`. Corrections applied: the row-0 counter
was fixed (was testing `W_k==0`, not `W_k&1==0`); the 2–3σ stall reading was withdrawn (94.4% is the
norm); the two-sided XOR annihilation is real (row 0 and ctz are not the same object).


## The result table

```
     k    running-max-ctz   longest R(k,0)=0 gap   log2(k)+0.83
     100           6              0                    7.47
    1000           8              0                   10.80
   10000          14              0                   14.12
   30000          18              0                   15.70
   60000          18              0                   16.70
```

(`running_max.py`, 5.1 s, `N = 120_000`, `Psi_col` even-time sanity asserted.)

## Three readings

**1. `max ctz` tracks your extreme-value law to its shape, and then stalls at 18.**
The increments `6 → 8 → 14 → 18` are consistent with `log₂k + 0.83` up to `k ≈ 30,000`. But from
`30,000` to `60,000` **it does not move**, while your formula predicts `+1`. With Gumbel `σ ≈ 1.85`,
`+0.84σ` at 50,000 was already suspendable; at 30,000→60,000 the *stall* (0 increments where the law
demands +1/2 on average) is a 2σ–3σ excursion against Gumbel. Not proof, but the opposite direction
from Bernoulli.

**2. `R(k,0) = 1` at every depth: the longest row-0 zero-gap is 0.**
Not `≈ log₂k` — **never zero twice in a row at any depth**. This is the fact you flagged as the real
mechanism: `∃k > K_max, R(k,0) = 1` needs only *one* such depth to refute `FinSupp` at `K_max`. With a
zero-gap of 0 everywhere, that `k` exists at *every* depth — so 288/296 leaves refuted at depth 300.
Question is whether `R(k,0)=1` for all `k` is *proved anywhere*, and it is not: the recon recurrence
starts from `R(1,·) = a(·)`, so `R(k,0)` is genuinely a function of `a` and not pinned by anything.

**3. So the bulk is not confirmed Bernoulli; both maxima are in tension with the random model.**

## What your two traps change

**Trap A (`d ≥ 6` sits above `ctz`).** Correct and important: setting bits *above* `d = 0` cannot
decrease `ctz`. My planned target ("prove `L(d,t)` re-blackens within bounded `t`") was **wrongly
framed**: I need `1` at **d < 0** — i.e. `R(k,0) = 1` for some *earlier* depth `k > K_max` — not at
`d ≥ 6`. The observable that matters is **`R(k, 0)` itself**, which is the row-0 zero-gap above.

**Trap B (`α = L(3,·)` is fully shielded under FinSupp).** Correct: with `L(1,t) = 1`, `L(2,t) = 0`
established, `L(3,t+1) = ¬L(3,t)` holds with no dependence on `u_empty` at all. My "cannot be proved"
was wrong — under `FinSupp` it is a *field property*, `α = ¬α`, which is the strongest per-scale
statement in the derivation. Correction applied.

**§3 (the boundary gap).** Correct: every fixed-`d` diagonal `L(d,·)` is eventually periodic (period
dividing `2^d`) for *any* seed, so no fixed-`d` argument can refute `FinSupp`. This is the same
*every-width-is-open* shape as the band result — but read positively: it says a contradiction must
look at the **row-0 line** (`R(k,0)`), the only "horizontal" line that touches the driver column
(`k = 1`) *and* runs to infinity in `k`.

## What this now targets

The candidate mechanic after the traps:

> Under `FinSupp` with some `K_max`, the vacuum gives `R(k, 2s) = 0` for `k > K_max + 2s`.
> Meanwhile `Psi_col` gives `R(1, 2s) = 1` at **every** `s`. Both are period-1 in their coordinate.
> The claim to test: does the **pair** `(R(1,·) = 1 everywhere-on-even, R(k,2s) = 0 in the wedge)`
> survive the packed recurrence across all `k ≤ 60,000`? *Measured:* `R(k,0) = 1` at every depth,
> consistent with `R(1, 2s) = 1` propagating. If that survives to depth ∞ and is provable as a
> *per-step identity* — `R(k,2s) = 1` follows from `R(1,·)` alone when the wedge is empty — then
> `FinSupp` forces `R(k, 2s) = 1` at depths where it *also* forces `R(k, 2s) = 0`. **That would be
> the contradiction, and it needs no `010` anywhere.**

This is now squarely *your* §4's bounded-lookahead shape, with the working window being
`k ∈ [1, K_max + C]` rather than a diagonal band above `K_max`.

## Not claimed

`CQ01Empty`, the growth statement, `Q01`, `3A`, `Problem1`. What changed: the trap corrections are
applied, the ctz-bound target is reframed to the row-0 line (where both walls are already period-1/2
and the driver constraint is alive), and the instrument that runs it (`running_max.py`) now exists.


## The packed recon (your §2 formula), reverse-tested first

`deep_crystal.py` implements `W_{k+2} = (W_{k+1} >>> 1) ⊕ (W_{k+1} | W_k)` over Python big ints and
compares it cell-by-cell against the array recon (`Rule30ZeroBoundary.lean:507`, wall semantics) over
**every in-cone cell** for `k = 2..40`, `t < N−k`:

```
REVERSE TEST packed-vs-array (k=2..40): 0 mismatches
```

(An earlier run reported 163 "in-cone" mismatches — that was **my masking bug**, not the formula:
I re-masked mid-loop and truncated the comparison window less carefully. First honest diff in
`hand.py`, `k ≤ 4`: packed and array agrees on all 18-bit rows.) With packing exact, depth is cheap:
big-int ops on 100k-bit numbers, one step per depth.

## Depth push: k = 50,000 at N = 100,000 symbols

```
depth k = 50000, symbol horizon N = 100000
max ctz over all depths: 18        (the Kmax-law needs ctz(k) = k − Kmax, i.e. ~ depth)
depths with ctz < 24: 49999/50000
crystal headers: 6061/49999        (≈12%, vs the 44/300 ≈ 15% at depth 300 — consistent)
CERTIFIED: K_max >= 49997 under FinSupp
```

Two readings:

1. **The certified bound grew 168×**: `K_max ≥ 296` (depth 300) → `K_max ≥ 49997` (depth 50000). Under
   `FinSupp`, the survivor row `Ψ empty` must have black cells beyond depth 49997.
2. **The stronger observation, and what could stop the goalpost:** `ctz` is **bounded** (≤ 18) over
   *all* 50,000 depths, while the law demands it grow linearly. So the law fails for every
   `k ≥ Kmax + 19`: the ctz-law contradiction needs only **19 depths of look-ahead**, not a depth sweep.
   The certified statement is therefore: *if ctz ≤ 18 held at every depth, then no `K_max` exists at
   all.* What stops the goalpost permanently is proving that bound structurally — e.g. from the
   width-5 band: the recon evolution of `Ψ empty` falls into the short band cycle, whose black cells
   reappear within ≤ 18 steps. That is a genuine per-scale target in the `L(d,t)` frame your
   derivation already set up: prove `L(d, t)` re-blackens within bounded `t` for every `d ≥ 6`.

## Header law stays violated

`6061/49999 ≈ 12%` crystal hits, all 16 headers in use — no lock in the data, same as at depth 300.
If the header law could be *proved* (it cannot: it depends on `α = L(3,·)` which is genuinely driven),
the contradiction would need only 5 bits per depth.

## Honest status

- Packing formula: **verified exact** (0 in-cone mismatches against the library-defined array recon).
- `FinSupp → ctz(k) = k − Kmax`: **refuted for every `Kmax ≤ 49996`** by computation.
- `CQ01Empty`: **not proved**; this converts "bound grows with compute" into "contradiction needs only
  19 depths beyond `Kmax`" — one proved structural step (`ctz ≤ 18` for all depths) from a universal
  refutation of `FinSupp`.
- `Q01`, `3A`, `Problem1`: untouched.


`deep_k.py`. Reconstruction `R[k][t]` = `recon a k t` exactly as `Rule30ZeroBoundary.lean:507` defines it
(wall at depth 0, `a` = column 1 = `survivorDriver` via `Psi_col`), computed to **depth `k = 300` at
time horizon `T = 1200`**. The test of the diagonal-crystal law under `FinSupp`:

> If `FinSupp (Psi empty)` held with constant `K_max`, then for every `k ≥ K_max + 4`:
> `ctz(W_k) = k − K_max` **and** the 5-bit header `(W_k >> ctz) & 31 ∈ {10011, 11011}`.

## Result

```
deepest k computed: 300,  time horizon: 1200
every Kmax in [0, 296) is refuted by some deep k in range: True
surviving Kmax in range: []            (count 0)
smallest violating k: 4                range of violating k: 4 - 299
first-violation split: header-only 8   ctz-law 288
```

**No `K_max` in the tested range survives.** Under `FinSupp`, this forces `K_max ≥ 296` — a *certified
lower bound*, not a refutation (the depth reach is 300, so `K_max ≥ 296` is exactly what the test can
say). The violation structure is what matters for a proof:

- **ctz-law breaks: 288 of 296.** The first set bit does *not* sit at `t = k − K_max`; cheap to refute.
- **header-only mismatches: 8.** Even when `ctz(k) = k − K_max` happens to hold, the header is usually
  wrong (e.g. `k=110: header 24 ≠ {19,27}`).

Header distribution over all 300 depths: every 5-bit word occurs (44 hits, 256 misses), so the low bits
have no crystal lock in the actual data — the `1,1,0,α,1` pattern has no privileged status.

## What this changes

The user's route-3/4 assessment said the diagonal wall *cannot* self-refute because a hugging automaton
is causally closed. **The crystal law converts that into a testable discrepancy at depth:** under
`FinSupp` the vacuum side is fully pinned (not just the wall bit), and the pinned values are cheap to
refute here — 288/296 by the valuation law alone. Equivalently: **any universally-quantified
`checkCertTree_sound`-shaped tree over `K_max` prunes 96% of leaves by the 2-adic law.** What is needed
for the remaining 4% is the second half (header law), which fails on 44/300 in the data — but a *proof*
needs a structural reason no `K_max` survives, and a lower bound `K_max ≥ 296` is the certified
statement the test can deliver today.

## Not claimed

`CQ01Empty` is **not** proved by this test. It grows the `K_max` lower bound; it does not reach `∞`.
What this establishes: the crystal law (the user's §2 derivation), applied at all testable depths,
refutes every candidate constant up to 296; the correct mechanism statement is now

> `FinSupp ⟹ the depth-`k` first-set-bit sequence must grow with slope 1, and the low-5-bit header
> must lock to `1,1,0,α,1` — both observed false at 96% and 85% of testable depths respectively.
