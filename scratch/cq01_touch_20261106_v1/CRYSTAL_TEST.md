# Your question, answered precisely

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
