# Problem 1 — error probes and connectors, not a landing

`cq_probes.py` → `cq_certificate.json`. Run: `python cq_probes.py` (defaults `--n 100000
--pmax 10000 --nmax 22`, whole run ≈ 4 s).

The core object, quoted from this repository rather than paraphrased
(`lean/Ruliology/CellularAutomata/Rule30Prize.lean`, `Rule30Jen.lean`):

```lean
def rule (a b c : Bool) : Bool := xor a (b || c)          -- Rule30Jen
def cell : Nat → Int → Bool
  | 0, p => decide (p = 0)
  | t + 1, p => rule (cell t (p - 1)) (cell t p) (cell t (p + 1))
def center (t : Nat) : Bool := cell t 0                   -- Rule30Prize
def EventuallyPeriodic (f : Nat → Bool) : Prop :=
  ∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t → f (t + P) = f t
def Problem1 : Prop := ¬ EventuallyPeriodic center
```

**What a prefix can and cannot do.** Proving `Problem1` needs a negative over all `(T, P)`.
A prefix cannot do that; what it *can* do is refute named hypotheses with an index, and put numbers
on the residual each proof route has to absorb. Every probe below is written that way, and S8 prints
the resulting finite statements next to an explicit `NOT ESTABLISHED` list.

## 1. Connectors — both pass, and one measures a theorem's slack

**S1: the object is the kernel-checked object, bit for bit.**
`Rule30Window.centerBits` is a 16,384-bit natural whose bit `t` is `center t`, closed by
`decide +kernel` via `centerLoop_eq`. This generator reproduces it:

```
windowN in the Lean source          : 16384
centerBits literal, decimal digits  : 4932
compared over t <                   : 16384   (full literal)
popcount(kernel) / popcount(mine)   : 8277 / 8277
bit-for-bit equal over t < 16384    : TRUE
first 40 bits                       : 1101110011000101100100111010111001110101
```

This is the check that matters most, because the failure mode here is not arithmetic, it is
convention — the same class of error that produced the earlier `{c, ac, bc, …}` ANF mismatch.
The instrument is anchored, so the probes below are about *that* object.

**S1b: the existing finite theorem reproduces, and its witness window is generous.**

```
witnessCheck (P <= 4096, T <= 8192, window 32) : true
periods broken in that window                  : 4096/4096
worst (latest) first witness offset            : k=17 at P=3372   (so 32 is generous)
```

`no_small_eventual_period` searches a fixed 32-step window after `N/2`. The worst case only needs
`k = 17`, so the window is ~2× larger than the data requires — it is not near a boundary, which
means extending `N` does not demand a longer witness window at this scale. That is a measurement
about the existing proof's margin, not a change to it.

**S2: the same object as the earlier prediction work.**

```
rows 201   positives 25   c_t=0 rows 104   negatives with c_t=1 97
q = 97/176 = 0.55113636      known-bit AUC = 0.77556818
matches the Wolfram-verified values  : True
```

So the column that the A4 / oracle / fresh-holdout work studied is this column, not a lookalike.

## 2. S3 — the period-falsification frontier, with one witness per period

`H(T,P) := ∀ t ≥ T, c(t) = c(t+P)`. A prefix refutes `H(T,P)` iff some index `i` with `i+P < N` has
`c(i) ≠ c(i+P)`. Let `L(P)` be the **largest** such index. Then the single witness `t = L(P)` refutes
every `T ≤ L(P)` at once, and nothing with `T > L(P)` is refuted. `L(P)` is the complete summary of
what the prefix says about period `P` — stronger than a fixed-window search, because it covers the
whole transient range rather than the window.

```
periods scanned                      : 1..10000
periods with NO mismatch in prefix   : none
joint statement, single T0 = min L(P): T0 = 89998
  => no period P <= 10000 has any transient T <= 89998
mismatches per period (min/med/max)  : 44639/47491/50384
strongest (largest L): (1, 99998)
```

Compared with `no_small_eventual_period` (`P ≤ 4096`, `T ≤ 8192`), this covers a 2.4× larger period
range and an 11× larger transient range, and every refuted `(T,P)` comes with its witness index.
Structurally, `L(P) ≈ N − P − ε`: the frontier is set by the largest period scanned, so `T0` shrinks
linearly as `Pmax` grows. That is a property of the data, not a defect, and it is why `T0` should
always be quoted together with `Pmax`.

**Residual to `Problem1`:** unbounded in both `T` and `P`. More data moves the frontier right; it
never closes.

## 3. S3b — the same frontier on several columns, read through Jen

Jen's theorem (`Rule30Jen.jen`) says no two columns are both eventually periodic, so if a periodic
tail exists it lives in **at most one** column. The centre column is therefore only one candidate, and
running the frontier on neighbours reports where such a tail could hide:

```
  N = 100000   Pmax = 2000   columns j in [0, 1, -1, 2, -2]
    j      T0(j) = min_P last-mismatch    periods matching throughout
    +0       97994                     0   <- centre column
    +1       97994                     0
    -1       97994                     0
    +2       97986                     0
    -2       97993                     0
```

All five are refuted to the same depth and none has a period matching throughout. This is the honest
form of the statement: it bounds *where* a periodic tail could be at this depth — nowhere among these
columns — and it does not show that no column is eventually periodic.

## 4. S4 — the one probe that constrains `P + T` without a witness search

A counting invariant, not a search. Suppose `c(t+P) = c(t)` for all `t ≥ T`. A length-`n` factor
starting at `i ≥ T` is determined by `(i − T) mod P`, so there are at most `P` of those; there are at
most `T` starts with `i < T`. Hence

```
p(n) ≤ P + T   for every n.
```

A prefix of length `N` reveals only `p̂(n) ≤ p(n)`, so `p̂(n)` is a **certified lower bound**:

```
      n   distinct factors seen        ceiling min(2^n, N-n+1)
    ...
     13           8192                        8192
     14          16350                       16384
     15          31167                       32768
     16          51114                       65536
     17          69726                       99984
     18          82988                       99983
     19          90920                       99982
     20          95252                       99981
     21          97561                       99980
     22          98747                       99979   <- bound

CERTIFIED: any eventual periodicity has period + preperiod >= 98747
```

Why this is a different instrument from S3: it needs **no** assumption that `P ≤ Pmax`, and it cannot
be defeated by a transient. It gives up sharpness for quantifier reach. Two honest caveats:

- The bound grows with `N` (here ≈ `N − 1253`), so it is a monotone certificate that improves with
  compute and never closes the gap. Quoting it without `N` would be meaningless.
- For an eventually periodic sequence `p̂(n)` must **plateau** at or below `P + T`. No plateau appears
  out to `n = 22`. That is consistent with `Problem1` but is not evidence for it — an aperiodic
  sequence and a very-long-period one both look like this on a prefix.

## 5. S5 — how long does a wrong period look right?

`L(P)` here is the longest run of consecutive `t` with `c(t) = c(t+P)`: the length of the window in
which period `P` is locally indistinguishable from truth.

```
periods scanned                      : 72
consistent-run length  min/median/max : 14/16/20
worst decoy: P=1 stays consistent for 20 consecutive steps
=> a window of length <= 20 cannot distinguish period 1 from none
   every period tested is refuted by some window of at most 21 steps
```

Two useful readings. First, **locality is cheap at this object**: no period resists a 21-step window,
so a local argument does not need long-range structure to kill any *specific* period — it needs
uniformity in `P` and `T`, which is the hard part. Second, the worst decoy is `P = 1`, which lines up
with the period-1 case the repo already settled (`center_not_eventually_period_one`, via Jen) — and
now we know that case is 20 steps from being local.

## 6. S6 — the algebraic route's residual, exactly

Since `x | y = x ^ y ^ (x & y)`, rule 30 splits exactly into a linear part plus one product:

```
c(t+1) = x_t(-1) ^ c_t ^ x_t(1) ^ (c_t & x_t(1))
       = Rule 150 centre step     ^ (c_t & x_t(1))
```

Measured over `t < 19999`:

```
identity violations                        : 0
P(c_t & x_t(1) = 1) = 5060/19999           = 0.253013
Rule 150 from the same seed: first divergence at t = 2
agreement over t < 20000                   : 10120/20000 = 0.506000
```

This is the route-C error term with a number on it: the nonlinearity is a **single two-cell product**,
present at density ≈ 1/4, and the purely linear surrogate leaves agreement at chance from `t = 2`
onward. Any argument that treats the centre recursion as linear has to overcome a 25% per-step
correction, not a small perturbation.

It also connects the two halves of this work. The oracle result was that a **pairwise** interaction is
necessary and sufficient to express the four-cell label; here the same kind of term — a product of two
adjacent cells — is the entire nonlinearity of the underlying dynamics. The label's inexpressibility by
affine readouts and the CA's resistance to linear algebra are the *same* obstruction, seen twice.

Caveat kept explicit: a density is not a structure. This measures the size of the correction term, not
its effect on periodicity.

## 7. S7 — occurrence gaps, and the deflation that governs them

```
centre column, as a word:
  1     count= 50098  rate=0.500980 [0.49788,0.50408]  maxgap= 20
  11    count= 25081  rate=0.250810 [0.24813,0.25351]  maxgap= 55
  111   count= 12590  rate=0.125900 [0.12386,0.12797]  maxgap=103
  101   count= 12559  rate=0.125590 [0.12355,0.12766]  maxgap= 64
  0101  count=  6303  rate=0.063030 [0.06154,0.06455]  maxgap=159

rows t < 4000, pattern anywhere in the row:
  101 present in 3994/4000 rows  111 present in 3996/4000 rows  010 present in 3995/4000 rows
```

The row numbers are the object that `Occurs…`-style statements are about, and they are the reason
`ORACLE.md`'s deflation still governs this line: `Occurs010` at this offset is decided by four cells of
the *current* row, so a recurrence claim about it is a claim about row statistics. Rows are dense in
these patterns (≈ 99.9% of rows, max gap 2 in `t`), so any "returns" statement about them is a
statement about a nearly-every-row event, not a rare one.

**What these numbers cannot do:** a finite maximum gap is not a bounded gap, and no prefix certifies
"infinitely many occurrences". These are rates with intervals, not certificates.

## 8. Two bugs the probes caught in themselves

Both are the same class — computation right, convention wrong — so both are now guarded by checks
that run on every invocation.

1. **Row-pattern mask seeded with the row.** `sel = r` then `sel &= (r>>j) or ~(r>>j)` silently forces
   `w[0] = '1'`, so `010` was reported in **0 of 4000 rows**. That looked like a striking structural
   fact; it was a bug. Fixed to `sel = -1`, and a mask-vs-substring self-check was added:
   `self-check (mask vs substring on 5 rows x 3 patterns): OK`.
2. **`bit_string` silently ignoring its length argument.** `format(x, '0Nb')` sets a *minimum* width,
   so asking for 5000 symbols returned all 100000 bits and shifted every index. Caught by the adaptor
   self-check below (`T0 = 99698` vs `4697` on what should have been the same prefix). Fixed by
   masking; now `AGREE` at `T0 = 4697`.

That is the point of shipping the checks with the probes: both errors would have produced confident,
plausible, wrong findings, and both were refused by the instrument rather than by review.

## 9. The adaptor toward `Q01Gap` / `CQ01Empty`

The live target in this repository is not `Problem1` directly but the reduction recorded in
`scratch/PROBLEM1_CLOSURE_SKETCH_AND_WALL_GATE_20261105.md`:
`CQ01Empty_of_Q01Gap : Q01Gap → CQ01Empty`, with the column-1 gap sequence `u_empty` entering an
829-state trap (`Rule30GateTrap`) at `t = 293`. Those defining modules are upstream of the scratch
tree, which is why earlier notes record that `Q01Gap` "cannot be attempted" locally.

So the probes here are written to be pointed at that object the moment it is exportable. `--trace FILE`
reads either a `0101…` string or whitespace/comma-separated integers, maps them to symbols, and runs
the identical frontier + counting probes (they only compare symbols for equality, so a 2-symbol gap
alphabet behaves like bits):

```
S9  ADAPTOR - probes applied to 'centre column first 5000 symbols' (5000 symbols)
  periods scanned 1..300   symbols 5000   alphabet 2
  joint frontier T0 = min L(P)       : 4697
  CERTIFIED: any eventual periodicity of this sequence has P + T >= 2899
  ADAPTOR SELF-CHECK: T0 via symbols = 4697   T0 via bits = 4697   AGREE
```

The self-check row is why this counts as a connector rather than a promise: the adaptor was validated
against the bit-based probe on a shared object, so pointing it at `u_empty` tests the trace, not the
tool. The `P + T` bound the adaptor reports is capped by the trace length — the earlier note describes
`u_empty s = emptyCol1Trace308.getD (2s+1)`, i.e. 154 symbols, which would cap the bound at 154. The
adaptor prints that cap rather than dressing a short trace up as a certificate.

## 10. What is established, and what is not

Established, each with a witness or a proof, at `N = 100000`:

| # | statement | kind |
|---|---|---|
| 1 | this generator equals kernel literal `centerBits` on all 16384 bits | connector (bit-for-bit) |
| 2 | reproduces the Wolfram-verified `[300,500]` statistics | connector (numeric) |
| 3 | no period `P ≤ 10000` has any transient `T ≤ 89998`, witness `t = L(P)` per period | finite, witness-carrying |
| 4 | any eventual periodicity has `P + T ≥ 98747` | finite, counting (2-line proof) |
| 5 | columns `0, ±1, ±2` are all refuted to `T0 ≈ 97990` at `P ≤ 2000`; none matches a period throughout | finite, combined with Jen |
| 6 | period `P = 1` is locally consistent for 20 steps; every period tested dies within 21 | finite |
| 7 | `c(t+1) = x_t(-1) ^ c_t ^ x_t(1) ^ (c_t & x_t(1))`, 0 violations in 19999 | identity, verified |
| 8 | the symbol adaptor agrees with the bit probe (`T0 = 4697`) | connector (self-check) |

Not established, and not implied by any of the above:

- **`Problem1`.** Nothing here excludes every `(T, P)`. A prefix refutes hypotheses.
- **`Q01Gap`, `CQ01Empty`, `3A`.** No claim at all; item 8 is an adaptor, not a result on `u_empty`.
- **`Problem2`** (density `1/2`): a point estimate with an interval, not a limit.
- **Anything from the A4 / tree / reservoir line.** Different objects; that null does not transfer here.

## 11. How to extend, and what would count as progress

- **Depth.** `--n` is linear-time-ish (≈ 2 s per 10^5 rows) and both the frontier and the counting
  bound scale with it. The interesting number to watch is not `T0` alone but the pair `(N, T0/Pmax)`.
- **Reach.** Increasing `Pmax` moves `T0` down by about the same amount, so the informative comparison
  is at fixed `Pmax` across depths.
- **Adaptor.** Export the `u_empty` trace and run `--trace`; that tests the actual `Q01Gap` object with
  a validated tool, and would either produce the first certified finite statement about it or show the
  trace is too short to support one.
- **The saturation test.** For a periodic object `p̂(n)` must plateau. Watching `p̂(n)` at increasing `N`
  is the one probe here whose *signature*, not its magnitude, discriminates the two hypotheses — and it
  is the only one I would expect to change shape rather than just improve if the object were periodic.



