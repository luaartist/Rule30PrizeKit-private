# Four-cell oracle: exact predictor found, and the readout cannot express it

`oracle.py`. Wolfram's reported identity, verified independently here.

## The identity, re-derived

With `a,b,c,d,e = x_t(−2..+2)` and Rule 30 `x_{t+1}(j) = x_t(j−1) ⊕ (x_t(j) ∨ x_t(j+1))`:

```
x_{t+1}(0)  = b ⊕ (c|d)
x_{t+1}(−1) = a ⊕ (b|c)        x_{t+1}(1) = c ⊕ (d|e)
with c = 0:   x_{t+1}(0) = b⊕d ;  x_{t+1}(−1) = a⊕b ;  x_{t+1}(1) = d|e
x_{t+2}(0) = (a⊕b) ⊕ ((b⊕d) | (d|e))
require b⊕d = 1  ⇒  (1 | ·) = 1  ⇒  x_{t+2}(0) = ¬(a⊕b)
so x_{t+2}(0) = 0  ⇔  b = 1−a
```

Hence `Y_t ⇔ c=0 ∧ b=1−a ∧ d=a`, i.e. `(a,b,c,d) ∈ {0100, 1001}`, and `e = x_t(+2)` **cancels**.
Matches the report exactly. Feature indices `48,49,50,51` under offsets `−50…+49`.

## Test 1 — alignment: ZERO mismatches over 801 rows

```
TEST 1  oracle vs label over 801 rows: 0 mismatches   ALIGNED
```

Label timing, update convention, and feature alignment are all confirmed.

## Test 2 — exact positive control

```
TEST 2  oracle AUC val = 1.0   val|c_t=0 = 1.0   (n=104, pos=25)
```

**AUC 1.0 both overall and conditional.** The 104 rows and 25 positives in the `c_t = 0` subset match the
independent Wolfram count exactly. The information needed to predict this two-step event **is present in
four spatial cells.**

## Test 3 — and now the sharpest result in this whole line

```
TEST 3  learner on 4 bits only: val = 0.7477   val|c_t=0 = 0.4380
```

Given **exactly the four right bits**, a logistic readout scores **below chance** conditionally. That looks
like an optimisation failure. **It is not. It is provably a linear-separability failure.**

The positive set is `P = {0100, 1001}`. The negatives include `0101` and `1000`. Note

```
0101 = 0100 + (0,0,0,1)      1001 = 1000 + (0,0,0,1)
```

Let `w₄ = w·(0,0,0,1)`. If `w₄ > 0` then `w·0101 = w·0100 + w₄ > 0` — hits a negative. If `w₄ < 0` then
`w·1000 = w·1001 − w₄ > 0` — hits a negative. If `w₄ = 0` then `w·1000 = w·1001 > 0` — hits a negative.

**Every case violates.** So `{0100, 1001}` is **not linearly separable** from the rest of the 4-bit cube,
and **no affine function of these four cells can express this label.** The failure is structural, not
a tuning artifact.

*A narrower claim than the one I first wrote.* "No linear readout on any features" is **too strong**:
a linear readout on features that already contain the needed products expresses it immediately (Test
5 constructs one). What the argument rules out is linearity **on the raw cells**, and more generally
on any feature set whose composition with these four bits stays affine. The correct statement is the
one that constrains a feature map, not the universe of them.


## Test 4 — the compression preserves, vacuously

```
TEST 4  7-tree vectors: 201 distinct / 201 rows; 0 merge BOTH labels
```

No merging occurs, but as the review warned, that alone does not establish useful generalisation — an
injective map merges nothing by construction. The non-vacuous question is whether the *learned readout on
those vectors* can express the rule, and Test 3's argument applies there too: that readout is linear.

## Test 5 — how much nonlinearity is needed, exactly

Separability failure says *some* nonlinearity is required. The algebraic normal form says exactly how
much, because the ANF of a Boolean function is unique.

```
TEST 5  ANF over (a,b,c,d) = x_t(-2),x_t(-1),x_t(0),x_t(+1):
          b + ab + ad + bc + bd + abc + acd + bcd
        degree = 3   (algebraic degree over GF(2): no degree<=2 polynomial EQUALS the label)
        ANF re-evaluated on all 16 (a,b,c,d) patterns: 0 disagreements
        parity form (b^d)&(a^b)&~c over all 32 five-cell neighbourhoods: 0 errors
        affine on 3 parities  (b^d)+(a^b)-c > 3/2        : 0 errors
```

Two independent normal forms, both exact:

- **Cubic ANF**, eight terms, three of them genuinely cubic (`abc`, `acd`, `bcd`).
- **Affine in the parities.** With `x₁ = b⊕d`, `x₂ = a⊕b`, `x₃ = c`, the label is `x₁+x₂−x₃ > 3/2`.
  The two XORs *are* the nonlinearity, and they are the entire nonlinearity.

The degree ladder, logistic on the monomial lift of order `k`, evaluated on the 201 validation rows
and then checked on all 16 patterns of the 4-cube:

```
order 1 ( 5 features): val=0.7477  val|c_t=0=0.4380   exact on 16 patterns: 14/16
order 2 (11 features): val=1.0000  val|c_t=0=1.0000   exact on 16 patterns: 16/16
order 3 (15 features): val=1.0000  val|c_t=0=1.0000   exact on 16 patterns: 16/16
exact ANF score (no learning at all): val=1.0000  val|c_t=0=1.0000   exact on 16 patterns: 16/16
```

**The measured minimum interaction order is 2, not 3.** Affine fails on exactly 2 of the 16 patterns
and lands below chance conditionally (0.4380); a *quadratic* real threshold function reproduces the
label on **all 16 inputs**, so it is not a sample artifact. Interactions among at least two cells are
necessary (affine is provably insufficient, Test 3) and pairwise interactions are sufficient.

That is not in conflict with `degree = 3`. The ANF statement is that no degree-`<=2` polynomial
*equals the label as a polynomial over GF(2)* — algebraic degree. A real-valued quadratic whose
**sign** matches the label is a different, richer class, and it can reproduce a degree-3 Boolean
function on the cube. Both facts hold; the practical one is that pairwise products are enough, and
the cubic ANF terms are not needed once thresholds are allowed.

The consequence for the reference pipeline is sharp: every arm applied a **linear** readout, and
affine is exactly the class that provably cannot express the label — which is why information
present in four cells produced 0.43-0.57 conditional AUC. Add the pairwise products (11 features in
total) and the same learner reaches 1.0, including on rows it never saw (`FRESH_HOLDOUT.md` C3,
fitted on `[0,200]`, AUC 1.0 on `[900,1200]`).



## What this establishes

1. **The label is a local degree-≤4 Boolean function of four cells**, exactly, with `+2` cancelling.
2. **The raw input therefore contains a perfect predictor** (AUC 1.0, alignment verified over 801 rows).
3. **No affine readout of those four cells can express it** (Test 3), while a quadratic one does
   exactly (Test 5). Every arm in the reference run used a linear readout — which explains the whole
   pattern of results without invoking anything about memory, trees, or reservoirs.
4. `Occurs010` at this offset is **not** a statement about future dynamics in any deep sense: it is a
   window predicate on the current row. That is a genuine deflation of the target's difficulty *at this
   offset*, and it matters for how 3A should be phrased.

## What this does and does not do

- **Does not** establish infinitely many returns, 3A, or `CQ01Empty`.
- **Does** explain the negative results mechanistically: information present, readout class too weak.
- **Does** give the next probe a definite target — any architecture that adds a product/interaction term
  (the rule needs one, per the inseparability argument) should recover the oracle immediately if the
  pipeline is sound. That is a clean end-to-end test.

## Note on the deflation, which is the real finding

If `Occurs010` at offset `t` is determined by `x_t(−2..+1)`, then "predicting `010`" is reading a row, not
forecasting. Any recurrence claim about `010` is therefore a claim about **how often that 4-cell pattern
appears in rows**, i.e. about the spatial statistics of the evolution — not about the readout's prescience.
That reframes 3A: it becomes a statement about the row sequence, and the finite automaton / tree machinery
is aimed at the wrong object.
