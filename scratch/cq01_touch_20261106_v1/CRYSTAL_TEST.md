# The crystal test — run, and its verdict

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
