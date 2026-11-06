# Correction to `830648f`: my null vector was a subsampling artifact. Rank is 50/50.

`verify_v2.wl`, `anchor_test.wl`. s ∈ [170, 29960], consecutive-row checks by bit-parallel XOR.

## 1. My `830648f` claim was wrong — retracted

`canonical_audit.wl` built `A` on 221 rows (sparse grid + shifted island rows) and reported
`rank = 49/50`, `nullspace = 1`, with the relation

```
u_5 ⊕ u_7 ⊕ u_9 ⊕ … ⊕ u_26 ⊕ p_5 ⊕ p_15 = 0        <- FALSE
```

Tested on consecutive rows this fails at **812 positions**. The relation was a property of the
sample, not of the trajectory. I was wrong, and the direction of the error is the same one I flagged
in `CLOSURE_TEST.md` §3 but then committed myself: a sparsity-shaped row set manufacturing a
structural claim.

## 2. Your telescoped identity is exact

```
index set S = {5, 7, 9,10,11,12,13,14,15,16,17,18,19,20,21,22, 24, 26}   (18 terms)

⊕_{d ∈ S} u_{s+d}  =  q_{s+5} ⊕ q_{s+23}        mismatches: 0
```

Derivation checks out: Law (c) `q_r ⊕ q_{r+2} = u_r ⊕ u_{r+5}` telescoped over `r = 5,7,…,21`
cancels the interior `q`s and produces exactly the odd starts `{5,7,…,21}` paired with
`{10,12,…,26}`, whose union is your 18-element set. Confirmed on consecutive rows, 0 mismatches.

And the collision you diagnosed is real:

```
(q_5 ⊕ q_23) vs (p_5 ⊕ p_15)  ->  812 mismatches
```

so on my 221 rows those two expressions coincided, and on the full trajectory they do not.

## 3. Rank with a consecutive block: `50 / 50`, nullspace `0`

```
sample construction                        rows   rank   nullspace
old (221 subsampled)                        221    49       1
consecutive 480 block added                  700    50       0
consecutive 2000 block added                2183    50       0
```

**The Level-3 basis `{1, u_{0..30}, q_0, p_{0..16}}` is linearly independent, and the coordinates are
unique.** My "not canonical" conclusion is withdrawn. The `q`/`p` structure is canonical after all.

## 4. The `q_0`-anchor drag is real — measured

With rank 50 (unique witness), `d_min` collapses to 0 **exactly on the rows where `qBit = 1`**, and
re-anchoring `q_0 → q_{d*}` by XORing the Law-(b) bridge moves it back up:

```
k    par  qBit  raw u_span   anchor   re-anchored   width
37    e    1     0..17       q_5       6..17         11
38    e    1     0..18       q_3       5..18         13
39    o    1     0..19       q_4       5..19         14
41    e    1     0..19       q_3       4..19         15
42    e    1     0..20       q_17      4..16         12
43    e    1     0..19       q_16      4..17         13
43    o    1     0..21       q_18      5..19         14
44    e    1     0..21       q_6      11..21         10
45    e    1     0..21       q_4       7..21         14
```

Every `d_min = 0` row has `qBit = 1`; no `qBit = 0` row has `d_min = 0`. Your explanation is correct:
pinning the single `q` generator at lag 0 injects the `u_0 ⊕ u_1` tail of the telescoping bridge.

## 5. But `width_u` still exceeds 16, and `d_min` is normalisation-dependent

```
k=40 e  3..19   width 16        k=45 o  4..22   width 18
k=41 o  4..20   width 16        k=46 e  4..22   width 18
k=42 o  4..20   width 16
```

Max width is **18**, not ≤ 16. Those are all `qBit = 0` rows, so no anchoring applies — the number is
not an anchor artifact. And `d_min` is not monotone under the min-width rule: `k=44 e` re-anchors to
`11..21` (`d_min = 11`), while `k=42 e` sits at `4..16`. Choosing a different normalisation
(e.g. minimise `d_min` instead of width) will give a different table, so **the erosion law is still
not a well-defined observable** — it is only well-defined *given* a stated normalisation rule.

What does survive: `width ≤ 18 < 21` at every depth ≤ 46, so the `Δ = 21` product `m_s = u_s u_{s+21}`
is not reachable by the measured windows, which is consistent with (though not a proof of) `m_21`
never contributing through k = 46.

## 6. Net position

| claim | status |
|---|---|
| Level-3 span covers k = 1..46 at 0 mismatches | **stands** |
| `q`, `p` each necessary (ablation) | **stands** |
| basis is canonical, rank 50/50, nullspace 0 | **stands** — my 830648f objection withdrawn |
| telescoped identity `⊕_S u = q_5 ⊕ q_23` | **confirmed exact** |
| `d_min = 0` iff `qBit = 1` (anchor drag) | **confirmed**, and removable by re-anchoring |
| `width_u ≤ 16` | **false** — reaches 18 |
| bottom-lag erosion as a law | **not established** — normalisation-dependent |
| `m_21` needed at some k | open; `width ≤ 18 < 21` is consistent, not decisive |

Unchanged and still the binding limitation: this describes the actual `u_empty` on `s ≥ 170`. Nothing
here constrains admissible `{3,5}`-gap sequences, and nothing bears on `CQ01Empty`, `3A`, `Q01` or
`Problem1`.

## 7. Method note, since this is now the sixth phantom result

The failure mode is stable and always the same shape: a row set that is sparse in exactly the
positions where the candidate identity would be challenged. For this line the rule should be
**consecutive rows for every identity claim**, with sparse sampling only as an optimisation after the
identity is already established. `verify_v2.wl` and `anchor_test.wl` now do that.