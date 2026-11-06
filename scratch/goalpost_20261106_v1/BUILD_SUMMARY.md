# BUILD.lean — four targets stated, one proved, four `sorry`s

The file has the packed bridge proved (`drv_eq_testBit`), the factor complexity infrastructure
(`pCount`), and four targets stated with `sorry`:

| build | target | status |
|---|---|---|
| **1** | `periodic_bounds_factors` — the ρ-map counting lemma | `sorry` (pure combinatorics) |
| **2a** | `uEmpty_dioph` — the driven half is Diophantine | `sorry` |
| **2b** | `uEmpty_poly` — polynomial form follows | `sorry` |
| **3** | `certTree_sound` — the certificate tree | `sorry` |
| **4** | `reverse_test` — the only way the claim can die | `sorry` |
| **5** | `stationary_target` — `∀n, p(n+1) > p(n)` | `sorry` (the wall) |

All five are the honest open obligations. None is proved. The infrastructure to attempt them is
in the same file: the packed bridge (`drv_eq_testBit`, proved), the factor counting (`pCount`),
and the trace function.
