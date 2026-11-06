# Three independent implementations, and the one that disagreed

`rule30_validator.wl` → `wl_out.txt`. Wolfram is installed here
(`C:\Program Files\Wolfram Research\WolframScript\wolframscript.exe`), so the cross-check you have been
running by hand is a script. Third implementation: **Wolfram** (vectorised `RotateLeft` step, own
sampling loop), against **Python** (`u_empty_export.py`, exact ints) and **Lean**
(`CQ_Bridged.lean`, kernel). Three languages, three algorithms, one object.

## Agreement after the fix

| quantity | Python (N=4000) | Wolfram (N=401) | Lean |
|---|---|---|---|
| checkpoints `s=0,1,2,146,151,153,154,157` | `1,0,0,1,1,0,1,1` | `1,0,0,1,1,0,1,1` | theorems `u_146…u_157`, plus `ubPrefix_154` |
| gap alphabet, cut at 0-based 145 | `{3,5}` | `{3,5}` | `gaps_are_3_or_5` (cut 146) |
| gap alphabet, cut at 0-based 144 | `{2,3,5}` | `{2,3,5}` | — |
| `p(n)`, n=1..10 | `2,3,5,8,11,13,16,19,22,25` | identical | — |
| `Δp = p(n)−p(n−1)` | `1,2,3,3,2,3,3,3,3` | identical | — |
| `#right-special(n)`, n=1..10 | `1,2,3,3,2,3,3,3,3` | identical | — |
| driver flip `t0=61` → first differing `s` | 32 | 32 | — |
| driver flip `t0=301` → first differing `s` | 151 | 151 | — |

So the load-bearing measurements now carry three independent derivations, and the two cross-language
checks agree to the symbol.

## The disagreement was mine, in Wolfram, and it was an index convention

First run of the Wolfram file:

```
checkpoints -> {1, 0, 1, 1, 1, 0, 1, 1}        <- s=2 gave 1, expected 0
gap alphabet (post-onset) -> {1, 2}            <- expected {3, 5}
p(n) -> 2, 3, 4, 5, 7, 9, 11, 14, 17, 20       <- expected 2, 3, 5, 8, ...
```

Cause: the loop steps *then* samples, so `cur` holds row `t+1`; sampling on `OddQ[t]` therefore read
rows `2, 4, 6, …` — the **even** times — while the spec says `u(s)` is the cell at physical time
`2s+1`. Changing `OddQ` to `EvenQ` fixed every line at once. Same species as the `Split`-based gap
function, the ANF bit order, and the `-SimpleMatch` pattern: the computation is right and the
convention is wrong, and the wrong version looks like a substantive finding (`{1,2}` gaps, complexity
`2,3,4,5,7,…`).

**What caught it:** the Python and Lean numbers, which said `{3,5}` and `2,3,5,8,…`. That is what a third
implementation is for.

## Also confirmed, from the same run

- `#right-special(n) = p(n) − p(n−1)` (Cassaigne) holds in Wolfram too, with the same small-`n` edge
  effect at `n = 2`.
- The Wolfram cut is **1-based**: `from = F` there means 0-based `≥ F − 1`. Its `≥146 → {3,5}` and
  `≥145 → {2,3,5}` are the same statement as Python's `≥145 → {3,5}` and `≥144 → {2,3,5}`, and they
  re-confirm the T8 correction: the last offending gap starts at 0-based 144, so 145 is the minimal
  cut and 146 is the sound-but-not-minimal one used in Lean.
- The injected-defect result survives translation: first divergence at `s = ⌊(t0+1)/2⌋` exactly, then
  persistence — the causal cone, seen from a third language.

## Not claimed

Nothing here moves the growth statement, `CQ01Empty`, `Q01`, `3A` or `Problem1`. What it does is put the
measurements on three independent legs, and remove one live way for me to be wrong about them.
