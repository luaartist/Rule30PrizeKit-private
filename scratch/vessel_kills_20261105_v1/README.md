# vessel_kills_20261105_v1 — probe outputs for the vessel proposal

Executes the cheap kill checks from `Wolfram-30-Notes/notes/rule30-lie-vessel-proposal.md` (commit
`6f9b994`). Full write-up: `VESSEL_KILL_RESULTS.md`.

Date: 2026-11-05. Pure Python 3, no third-party packages.
Run from this directory: `python probe_vessel_kills.py` and `python probe_vessel_kills2.py`.

| file | contents |
|---|---|
| `probe_vessel_kills.py` | K2 point symmetries, K3 `2^n` vs Lie dimensions, K4 dimension algebra, K6 ring-orbit enumeration |
| `probe_vessel_kills2.py` | K6 explanation (the `0^L` fixed point) and the `T = id` invariant table |
| `run_k1_k6.txt` | captured output of the first |
| `run_k6b_invariants.txt` | captured output of the second |
| `source_274_empty_right_clock_probe_results.json` | the file that contains `margin_B: 274` — see K5 |
| `VESSEL_KILL_RESULTS.md` | the report |

## Result in one line

**The vessel fails at step 4 (`Φ ∘ F = T ∘ Φ`) for any non-trivial group action**, because Rule 30 has
a fixed point `0^L` and equivariance at a fixed point forces the colour to be fixed under `T`. This uses
only `30 : 0 ↦ 0`; it is not specific to E8, to SU(3), or to Rule 30.

## Error connectors

| id | class |
|---|---|
| `EC-VESSEL-FIXEDPOINT` | group-action equivariance vs. an ECA with a fixed point |
| `EC-VESSEL-DIM` | Lie representation vs. `n`-window Koopman space (no cited dim is `2^n`) |
| `EC-VESSEL-274` | `margin_B = 302 − 4p` — 274 is a relabelling of `p = 7`, not a constant |
| `EC-VESSEL-729` | 729 is `27²`, reducible, and absent from Irges–Zoupanos |

## Boundaries

- **Nothing here touches `CQ01Empty`.** The open obligation remains `Unbounded010` for `aPsi` or for the
  gate driver.
- `274` was located, contrary to the proposal's assumption that it was unrecorded. It is `margin_B` in
  `empty_right_clock_probe_results.json`, an affine function of the window length.
- Literature question 1 from the proposal's §7 (CA ↔ Lie representations) is **unanswered**: the
  Perplexity tool is unavailable in this environment and web search found no direct prior construction.
  That is a gap in coverage, not a negative result, and it is recorded as such.