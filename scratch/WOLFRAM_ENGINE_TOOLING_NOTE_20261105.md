# Note (2026-11-05): Wolfram Engine available locally — independent second engine for Rule 30 checks

- Local install: Wolfram Engine 14.2 via `C:\Program Files\Wolfram Research\WolframScript\wolframscript.exe`
  (also `mpmath 1.4.1` in Python 3.12).
- **WS5 ledger independently confirmed.** `CellularAutomaton[30, {{1},0}, {N-1, {{0}}}]` reproduces
  `dyadicCheckpoints` exactly: D_N = 2A_N − N = {2, 6, 14, −44, −40, 170, 218} at N = 16, 64, …, 65536.
  It is still not evaluated inside the Lean kernel; it is now confirmed by two independent implementations
  (Python, Wolfram). Script: [`wolfram_rule30_crosscheck.wls`](center_frequency_and_729_orbit_20261104_v1/wolfram_rule30_crosscheck.wls).
- `FindTransientRepeat` finds no eventual repetition in the first 65,536 centre cells. That is consistent with
  Problem 1 but **not evidence of it**: finite data cannot decide eventual periodicity.
- **Cross-domain check of the WS5 Lean lemmas.** On the 500 periodic colour rings of the recovered point-cloud
  grid (`c:\Users\walla\source\repos\point_cloud_lineage_audit`), the count-only bound from
  `minimal_period_of_coprime_block_sum` / `no_smaller_period_of_coprime_block` is respected 500/500 and tight on 476.
- **Next independent recomputations to schedule:** `u(empty)` sideways rows and the 267/297 reset-witness ledgers
  (WS1), and the 389/728 period-7 control (WS5).

