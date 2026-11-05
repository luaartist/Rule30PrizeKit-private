"""
Tests for Section 9 of SidewaysResetToRecon.lean:

1. recon_upper_zero_cone_of_lower_zero_tail:
   row t zero on [K0, inf)  ==>  row t+h zero on [K0+h, inf)  for all h.
   Tested on reconstructions recon a k t where a = column -1 of a finite ZBL start L,
   so that row t = zrow L t has finite support; also checks sharpness (bound K0+h is attained).
2. recon_zero_tail_iff (exact two-sided characterization):
   row t zero on [K0, inf)  <=>  recon a K0 t = recon a (K0+1) t = 0  and  row t+1 zero on [K0+1, inf).
3. Correction of the earlier "only bridge is 11" claim: enumerate driver words that take BOTH
   lower pairs 01 and 11 to 00 (i.e. mask 10 -> mask 1 in the 12-state automaton).
"""

from __future__ import annotations

import json
import random
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def zrow_table(L: list[int], T: int, D: int) -> list[list[int]]:
    """rows[t][k] = zrow L t k for 0 <= t <= T, 0 <= k <= D (L indexed by depth, L[0] ignored)."""
    width = D + T + 3
    row = [0] + [L[k] if k < len(L) else 0 for k in range(1, width)]
    rows = [row[: D + 1]]
    for _ in range(T):
        new = [0] * width
        for k in range(1, width - 1):
            new[k] = row[k + 1] ^ (row[k] | row[k - 1])
        row = new
        rows.append(row[: D + 1])
    return rows


def recon_table(a: list[int], T: int, D: int) -> list[list[int]]:
    """M[t][k] = recon a k t for 0 <= t <= T, 0 <= k <= D (needs len(a) >= T + D)."""
    M = [[0] * (D + 1) for _ in range(T + 1)]
    prev = [0] * len(a)
    curr = a[:]
    for t in range(T + 1):
        M[t][1] = curr[t]
    for k in range(2, D + 1):
        lim = len(a) - k
        nxt = [curr[t + 1] ^ (curr[t] | prev[t]) for t in range(lim)]
        for t in range(min(T + 1, lim)):
            M[t][k] = nxt[t]
        prev, curr = curr[:lim], nxt
    return M


def last_black(row: list[int]) -> int:
    idx = 0
    for k in range(1, len(row)):
        if row[k]:
            idx = k
    return idx


def test_zero_cone(trials: int = 400, seed: int = 20261105) -> dict:
    rng = random.Random(seed)
    checked = 0
    cone_failures = 0
    iff_failures = 0
    sharp = 0
    T, H, D = 6, 10, 80
    for _ in range(trials):
        W = rng.randint(1, 20)
        L = [0] + [rng.randint(0, 1) for _ in range(W)]
        if not any(L[1:]):
            L[W] = 1
        Z = zrow_table(L, T + H + D + 2, D)
        a = [Z[t][1] for t in range(len(Z))]
        M = recon_table(a, T + H, D)
        # history_eq_recon sanity
        for t in range(T + H + 1):
            for k in range(D + 1):
                assert M[t][k] == Z[t][k]
        for t in range(T + 1):
            m = last_black(M[t])
            K0 = m + 1
            if K0 + H + 2 > D:
                continue
            checked += 1
            # (1) cone
            for h in range(H + 1):
                if any(M[t + h][k] for k in range(K0 + h, D + 1)):
                    cone_failures += 1
            # sharpness: the edge is exactly at m + h (zrow_edge) when m >= 1
            if m >= 1 and all(last_black(M[t + h]) == m + h for h in range(H + 1)):
                sharp += 1
            # (2) iff, tested at every K0' in [1, D-2]
            for K in range(1, D - 2):
                lhs = all(M[t][k] == 0 for k in range(K, D + 1))
                rhs = (
                    M[t][K] == 0
                    and M[t][K + 1] == 0
                    and all(M[t + 1][k] == 0 for k in range(K + 1, D))
                )
                if lhs != rhs:
                    iff_failures += 1
    return {
        "row_tests": checked,
        "cone_failures": cone_failures,
        "iff_failures_over_all_K": iff_failures,
        "rows_where_cone_bound_is_attained_exactly_for_h_0_to_10": sharp,
    }


def step(p: tuple[int, int], u: int) -> tuple[int, int]:
    return (p[1], u ^ (p[0] | p[1]))


def run(p: tuple[int, int], w) -> tuple[int, int]:
    for u in w:
        p = step(p, u)
    return p


def enumerate_bridges(max_len: int = 8) -> dict:
    """Words w with run(01, w) == run(11, w) == 00 (mask 10 -> mask 1), and the minimal ones
    (no proper prefix already reaches 00 from both)."""
    by_len = {}
    minimal = []
    for n in range(1, max_len + 1):
        words = []
        for bits in product([0, 1], repeat=n):
            if run((0, 1), bits) == (0, 0) and run((1, 1), bits) == (0, 0):
                words.append("".join(map(str, bits)))
                if not any(
                    run((0, 1), bits[:j]) == (0, 0) and run((1, 1), bits[:j]) == (0, 0)
                    for j in range(1, n)
                ):
                    minimal.append("".join(map(str, bits)))
        by_len[n] = len(words)
    return {
        "count_by_length": by_len,
        "minimal_bridges_up_to_len": minimal,
        "contains_11": "11" in minimal,
        "contains_11111": "11111" in minimal,
    }


def main() -> None:
    report = {
        "zero_cone_and_zero_tail_iff": test_zero_cone(),
        "bridges_from_black_reset_to_00": enumerate_bridges(8),
    }
    out = HERE / "zero_cone_and_bridges_summary.json"
    out.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

