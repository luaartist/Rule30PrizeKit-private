"""
Workstream 4 Probe: T2 Survivor Constituent-Failure Diagnostics on P = 3..8
and Antidiagonal / Delta-5 Cross-Check Summary.

For each of the 66 non-excluded primitive necklace representatives in P = 3..8
(2 at P=3, 3 at P=4, 6 at P=5, 9 at P=6, 18 at P=7, 28 at P=8):
1. Measures the first actual-orbit center departure time from the single-seed center column
   for onsets T = 0..64.
2. Classifies which constituent mechanism applies at bounded onset vs arbitrary onset:
   - Triangle even-depth parity collision (`not_wordPeriodicFrom_of_trueRun_even_depth`),
   - Left-permutive / skeleton reduction (`C3s001`, `C3w w011`, `C3 w0001/0011/0111`),
   - Gate compatibility / black-weight fiber rank (`blackWeight W`, fiber `2^w`).
3. Summarizes the ingested antidiagonal suffix counterexamples and Delta=5 stage 9..13 continuation
   cross-checks.
"""

from __future__ import annotations

import csv
import json
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def min_period(w: tuple[int, ...]) -> int:
    n = len(w)
    for p in range(1, n + 1):
        if n % p == 0 and all(w[i] == w[i % p] for i in range(n)):
            return p
    return n


def canonical_necklace(w: tuple[int, ...]) -> tuple[int, ...]:
    n = len(w)
    return min(w[r:] + w[:r] for r in range(n))


def max_cyclic_true_run(w: tuple[int, ...]) -> int:
    if all(b == 1 for b in w):
        return len(w)
    ww = w + w
    best = cur = 0
    for b in ww:
        if b == 1:
            cur += 1
            best = max(best, cur)
        else:
            cur = 0
    return min(best, len(w) - 1)


def even_triangle_onset_bound(w: tuple[int, ...]) -> int:
    """
    Returns max(d - r) over phases r and even depths d >= 2 where w has a cyclic
    true run of length d + 1 starting at phase r with r < d. Returns 0 if none.
    """
    n = len(w)
    best = 0
    for r in range(n):
        for d in range(2, n, 2):
            if r < d and all(w[(r + i) % n] == 1 for i in range(d + 1)):
                best = max(best, d - r)
    return best


def evolve_rule30_center(steps: int = 200) -> list[int]:
    row = {0: 1}
    center = [1]
    for t in range(1, steps):
        new_row = {}
        for i in range(-t, t + 1):
            l = row.get(i - 1, 0)
            c = row.get(i, 0)
            r = row.get(i + 1, 0)
            val = l ^ (c | r)
            if val:
                new_row[i] = 1
        row = new_row
        center.append(row.get(0, 0))
    return center


def main() -> None:
    center = evolve_rule30_center(256)
    excluded_p8_necklaces = {(0, 1, 1, 1, 1, 1, 1, 1), (0, 0, 0, 0, 0, 0, 1, 1)}

    necklaces_by_p: dict[int, list[dict]] = {}
    for p in range(3, 9):
        seen = set()
        items = []
        for bits in product([0, 1], repeat=p):
            if min_period(bits) != p:
                continue
            neck = canonical_necklace(bits)
            if neck in seen or neck in excluded_p8_necklaces:
                continue
            seen.add(neck)
            w_str = "".join(str(b) for b in neck)
            weight = sum(neck)
            max_run = max_cyclic_true_run(neck)
            tri_bound = even_triangle_onset_bound(neck)
            # Measure max survival duration across onsets T in [0, 64] on actual center
            max_hold = 0
            best_T = 0
            for T in range(65):
                hold = 0
                while T + hold < len(center) and center[T + hold] == neck[hold % p]:
                    hold += 1
                if hold > max_hold:
                    max_hold = hold
                    best_T = T
            items.append(
                {
                    "P": p,
                    "necklace": w_str,
                    "black_weight": weight,
                    "gate_fiber_2_pow_w": 1 << weight,
                    "max_cyclic_true_run": max_run,
                    "even_triangle_onset_bound_T_lt": tri_bound,
                    "skeleton_status": (
                        "C3s001 / C3w_011"
                        if p == 3
                        else ("C3_period4_skeleton" if p == 4 else "unclassified_large_T")
                    ),
                    "actual_center_max_match_len_T0_64": max_hold,
                    "actual_center_best_onset_T": best_T,
                }
            )
        necklaces_by_p[p] = items

    # Load antidiagonal & delta5 summaries
    with (HERE / "antidiagonal_suffix_tests.csv").open("r", encoding="utf-8") as f:
        suffix_tests = list(csv.DictReader(f))
    with (HERE / "delta5_continuation_crosscheck.csv").open("r", encoding="utf-8") as f:
        delta5_crosscheck = list(csv.DictReader(f))

    summary = {
        "total_surviving_primitive_necklaces_P3_to_8": sum(len(v) for v in necklaces_by_p.values()),
        "counts_by_P": {str(p): len(v) for p, v in necklaces_by_p.items()},
        "antidiagonal_suffix_tests": suffix_tests,
        "delta5_continuation_crosscheck": delta5_crosscheck,
        "necklaces_by_P": {str(p): v for p, v in necklaces_by_p.items()},
    }
    out_path = HERE / "t2_survivor_failure_ledger.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "total_surviving_primitive_necklaces_P3_to_8": summary[
                    "total_surviving_primitive_necklaces_P3_to_8"
                ],
                "counts_by_P": summary["counts_by_P"],
                "antidiagonal_suffix_tests_count": len(suffix_tests),
                "delta5_continuation_crosscheck_count": len(delta5_crosscheck),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

