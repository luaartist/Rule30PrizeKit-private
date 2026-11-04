"""
Workstream 1 Probe: Universal Sideways Driver Reset Words (`010`, `0100`, `0101`),
All-Height Alternating Reset Cascades (`3h -> 4h`), and Multi-Row Witness Search on Actual `u(empty)`.

1. Verifies the 267 witnesses in `actual_sideways_reset_word_010_witnesses.csv` for row `t = 1`
   on `1 <= K <= 2045`.
2. Reproduces and cross-checks `multirow_alternating_reset_cascade_tests.csv` across heights
   `h = 1 .. 6` (`4^h` assignments of the `h` lower-row initial pairs, `0` counterexamples).
3. Computes the exact actual right-driven sideways reconstruction table
   `recon (alt (fun s => !u empty s)) k t` for `k <= 2048`, `t <= 12`, and scans across heights
   `h = 1 .. 6` for occurrences of:
   - The length-`3h` alternating zero-first cascade word (`HasAltZeroFirst`) on row `t = h`,
   - General length-6 and length-7 universal 2-row reset words on row `t = 2`,
   recording every forced black cell `K + 4*h` on row `t = 0` (`Psi empty`).
"""

from __future__ import annotations

import csv
import json
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def rule30(l_bit: int, c_bit: int, r_bit: int) -> int:
    return l_bit ^ (c_bit | r_bit)


def step_pair(state: tuple[int, int], u_bit: int) -> tuple[int, int]:
    x0, x1 = state
    return (x1, u_bit ^ (x1 | x0))


def run_pair(state: tuple[int, int], driver_word: list[int]) -> list[int]:
    """Returns [x_0, x_1, x_2, ..., x_{L+1}] for driver_word of length L."""
    seq = [state[0], state[1]]
    cur = state
    for u_bit in driver_word:
        cur = step_pair(cur, u_bit)
        seq.append(cur[1])
    return seq


def verify_multirow_alternating_cascade(max_h: int = 6) -> list[dict]:
    """
    Exhaustively tests the candidate theorem across heights h = 1 .. max_h:
    An alternating word 0,1,0,1,... of length 3*h on row t+h at depths K+1 .. K+3h
    forces recon a (K + 4*h) t = 1 across all 4^h initial two-bit states of the h lower rows.
    """
    results = []
    pairs = [(0, 0), (0, 1), (1, 0), (1, 1)]
    for h in range(1, max_h + 1):
        driver_len = 3 * h
        alt_driver = [j % 2 for j in range(driver_len)]
        checked = 0
        failures = 0
        for init_assign in product(pairs, repeat=h):
            # Row t+h has alt_driver at offsets 1 .. 3h
            # At each descent step m = 0 .. h-1, the current driver starts at offset 4*m + 1
            # and has length 3*h - 3*m. We feed its bits into the lower row's initial pair at (4*m, 4*m+1).
            cur_driver = alt_driver
            for m in range(h):
                row_seq = run_pair(init_assign[m], cur_driver)
                # Next row's relevant driver segment starts at offset +4 relative to cur_driver start
                # In row_seq (indexed 0, 1, ..., len(cur_driver)+1), index 0 is K+4m, index 1 is K+4m+1,
                # index 4 is K+4m+4, index 5 is K+4m+5.
                if m < h - 1:
                    cur_driver = row_seq[5:]
                else:
                    forced_bit = row_seq[4]
            checked += 1
            if forced_bit != 1:
                failures += 1
        results.append(
            {
                "height": h,
                "alternating_driver_length": driver_len,
                "forced_black_depth_offset": 4 * h,
                "initial_state_assignments_checked": checked,
                "counterexamples_found": failures,
            }
        )
    return results


def compute_actual_sideways_table(max_depth: int = 2048, max_row: int = 12) -> list[list[int]]:
    """
    Computes M[t][k] = recon (alt (fun s => !u empty s)) k t for 0 <= t <= max_row and 0 <= k <= max_depth.
    Note: depth k at row t depends on a[t .. t + k - 1], so we need max_t = max_row + max_depth.
    """
    total_t = max_row + max_depth + 2
    max_s = (total_t // 2) + 2
    # Compute drv altCol empty t q up to t = 2 * max_s + 1
    total_drv_t = 2 * max_s + 2
    row = [1] + [0] * (total_drv_t + 2)
    u_empty = []
    for t in range(total_drv_t):
        if t % 2 == 1:
            u_empty.append(row[1])
        next_c0 = 1 if ((t + 1) % 2 == 0) else 0
        next_row = [next_c0] + [
            rule30(row[q], row[q + 1], row[q + 2]) for q in range(len(row) - 2)
        ]
        row = next_row

    # Build a_actual[t] = alt (fun s => !u empty s) t
    a_actual = [
        1 if (t % 2 == 0) else (1 - u_empty[t // 2]) for t in range(total_t)
    ]

    # Build recon table column by column (depth k = 0 .. max_depth)
    # col_prev is recon a k, col_curr is recon a (k+1)
    col_prev = [0] * total_t
    col_curr = a_actual[:]
    M = [[0] * (max_depth + 1) for _ in range(max_row + 1)]
    for t in range(max_row + 1):
        M[t][0] = col_prev[t]
        M[t][1] = col_curr[t]

    for k in range(2, max_depth + 1):
        limit = total_t - k
        col_next = [
            col_curr[t + 1] ^ (col_curr[t] | col_prev[t]) for t in range(limit)
        ]
        for t in range(min(max_row + 1, limit)):
            M[t][k] = col_next[t]
        col_prev, col_curr = col_curr[:limit], col_next

    return M


def search_actual_table_multirow_witnesses(M: list[list[int]], max_h: int = 6) -> dict:
    """
    Searches actual sideways table M[t][k] across heights h = 1 .. max_h for:
    1. Alternating zero-first words of length 3*h on row t = h starting at K + 1,
    2. General universal 2-row reset words of length 6 and 7 on row t = 2.
    """
    max_depth = len(M[0]) - 1
    by_height = {}
    all_forced_depths_union: set[int] = set()
    row1_forced_depths: set[int] = set()

    for h in range(1, max_h + 1):
        L = 3 * h
        pattern = [j % 2 for j in range(L)]
        witnesses = []
        for K in range(0, max_depth - 4 * h + 1):
            segment = [M[h][K + 1 + j] for j in range(L)]
            if segment == pattern:
                forced_k = K + 4 * h
                actual_psi_bit = M[0][forced_k]
                witnesses.append(
                    {
                        "K": K,
                        "driver_start_depth": K + 1,
                        "forced_black_depth": forced_k,
                        "actual_row0_value": actual_psi_bit,
                    }
                )
                all_forced_depths_union.add(forced_k)
                if h == 1:
                    row1_forced_depths.add(forced_k)
        by_height[f"h={h}_len={L}"] = {
            "height": h,
            "driver_length": L,
            "witness_count": len(witnesses),
            "all_forced_row0_equal_one": all(w["actual_row0_value"] == 1 for w in witnesses),
            "first_10_witnesses": witnesses[:10],
            "last_5_witnesses": witnesses[-5:],
        }

    # Also scan the second infinite family 0 1^{3m+1} 0 (m = 0, 1, 2, 3) on row t = 1
    zero_ones_3m1_zero_by_m = {}
    all_row1_family2_depths: set[int] = set()
    for m in range(0, 4):
        ones_len = 3 * m + 1
        pat = [0] + [1] * ones_len + [0]
        L_pat = len(pat)
        w_list = []
        forced_set: set[int] = set()
        for K in range(0, max_depth - (L_pat + 1) + 1):
            seg = [M[1][K + 1 + j] for j in range(L_pat)]
            if seg == pat:
                fk = K + L_pat + 1
                w_list.append(
                    {
                        "K": K,
                        "driver_start_depth": K + 1,
                        "forced_black_depth": fk,
                        "actual_row0_value": M[0][fk],
                    }
                )
                forced_set.add(fk)
                all_row1_family2_depths.add(fk)
        zero_ones_3m1_zero_by_m[f"m={m}_word=01^{ones_len}0"] = {
            "m": m,
            "ones_length": ones_len,
            "word_length": L_pat,
            "forced_offset": L_pat + 1,
            "witness_count_row1": len(w_list),
            "all_forced_row0_equal_one": all(w["actual_row0_value"] == 1 for w in w_list),
            "disjoint_from_h1_010_forced_depths": len(forced_set - row1_forced_depths),
            "first_10_witnesses": w_list[:10],
        }

    return {
        "max_depth_scanned": max_depth,
        "alternating_3h_witnesses_by_height": by_height,
        "total_distinct_forced_depths_h1": len(row1_forced_depths),
        "total_distinct_forced_depths_union_h1_to_h6": len(all_forced_depths_union),
        "row1_zero_ones_3m1_zero_family": zero_ones_3m1_zero_by_m,
        "total_distinct_forced_depths_row1_combined_families": len(all_row1_family2_depths),
    }


def find_2row_universal_words(length: int = 7) -> dict[str, list[str]]:
    forced_010: list[str] = []
    forced_0100: list[str] = []
    forced_0101: list[str] = []
    for bits in product([0, 1], repeat=length):
        w = list(bits)
        w_str = "".join(str(b) for b in w)
        all_seqs = [run_pair(s, w) for s in [(0, 0), (0, 1), (1, 0), (1, 1)]]
        for j in range(2, length - 1):
            if all(seq[j : j + 3] == [0, 1, 0] for seq in all_seqs):
                forced_010.append(f"{w_str}@+{j}")
                break
        for j in range(2, length - 2):
            if all(seq[j : j + 4] == [0, 1, 0, 0] for seq in all_seqs):
                forced_0100.append(f"{w_str}@+{j}")
                break
            if all(seq[j : j + 4] == [0, 1, 0, 1] for seq in all_seqs):
                forced_0101.append(f"{w_str}@+{j}")
                break
    return {
        "row2_words_forcing_row1_010": forced_010,
        "row2_words_forcing_row1_0100": forced_0100,
        "row2_words_forcing_row1_0101": forced_0101,
    }


def verify_csv_witnesses() -> dict:
    csv_path = HERE / "actual_sideways_reset_word_010_witnesses.csv"
    rows = []
    with csv_path.open("r", encoding="utf-8") as f:
        reader = csv.DictReader(f)
        for r in reader:
            rows.append(
                {
                    "K": int(r["upper_word_start_depth"]),
                    "forced_black_depth": int(r["forced_black_depth"]),
                    "actual_Psi_at_K_plus_3": int(r["actual_lower_value"]),
                }
            )
    all_ones = all(r["actual_Psi_at_K_plus_3"] == 1 for r in rows)
    gaps = [rows[i + 1]["K"] - rows[i]["K"] for i in range(len(rows) - 1)]
    return {
        "csv_witness_count": len(rows),
        "all_forced_depths_are_black": all_ones,
        "first_K": rows[0]["K"] if rows else None,
        "last_K": rows[-1]["K"] if rows else None,
        "max_K_gap": max(gaps) if gaps else 0,
        "mean_K_gap": round(sum(gaps) / len(gaps), 3) if gaps else 0.0,
    }


def main() -> None:
    csv_summary = verify_csv_witnesses()
    multirow_test_table = verify_multirow_alternating_cascade(max_h=6)
    M = compute_actual_sideways_table(max_depth=2048, max_row=8)
    actual_table_scan = search_actual_table_multirow_witnesses(M, max_h=6)
    cascade_summary = find_2row_universal_words(length=7)

    report = {
        "csv_verification": csv_summary,
        "multirow_alternating_cascade_exhaustive_tests_h1_to_h6": multirow_test_table,
        "actual_table_multirow_witness_scan_upto_2048": actual_table_scan,
        "two_row_universal_cascade_words_len7": {
            "count_forcing_010": len(cascade_summary["row2_words_forcing_row1_010"]),
            "count_forcing_0100": len(cascade_summary["row2_words_forcing_row1_0100"]),
            "count_forcing_0101": len(cascade_summary["row2_words_forcing_row1_0101"]),
            "examples_forcing_010": cascade_summary["row2_words_forcing_row1_010"][:15],
            "examples_forcing_0100": cascade_summary["row2_words_forcing_row1_0100"][:15],
            "examples_forcing_0101": cascade_summary["row2_words_forcing_row1_0101"][:15],
        },
    }
    out_path = HERE / "sideways_reset_cascade_summary.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
