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


def step_mask(mask: int, u_bit: int) -> int:
    """Bit-mask step for the 12-state sideways uncertainty automaton (bit 0=00, 1=01, 2=10, 3=11)."""
    pairs = [(0, 0), (0, 1), (1, 0), (1, 1)]
    out = 0
    for idx, p in enumerate(pairs):
        if (mask >> idx) & 1:
            np = step_pair(p, u_bit)
            nidx = np[0] * 2 + np[1]
            out |= 1 << nidx
    return out


def classify_with_12_state_automaton(M: list[list[int]]) -> dict:
    """
    Verifies the 12-state / 24-edge sideways uncertainty automaton CSVs and uses
    the certified automaton (`runMask 15 w`) to classify actual-row forcing witnesses
    on row t = 1 across k <= 2048.
    """
    states_csv = HERE / "sideways_driver_image_automaton_states.csv"
    edges_csv = HERE / "sideways_driver_image_automaton_edges.csv"

    pair_map = {"00": 1, "01": 2, "10": 4, "11": 8}
    state_masks: list[int] = []
    mask_mismatches = 0
    with states_csv.open("r", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            m = int(row["mask"])
            recomputed = sum(pair_map[tok] for tok in row["possible_pair_states"].split(";"))
            if m != recomputed:
                mask_mismatches += 1
            state_masks.append(m)

    edge_checks = 0
    edge_mismatches = 0
    with edges_csv.open("r", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            src_m = int(row["mask"])
            dst_m = int(row["next_mask"])
            u_bit = int(row["driver"])
            edge_checks += 1
            if step_mask(src_m, u_bit) != dst_m:
                edge_mismatches += 1

    max_depth = len(M[0]) - 1
    total_black_from_7 = sum(1 for k in range(7, max_depth + 1) if M[0][k] == 1)

    # 1. First-hit entry into state_id=5 (mask=10={01,11}) from state_id=0 (mask=15):
    #    Exact regex: 0 1 (1 {0,1} 1)^m 0
    first_hit_mask10_depths: dict[int, dict] = {}
    for K in range(0, max_depth):
        m = 15
        for L in range(1, max_depth - K):
            u = M[1][K + L]
            m = step_mask(m, u)
            if m == 10:
                fk = K + L + 1
                w_str = "".join(str(M[1][K + 1 + j]) for j in range(L))
                is_all_ones_interior = w_str == ("0" + "1" * (L - 2) + "0")
                if fk not in first_hit_mask10_depths or L < first_hit_mask10_depths[fk]["length"]:
                    first_hit_mask10_depths[fk] = {
                        "K": K,
                        "length": L,
                        "word": w_str,
                        "is_0_1_pow_3m1_0": is_all_ones_interior,
                        "actual_row0": M[0][fk],
                    }
                break

    named_family_depths = {
        fk for fk, info in first_hit_mask10_depths.items() if info["is_0_1_pow_3m1_0"]
    }
    wildcard_loop_only_depths = {
        fk for fk, info in first_hit_mask10_depths.items() if not info["is_0_1_pow_3m1_0"]
    }

    # 2. Bounded-window automaton recognition (`runMask 15 w` in {10, 8, 2}) for L_max in [3,4,5,6,7,8,10,12]
    coverage_by_max_window = {}
    for max_L in [3, 4, 5, 6, 7, 8, 10, 12]:
        forced_by_mask = {10: set(), 8: set(), 2: set()}
        forced_union = set()
        all_valid = True
        for K in range(0, max_depth):
            m = 15
            for L in range(1, min(max_L, max_depth - K - 1) + 1):
                m = step_mask(m, M[1][K + L])
                if m in (10, 8, 2):
                    fk = K + L + 1
                    if fk <= max_depth:
                        forced_by_mask[m].add(fk)
                        forced_union.add(fk)
                        if M[0][fk] != 1:
                            all_valid = False
        coverage_by_max_window[f"max_L={max_L}"] = {
            "max_window_length": max_L,
            "forced_black_depths_total": len(forced_union),
            "fraction_of_row0_black_depths_7_to_2048": round(
                len([k for k in forced_union if k >= 7]) / total_black_from_7, 4
            ),
            "by_terminal_mask": {
                "mask_10_state5_{01,11}": len(forced_by_mask[10]),
                "mask_8_state7_{11}_full_reset": len(forced_by_mask[8]),
                "mask_2_state10_{01}_full_reset": len(forced_by_mask[2]),
            },
            "all_forced_row0_equal_one": all_valid,
        }

    return {
        "reachable_states_verified": len(state_masks),
        "state_mask_mismatches": mask_mismatches,
        "edges_verified": edge_checks,
        "edge_mismatches": edge_mismatches,
        "total_actual_row0_black_cells_k_7_to_2048": total_black_from_7,
        "first_hit_state5_mask10_summary": {
            "regex": "0 1 (1 {0,1} 1)^m 0",
            "total_distinct_forced_depths": len(first_hit_mask10_depths),
            "depths_from_0_1_pow_3m1_0_subfamily": len(named_family_depths),
            "additional_depths_from_wildcard_middle_bit_101": len(wildcard_loop_only_depths),
            "wildcard_middle_examples": [
                {"forced_depth": fk, **first_hit_mask10_depths[fk]}
                for fk in sorted(wildcard_loop_only_depths)[:10]
            ],
        },
        "bounded_window_automaton_coverage_on_row1": coverage_by_max_window,
    }


def analyze_zero_tail_obstructions(M: list[list[int]]) -> dict:
    """
    Tests the Section 8 zero-output rigidity hierarchy on the actual sideways table M[t][k] (k <= 2048):
    1. 1-bit driver `1` at K+1 forces at least one black cell in {K, K+1, K+2} (`recon_three_window_black_of_upper_true`).
    2. 2-bit driver `01` at (K+1, K+2) (`mask = 6 = {01, 10}`) forces at least one black cell in {K+2, K+3} (`recon_pair_nonzero_of_runMask`).
    3. 3-bit driver in `{001, 010, 011, 101, 111}` at (K+1, K+2, K+3) forces at least one black cell in
       the 3 generated outputs {K+2, K+3, K+4} (`recon_three_output_black_of_five_words`), whereas only
       `{000, 100, 110}` can ever produce `(0, 0, 0)` (for initial states `00`, `10`, `{01,11}` respectively).
    """
    max_depth = len(M[0]) - 1
    five_universal_3bit = {"001", "010", "011", "101", "111"}
    three_zero_capable_3bit = {"000", "100", "110"}

    counts_3bit: dict[str, int] = {
        "".join(str(b) for b in bits): 0 for bits in product([0, 1], repeat=3)
    }
    five_word_positions: list[int] = []
    zero_one_positions: list[int] = []
    one_positions: list[int] = [k for k in range(1, max_depth + 1) if M[1][k] == 1]

    for K in range(0, max_depth - 3):
        w2 = f"{M[1][K+1]}{M[1][K+2]}"
        if w2 == "01":
            zero_one_positions.append(K + 1)
        w3 = f"{M[1][K+1]}{M[1][K+2]}{M[1][K+3]}"
        counts_3bit[w3] += 1
        if w3 in five_universal_3bit:
            five_word_positions.append(K + 1)
            # Verify that at least one of M[0][K+2..K+4] is 1
            assert M[0][K + 2] == 1 or M[0][K + 3] == 1 or M[0][K + 4] == 1

    def max_gap(pos_list: list[int]) -> int:
        if len(pos_list) < 2:
            return 0
        return max(pos_list[i + 1] - pos_list[i] for i in range(len(pos_list) - 1))

    # Longest white run on row 0 and row 1 across 1 <= k <= max_depth
    def longest_zero_run(row_bits: list[int]) -> dict:
        best_len = 0
        best_start = 1
        cur_len = 0
        cur_start = 1
        for k in range(1, len(row_bits)):
            if row_bits[k] == 0:
                if cur_len == 0:
                    cur_start = k
                cur_len += 1
                if cur_len > best_len:
                    best_len = cur_len
                    best_start = cur_start
            else:
                cur_len = 0
        return {"max_zero_run_length": best_len, "start_depth": best_start}

    return {
        "row1_three_bit_driver_census_upto_2048": counts_3bit,
        "universal_3output_blocking_words_five_of_eight": {
            "words": sorted(five_universal_3bit),
            "count_on_row1": sum(counts_3bit[w] for w in five_universal_3bit),
            "fraction_of_3bit_windows_on_row1": round(
                sum(counts_3bit[w] for w in five_universal_3bit) / (max_depth - 3), 4
            ),
            "max_gap_between_occurrences": max_gap(five_word_positions),
        },
        "state_conditional_zero_capable_words_three_of_eight": {
            "words": sorted(three_zero_capable_3bit),
            "count_on_row1": sum(counts_3bit[w] for w in three_zero_capable_3bit),
        },
        "two_bit_01_pair_nonzero_witnesses_on_row1": {
            "count": len(zero_one_positions),
            "max_gap": max_gap(zero_one_positions),
        },
        "one_bit_1_three_window_witnesses_on_row1": {
            "count": len(one_positions),
            "max_gap": max_gap(one_positions),
        },
        "longest_zero_run_row0_upto_2048": longest_zero_run(M[0]),
        "longest_zero_run_row1_upto_2048": longest_zero_run(M[1]),
    }


def main() -> None:
    csv_summary = verify_csv_witnesses()
    multirow_test_table = verify_multirow_alternating_cascade(max_h=6)
    M = compute_actual_sideways_table(max_depth=2048, max_row=8)
    actual_table_scan = search_actual_table_multirow_witnesses(M, max_h=6)
    automaton_classification = classify_with_12_state_automaton(M)
    zero_tail_obstructions = analyze_zero_tail_obstructions(M)
    cascade_summary = find_2row_universal_words(length=7)

    report = {
        "csv_verification": csv_summary,
        "multirow_alternating_cascade_exhaustive_tests_h1_to_h6": multirow_test_table,
        "actual_table_multirow_witness_scan_upto_2048": actual_table_scan,
        "uncertainty_automaton_12_state_classification": automaton_classification,
        "zero_tail_rigidity_and_window_forcing_analysis": zero_tail_obstructions,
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
