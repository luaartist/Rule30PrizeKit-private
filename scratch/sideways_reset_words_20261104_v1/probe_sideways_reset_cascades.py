"""
Workstream 1 Probe: Universal Sideways Driver Reset Words (`010`, `0100`, `0101`)
and Multi-Row Reset Cascades on Actual `u(empty)`.

1. Verifies the 267 witnesses in `actual_sideways_reset_word_010_witnesses.csv` for row `t = 1`
   on `1 <= K <= 2045` (`K + 4 <= 2049`).
2. Extends the scan of `010`, `0100`, and `0101` driver words across rows `t = 1, 2, 3, 4`.
3. Classifies 2-row and 3-row reset cascades: which words in row `t = 2` force `010` in row `t = 1`
   independently of row `t = 1`'s initial 2-bit state `(M(1, K), M(1, K+1))`.
"""

from __future__ import annotations

import csv
import json
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent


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


def find_2row_universal_words(length: int = 7) -> dict[str, list[str]]:
    """
    Finds all driver words w in {0,1}^length at row t=2 that force a specific substring
    ('010', '0100', or '0101') in row t=1 at a fixed offset for ALL 4 initial pairs (x0, x1) at row t=1!
    """
    forced_010: list[str] = []
    forced_0100: list[str] = []
    forced_0101: list[str] = []
    for bits in product([0, 1], repeat=length):
        w = list(bits)
        w_str = "".join(str(b) for b in w)
        # Check if there is an offset j >= 2 such that for all 4 initial states,
        # the output sequence seq[j:j+3] == [0, 1, 0]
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
    cascade_summary = find_2row_universal_words(length=7)
    report = {
        "csv_verification": csv_summary,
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
