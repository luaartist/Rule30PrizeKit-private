"""
Workstream 5 Probe: Problem 2 Center Frequency Discrepancy Ledger (D_N, E_n),
728-Block Drift, Lag Comparison, and the 729 = 1 + 728 Orbit vs Fixed-Point Dichotomy.
"""

from __future__ import annotations

import csv
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main() -> None:
    with (HERE / "actual_rule30_center_frequency_check.csv").open("r", encoding="utf-8") as f:
        freq_rows = list(csv.DictReader(f))
    with (HERE / "actual_center_728_step_blocks.csv").open("r", encoding="utf-8") as f:
        block_rows = list(csv.DictReader(f))
    with (HERE / "actual_center_nearby_lag_comparison.csv").open("r", encoding="utf-8") as f:
        lag_rows = list(csv.DictReader(f))

    # Load first 65536 center bits and find all exact balance points N <= 65536
    balance_points = []
    ones = 0
    with (HERE / "actual_rule30_center_first_65536.csv").open("r", encoding="utf-8") as f:
        reader = csv.DictReader(f)
        for idx, row in enumerate(reader, start=1):
            b = int(row.get("center_bit", row.get("c", list(row.values())[-1])))
            ones += b
            if 2 * ones == idx:
                balance_points.append(idx)

    # Compute dyadic scale-to-scale residuals E_n = D_{n+1} - 4 * D_n
    checkpoints = []
    for r in freq_rows:
        n_val = int(r["N"])
        a_val = int(r["black"])
        d_val = int(r["discrepancy"])
        checkpoints.append({"N": n_val, "A": a_val, "D": d_val, "P": a_val / n_val})

    residuals = []
    for i in range(len(checkpoints) - 1):
        c0 = checkpoints[i]
        c1 = checkpoints[i + 1]
        if c1["N"] == 4 * c0["N"]:
            e_n = c1["D"] - 4 * c0["D"]
            residuals.append(
                {
                    "N_from": c0["N"],
                    "N_to": c1["N"],
                    "D_n": c0["D"],
                    "D_next": c1["D"],
                    "E_n": e_n,
                    "E_n_over_8T_n": e_n / (8 * c0["N"]),
                    "P_diff": c1["P"] - c0["P"],
                }
            )

    summary = {
        "exact_balance_points_up_to_65536": balance_points,
        "dyadic_checkpoints": checkpoints,
        "dyadic_scale_residuals_En": residuals,
        "coprimality_check": {
            "ones_per_728_cycle_in_Theta_bnot_uPer7": 389,
            "period": 728,
            "gcd_389_728": math.gcd(389, 728),
        },
        "lag_comparison": lag_rows,
        "block_728_count": len(block_rows),
        "block_728_min_ones": min(int(r["black"]) for r in block_rows),
        "block_728_max_ones": max(int(r["black"]) for r in block_rows),
    }
    out_path = HERE / "center_frequency_and_729_summary.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
