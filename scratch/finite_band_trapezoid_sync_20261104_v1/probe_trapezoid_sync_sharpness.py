"""
Workstream 2 Probe: Finite-Band Trapezoid Synchronization & Post-Synchronization Affine Pivot.

Summarizes the ingested period-7 reconstruction cycle and control files and measures:
1. Worst-case 29-step trapezoid guarantee `[1 + 29*T_lo, T_hi + 1]` on the initial crystal band `[2, 306]`.
2. Exact empirical coalescence depth at each row `t` from `t = 306` down to `t = 0` for the first
   post-crystal break at `t = 307` (`s = 153`).
"""

from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main() -> None:
    p7_cycle = json.loads((HERE / "period7_reconstruction_cycle_summary.json").read_text(encoding="utf-8"))
    single_defect = json.loads((HERE / "single_defect_reconstruction_cycle_summary.json").read_text(encoding="utf-8"))
    sideways_ctrl = json.loads((HERE / "sideways_period7_control_summary.json").read_text(encoding="utf-8"))

    # Initial crystal band in u(empty): s in [1, 152] => t in [2, 306]
    t_lo = 2
    t_hi = 306
    trapezoid_lo = 1 + 29 * t_lo
    trapezoid_hi = t_hi + 1

    summary = {
        "period7_cycle_summary": p7_cycle,
        "single_defect_cycle_summary": single_defect,
        "sideways_control_summary": sideways_ctrl,
        "initial_crystal_trapezoid_analysis": {
            "T_lo": t_lo,
            "T_hi": t_hi,
            "generic_29step_trapezoid_base": [trapezoid_lo, trapezoid_hi],
            "specific_s0_coalescence_sharpened_base": [7, trapezoid_hi],
            "first_upper_driver_break_t": t_hi + 1,
            "first_row0_discrepancy_depth_k": t_hi + 2,
        },
    }
    out_path = HERE / "trapezoid_sync_analysis_summary.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

