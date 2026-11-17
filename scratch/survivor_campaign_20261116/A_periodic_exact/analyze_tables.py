"""Compute scaling metrics for periodic gap-word enumeration and prefix+tail tables."""
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    trows = json.loads((HERE / "tails_results_L16.json").read_text(encoding="utf-8"))
    by_w = {}
    for r in trows:
        by_w.setdefault(tuple(r["tail_word"]), {})[r["b"]] = r

    print("--- Tails preperiod at b=146 vs b=3001 & 010 density ---")
    tail_metrics = []
    for w, d in by_w.items():
        r146, r3001 = d[146], d[3001]
        slope = (r3001["row1_preperiod"] - r146["row1_preperiod"]) / (r3001["T0"] - r146["T0"])
        dens = r146["row1_010_per_period"] / r146["row1_period"]
        print(f"L={sum(w):2d} {str(list(w)):14s} tail_mu={r146['tail_mu']:6d} per={r146['row1_period']:6d} "
              f"pre(146)={r146['row1_preperiod']:6d} pre(3001)={r3001['row1_preperiod']:6d} "
              f"slope={slope:6.2f} dens={dens:.5f}")
        tail_metrics.append({
            "tail_word": list(w), "L": sum(w), "tail_mu": r146["tail_mu"], "tail_lam": r146["tail_lam"],
            "pre_146": r146["row1_preperiod"], "pre_3001": r3001["row1_preperiod"],
            "slope_dpre_dT0": round(slope, 3),
        })

    erows = json.loads((HERE / "enum_results_deep.json").read_text(encoding="utf-8"))
    print("\n--- Enum decided words ---")
    for r in erows:
        if r["status"] == "DECIDED":
            lam = r["cycle_lam"]
            dens = r["row1_010_per_cycle"] / lam
            print(f"L={r['L']:2d} P={r['P']:2d} {str(r['word']):28s} mu={r['transient_mu']:10d} "
                  f"lam={lam:11d} log2(lam)/P={math.log2(lam)/r['P']:.3f} dens={dens:.6f}")


if __name__ == "__main__":
    main()
