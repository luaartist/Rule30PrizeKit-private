"""Build canonical summary_all.json aggregating all Approach A verified artifacts."""
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    summary = {}
    deep_path = HERE / "enum_results_deep.json"
    if deep_path.exists():
        rows = json.loads(deep_path.read_text(encoding="utf-8"))
        by_L = {}
        for r in rows:
            L = r["L"]
            d = by_L.setdefault(L, {
                "L": L, "P": 2 * L, "total": 0, "decided": 0,
                "3A_all_phases": 0, "cap_exceeded": 0, "max_lam": 0, "max_mu": 0,
                "max_cap_tried": 0,
            })
            d["total"] += 1
            d["max_cap_tried"] = max(d["max_cap_tried"], r.get("cap_used", 0), r.get("cap", 0))
            if r["status"] == "DECIDED":
                d["decided"] += 1
                if r.get("all_phases_3A"):
                    d["3A_all_phases"] += 1
                d["max_lam"] = max(d["max_lam"], r["cycle_lam"])
                d["max_mu"] = max(d["max_mu"], r["transient_mu"])
            else:
                d["cap_exceeded"] += 1
        decided = []
        for r in rows:
            if r["status"] == "DECIDED":
                rec = dict(r)
                rec["log2_lam_over_P"] = round(math.log2(r["cycle_lam"]) / r["P"], 4)
                rec["row1_010_density"] = round(r["row1_010_per_cycle"] / r["cycle_lam"], 6)
                decided.append(rec)
        summary["periodic_35"] = {
            "total_words_tracked": len(rows),
            "decided_total": len(decided),
            "decided_all_phases_3A": sum(1 for r in decided if r.get("all_phases_3A")),
            "decided_any_phase_fails_3A": sum(1 for r in decided if not r.get("all_phases_3A")),
            "complete_all_decided_up_to_L": max(
                (L for L in sorted(by_L) if all(by_L[k]["decided"] == by_L[k]["total"] for k in sorted(by_L) if k <= L)),
                default=0,
            ),
            "by_L": [by_L[L] for L in sorted(by_L)],
            "decided_words": decided,
        }

    tails_path = HERE / "tails_results_L16.json"
    if tails_path.exists():
        trows = json.loads(tails_path.read_text(encoding="utf-8"))
        by_w = {}
        for r in trows:
            by_w.setdefault(tuple(r["tail_word"]), []).append(r)
        tail_summary = []
        for w, rs in by_w.items():
            rs_s = sorted(rs, key=lambda x: x["b"])
            r146, r3001 = rs_s[0], rs_s[-1]
            slope = round((r3001["row1_preperiod"] - r146["row1_preperiod"]) / (r3001["T0"] - r146["T0"]), 3)
            tail_summary.append({
                "tail_word": list(w),
                "L": sum(w),
                "P": 2 * sum(w),
                "count_b": len(rs),
                "all_decided": all(r["status"] == "DECIDED" for r in rs),
                "all_3A": all(r.get("3A") for r in rs),
                "tail_mu": rs[0].get("tail_mu"),
                "tail_lam": rs[0].get("tail_lam"),
                "row1_periods": sorted({r["row1_period"] for r in rs}),
                "row1_preperiod_range": [min(r["row1_preperiod"] for r in rs), max(r["row1_preperiod"] for r in rs)],
                "row1_010_per_period_range": [min(r["row1_010_per_period"] for r in rs), max(r["row1_010_per_period"] for r in rs)],
                "slope_dpre_dT0": slope,
            })
        summary["tails_L16"] = {
            "total_entries": len(trows),
            "decided": sum(1 for r in trows if r["status"] == "DECIDED"),
            "3A_true": sum(1 for r in trows if r.get("3A")),
            "3A_false": sum(1 for r in trows if r["status"] == "DECIDED" and not r.get("3A")),
            "by_tail_word": tail_summary,
        }

    for key, fname in [
        ("candidate_112", "candidate_112_verification.json"),
        ("ablation", "ablate_periodic_results.json"),
        ("ablation_binary_and_gaps", "ablate_binary_and_gaps_results.json"),
        ("gaps23_L17_24", "gaps23_L17_24_results.json"),
        ("b_candidates_verified", "b_candidates_verified.json"),
        ("prefix_switching", "prefix_switching_results.json"),
        ("transducer_graph", "transducer_graph_results.json"),
        ("transducer_closure", "transducer_closure_results.json"),
    ]:
        p = HERE / fname
        if p.exists():
            summary[key] = json.loads(p.read_text(encoding="utf-8"))

    (HERE / "summary_all.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print("Wrote summary_all.json with keys:", list(summary.keys()))


if __name__ == "__main__":
    main()
