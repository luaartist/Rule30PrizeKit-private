"""Update summary_tables.json to include all verified files in B_adversarial_game."""
import json, os

DIR = r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\survivor_campaign_20261116\B_adversarial_game"
master = json.load(open(os.path.join(DIR, "summary_tables.json")))

# Add C1..C6 verification summary
cexs = json.load(open(os.path.join(DIR, "counterexamples_verified.json")))
master["exact_counterexamples"] = [
    {
        "id": c["id"], "v_symbolic": c["v_symbolic"], "T0": c["T0"], "P": c["P"],
        "k0": c["cycle"]["k0"], "k1": c["cycle"]["k1"],
        "state_period_L": c["cycle"]["state_period_L"],
        "row1_cycle_period": c["cycle"]["row1_cycle_period"],
        "row1_cycle_pattern": c["cycle"]["row1_cycle_pattern"],
        "all_010_K": c["cycle"]["all_010_K"], "K_avoid": c["cycle"]["K_avoid"],
        "gap_alphabet_from_first_black": c["laws"]["gap_alphabet_from_first_black"],
        "first_black_s": c["laws"]["first_black_s"],
        "verified_exact_all_paths": c["verification"]["verified_exact_all_paths"],
    }
    for c in cexs
]

# Add extra ablation JSONs from ablate_ext
existing_laws = {r["law"] for r in master["ablation_exhaustive_games"]}
for fn in [
    "ablate_g23_actual.json", "ablate_g36_actual.json", "ablate_g37_actual.json",
    "ablate_g38_actual.json", "ablate_g57_actual.json", "ablate_g346_actual.json",
    "ablate_g356_actual.json",
]:
    d = json.load(open(os.path.join(DIR, fn)))
    s = d["summary"]
    if s["law"] not in existing_laws:
        spans = sorted(r["max_010_free_span"] for r in d["results"])
        n = len(spans)
        master["ablation_exhaustive_games"].append({
            "law": s["law"], "starts": n, "n_exhausted": s["n_exhausted"],
            "n_cap_reached": s["n_cap_reached"], "mean_span": s["mean_span"],
            "p50": spans[n // 2], "p90": spans[int(0.9 * n)],
            "max_span": s["max_span"],
            "max_span_among_exhausted": s["max_span_among_exhausted"],
            "max_nodes": s["max_nodes"],
        })

# Add additional beam runs
existing_beam = {r["file"] for r in master["beam_adversarial_runs"]}
for fn in [
    "beam_g35_W500_S10000.json", "beam_g35_diverse_W800_S5000.json",
    "beam_g35_W1500_S3000_s2.json", "beam_g345_contrast.json", "beam_g23_contrast.json",
]:
    if fn not in existing_beam:
        d = json.load(open(os.path.join(DIR, fn)))
        master["beam_adversarial_runs"].append({
            "file": fn, "law": d["law"], "W": d["W"], "SMAX": d["SMAX"],
            "max_depth": 2 * d["SMAX"] - 1, "mode": d.get("mode", "top_beam"),
            "record_run": d["record_run"], "verified": d["verified_run_direct_recon"],
            "match": d["record_run"] == d["verified_run_direct_recon"],
            "gaps_in_law": d["gaps_in_law"],
            "start_depth": d["record_start_depth"], "end_depth": d["record_end_depth"],
            "seconds": d["seconds"],
        })

master["beam_g35_W500_S10000_by_bucket"] = json.load(open(os.path.join(DIR, "beam_g35_W500_S10000.json")))["best_by_bucket"]
master["beam_g35_W1500_S3000_by_bucket"] = json.load(open(os.path.join(DIR, "beam_g35_W1500_S3000_s2.json")))["best_by_bucket"]

deep_crit = json.load(open(os.path.join(DIR, "crit_g35_deep2000.json")))
master["crit_g35_deep2000"] = {
    k: deep_crit[k] for k in ("law", "starts", "levels", "cap", "n_extinct_within_levels",
                              "max_extinct_level", "surv_prob_end", "alive_mean_end", "growth_fits")
}

json.dump(master, open(os.path.join(DIR, "summary_tables.json"), "w"), indent=1)
print("Updated summary_tables.json successfully.")
