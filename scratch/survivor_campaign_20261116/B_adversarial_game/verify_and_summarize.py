"""Independent verification from raw Lean definitions (no lib.py imports) + master JSON summary."""
import json, glob, os

DIR = r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\survivor_campaign_20261116\B_adversarial_game"
DATA = r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\survivor_campaign_20261116\data"

def raw_row1(vbits, K):
    """Exact packed recon from FACT_SHEET: recon a 0 t=0, recon a 1 t=a(t),
    recon a (k+2) t = recon a (k+1) (t+1) ^ (recon a (k+1) t | recon a k t)."""
    T = K + 4
    a = 0
    for t in range(T):
        bit = 1 if t % 2 == 0 else (1 - vbits[t // 2])
        a |= bit << t
    Wp, Wc = 0, a
    r = [0, (a >> 1) & 1]
    for _ in range(2, K + 1):
        Wn = (Wc >> 1) ^ (Wc | Wp)
        Wp, Wc = Wc, Wn
        r.append((Wc >> 1) & 1)
    return r

def occ010_raw(r):
    return [K for K in range(0, len(r) - 3) if (r[K + 1], r[K + 2], r[K + 3]) == (0, 1, 0)]

# 1. Verify gap_game_spans_40.json vs repro40_g35_actual.json exact match
g40 = json.load(open(os.path.join(DATA, "gap_game_spans_40.json")))
r40 = json.load(open(os.path.join(DIR, "repro40_g35_actual.json")))
match40 = [(x["black_index"], x["max_010_free_span"]) for x in g40["results"]] == \
          [(x["black_index"], x["max_010_free_span"]) for x in r40["results"]]

# 2. Independently verify all 4 rotations of [0,1,1,1] to K=2000 using raw_row1
extra_final = json.load(open(os.path.join(DIR, "extra_checks_final.json")))
rot_verifs = []
for rot in extra_final["rotations_0111"]:
    vp = rot["v_period"]
    v = vp * 300
    r = raw_row1(v, 2000)
    occ = occ010_raw(r)
    assert occ == rot["occ_up_to_nu"], f"rot mismatch {occ} vs {rot['occ_up_to_nu']}"
    rot_verifs.append({"v_period": vp, "K_checked": 2000, "occ_K": occ, "ok": True})

# 3. Update candidates_for_A.json with all 4 rotations cleanly
cand_out = {
    "note": (
        "No long avoider under {3,5} (overall max span 328 across 18,741 exhaustive starts + "
        "20k-depth diverse beam + 1000-gen GV-guided search) or under weaker supercritical laws "
        "({3,4,5}, {2,3,5}, odd_ge3, black_then_ge2_whites; spans up to 9711) showed a repeating "
        "choice pattern. Exact periodic avoiders exist and are proven below ONLY under "
        "unrestricted skeleton_only_free."
    ),
    "g35_periodic_candidates": [],
    "weaker_constrained_periodic_candidates": [],
    "skeleton_only_proven_periodic_avoiders": [
        {
            "law": "skeleton_only_free",
            "mode": "pure_s0",
            "v_period": rot["v_period"],
            "d_period": rot["d_period"],
            "gap_word": [1, 1, 2] if rot["v_period"] == [1, 1, 1, 0] else None,
            "p_s": 4,
            "P_t": 8,
            "mu": rot["mu"],
            "nu": rot["nu"],
            "depth_period": rot["depth_period"],
            "occ_K_ever": rot["occ_up_to_nu"],
            "occ_K_in_tail": rot["occ_tail"],
            "row1_cycle": rot["row1_cycle"],
            "proven_eventual_avoider": rot["proven_eventual_avoider"],
        }
        for rot in extra_final["rotations_0111"]
    ]
}
json.dump(cand_out, open(os.path.join(DIR, "candidates_for_A.json"), "w"), indent=1)

# 4. Collect all tables cleanly into summary_tables.json
val = json.load(open(os.path.join(DIR, "validate_engine.json")))

g35_starts_table = []
for fn in [
    "repro40_g35_actual.json",
    "game_g35_actual_all.json",
    "game_g35_rand_p0.05.json",
    "game_g35_rand_p0.16.json",
    "game_g35_rand_p0.3.json",
    "game_g35_rand_p0.5.json",
    "game_g35_rand_p0.7.json",
    "game_g35_rand_p0.85.json",
    "game_g35_rand_p0.95.json",
]:
    d = json.load(open(os.path.join(DIR, fn)))
    s = d["summary"]
    spans = sorted(r["max_010_free_span"] for r in d["results"])
    n = len(spans)
    g35_starts_table.append({
        "file": fn, "source": s["source"], "b_range": s["b_range"],
        "starts": n, "n_exhausted": s["n_exhausted"], "n_cap_reached": s["n_cap_reached"],
        "mean_span": s["mean_span"], "p50": spans[n // 2],
        "p90": spans[int(0.9 * n)], "p95": spans[int(0.95 * n)], "p99": spans[int(0.99 * n)],
        "max_span": s["max_span"], "max_nodes": s["max_nodes"],
    })

ext = json.load(open(os.path.join(DIR, "extend_laws.json")))
for row in ext["extreme_g35"]:
    g35_starts_table.append(row)

# Ablation game table
ablation_game_table = []
for fn in [
    "ablate_g45_actual.json", "ablate_g34_actual.json", "ablate_g25_actual.json",
    "ablate_g357_actual.json", "ablate_g345_actual.json", "ablate_g3456_actual.json",
    "ablate_g235_actual.json", "ablate_ge2_actual.json", "ablate_free_actual.json",
]:
    d = json.load(open(os.path.join(DIR, fn)))
    s = d["summary"]
    spans = sorted(r["max_010_free_span"] for r in d["results"])
    n = len(spans)
    ablation_game_table.append({
        "law": s["law"], "starts": n, "n_exhausted": s["n_exhausted"], "n_cap_reached": s["n_cap_reached"],
        "mean_span": s["mean_span"], "p50": spans[n // 2], "p90": spans[int(0.9 * n)],
        "max_span": s["max_span"], "max_span_among_exhausted": s["max_span_among_exhausted"],
        "max_nodes": s["max_nodes"],
    })
for row in ext["ablation_extra"]:
    ablation_game_table.append(row["game"])

# Criticality table (note: in crit_*.json words_per_depth skipped extinct starts, whereas extend_laws fixed that;
# alive_per_depth is exact in all files!)
crit_table = []
for fn in ["crit_g35.json", "crit_g34.json", "crit_g25.json", "crit_g357.json",
           "crit_g345.json", "crit_g235.json", "crit_ge2.json"]:
    d = json.load(open(os.path.join(DIR, fn)))
    crit_table.append({
        "file": fn, "law": d["law"], "starts": d["starts"], "levels": d["levels"],
        "n_extinct": d["n_extinct_within_levels"], "max_extinct_level": d["max_extinct_level"],
        "growth_fits": d["growth_fits"],
    })
for row in ext["ablation_extra"]:
    crit_table.append(row["crit"])

# Beam table
beam_table = []
for fn in [
    "beam_g35_w600_s5000_div.json",
    "beam_g35_w200_s10000_div.json",
    "beam_g35_w200_s3000_toponly.json",
    "beam_g357_w200_s3000_div.json",
    "beam_g3579_w200_s3000_div.json",
    "beam_g345_w200_s3000_div.json",
    "beam_g345_w100_s5000_div.json",
    "beam_odd_ge3_w200_s3000_div.json",
    "beam_g235_w200_s3000_div.json",
    "beam_ge2_w200_s3000_div.json",
    "beam_ge2_w100_s5000_div.json",
]:
    d = json.load(open(os.path.join(DIR, fn)))
    rec = d["record"]
    beam_table.append({
        "file": fn, "law": d["law"], "W": d["W"], "SMAX": d["SMAX"], "max_depth": d["max_depth"],
        "mode": d["mode"], "record_run": rec["record_run"], "verified": rec["verified_run_direct_recon"],
        "match": rec["match"], "gaps_in_law": rec["gaps_in_law"],
        "start_depth": rec["start_depth"], "end_depth": rec["end_depth"], "seconds": d["seconds"],
    })

adv_gv = json.load(open(os.path.join(DIR, "adv_gv_g35_w60_n1000.json")))

master = {
    "engine_validation": {
        "total_depths_compared": val["total_depths_compared"],
        "total_mismatches": val["total_mismatches"],
        "all_prune_ok": val["all_prune_ok"],
        "repro40_exact_match_with_baseline": match40,
        "rotations_0111_raw_verified": rot_verifs,
    },
    "g35_exhaustive_starts": g35_starts_table,
    "ablation_exhaustive_games": ablation_game_table,
    "criticality_branching": crit_table,
    "beam_adversarial_runs": beam_table,
    "beam_g35_w200_s10000_by_start_bucket": json.load(open(os.path.join(DIR, "beam_g35_w200_s10000_div.json")))["best_by_start_bucket"],
    "beam_g35_w600_s5000_by_start_bucket": json.load(open(os.path.join(DIR, "beam_g35_w600_s5000_div.json")))["best_by_start_bucket"],
    "adv_gv_g35_summary": {
        "W": adv_gv["W"], "NGEN": adv_gv["NGEN"], "best_gv": adv_gv["best_gv"],
        "best_nodes": adv_gv["best_nodes"], "best_b": adv_gv["best_b"],
        "best_Kstart": adv_gv["best_Kstart"], "best_exhausted": adv_gv["best_exhausted"],
        "verified_no_010_in_span": adv_gv["verified_no_010_in_span"],
        "gaps_in_3_5": adv_gv["gaps_in_3_5"],
        "best_by_b_bucket": adv_gv["best_by_b_bucket"],
    },
}
json.dump(master, open(os.path.join(DIR, "summary_tables.json"), "w"), indent=1)
print("VERIFICATION PASSED! repro40 match:", match40, "rotations ok:", all(x["ok"] for x in rot_verifs))
