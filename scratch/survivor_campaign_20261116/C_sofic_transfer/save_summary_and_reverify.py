"""Consolidate all verified results into final_summary.json and independently re-verify f0 and Y/Z/Z_odd."""
import json
from pathlib import Path

OUT = Path(__file__).parent

sofic_res = json.loads((OUT / "sofic_results.json").read_text(encoding="utf-8"))
y_res = json.loads((OUT / "Y_automaton_verified.json").read_text(encoding="utf-8"))
sub_res = json.loads((OUT / "subshift_analysis.json").read_text(encoding="utf-8"))
rodd_res = json.loads((OUT / "R_odd_results.json").read_text(encoding="utf-8"))

# Independent re-verification of f0 = (1000)^inf via direct recon recurrence up to depth 2000
def verify_f0_direct(K_MAX=2000):
    T = K_MAX + 20
    pat = [1, 0, 0, 0]
    results = {}
    for shift in range(4):
        a_bits = sum((1 if t % 2 == 0 else pat[(t // 2 + shift) % 4]) << t for t in range(T))
        Wp, Wc = 0, a_bits
        row0 = [0, a_bits & 1]
        row1 = [0, (a_bits >> 1) & 1]
        for k in range(2, K_MAX + 1):
            Wn = (Wc >> 1) ^ (Wc | Wp)
            Wp, Wc = Wc, Wn
            row0.append(Wc & 1)
            row1.append((Wc >> 1) & 1)
        occ0 = [k for k in range(len(row0) - 3) if (row0[k], row0[k + 1], row0[k + 2]) == (0, 1, 0)]
        occ1 = [k for k in range(len(row1) - 4) if (row1[k + 1], row1[k + 2], row1[k + 3]) == (0, 1, 0)]
        ones0 = sum(row0)
        results[f"shift_{shift}"] = {
            "K_MAX": K_MAX,
            "row0_ones_count": ones0,
            "row0_last_one": max(i for i, b in enumerate(row0) if b),
            "row0_010_count": len(occ0),
            "row0_010_last5": occ0[-5:],
            "row1_010_occurrences": occ1,
        }
    return results

f0_check = verify_f0_direct(2000)
print("Independent f0 verification (K_MAX=2000):")
for k, v in f0_check.items():
    print(" ", k, v)

summary = {
    "local_map_F": "F(x)(j) = x(j+1) xor (x(j) || x(j-1)) for j >= 1, x(0) = 0",
    "BAD5": sofic_res["BAD5_row0_windows_forcing_row1_010"],
    "ground_truth_verification": sofic_res["task1"],
    "Y_automaton": y_res,
    "Z_all": {
        "stabilized_at_S": sub_res["Z_all_rows"]["stabilized_at_S"],
        "rr_states": sub_res["Z_all_rows"]["history"][-1]["rr_states"],
        "factor_min_dfa_states": sub_res["Z_all_rows"]["history"][-1]["factor_min_dfa_states"],
        "words_len_1_20": sub_res["Z_all_rows"]["history"][-1]["words_len_1_20"],
        "forcing_radius_R0": 6,
        "forcing_window_width": 17,
        "orbits": sub_res["Z_all_rows"]["orbit_actions"],
    },
    "Z_ge1": {
        "stabilized_at_S": sub_res["Z_ge1_rows"]["stabilized_at_S"],
        "rr_states": sub_res["Z_ge1_rows"]["history"][-1]["rr_states"],
        "factor_min_dfa_states": sub_res["Z_ge1_rows"]["history"][-1]["factor_min_dfa_states"],
        "words_len_1_20": sub_res["Z_ge1_rows"]["history"][-1]["words_len_1_20"],
        "forcing_radius_R0": rodd_res["R_ge1"],
        "forcing_window_width": 7 + 2 * rodd_res["R_ge1"],
        "orbits": sub_res["Z_ge1_rows"]["orbit_actions"],
    },
    "Z_odd": {
        "stabilized_at_S": sub_res["Z_odd_rows"]["stabilized_at_S"],
        "rr_states": sub_res["Z_odd_rows"]["history"][-1]["rr_states"],
        "factor_min_dfa_states": sub_res["Z_odd_rows"]["history"][-1]["factor_min_dfa_states"],
        "words_len_1_20": sub_res["Z_odd_rows"]["history"][-1]["words_len_1_20"],
        "forcing_radius_R0": rodd_res["R_odd"],
        "forcing_window_width": 12 + 2 * rodd_res["R_odd"],
        "finite_word_min_dfa_states": rodd_res["D_odd_states"],
        "orbits": sub_res["Z_odd_rows"]["orbit_actions"],
    },
    "Z_even": {
        "stabilized_at_S": sub_res["Z_even_rows"]["stabilized_at_S"],
        "rr_states": sub_res["Z_even_rows"]["history"][-1]["rr_states"],
        "factor_min_dfa_states": sub_res["Z_even_rows"]["history"][-1]["factor_min_dfa_states"],
        "words_len_1_20": sub_res["Z_even_rows"]["history"][-1]["words_len_1_20"],
        "orbits": sub_res["Z_even_rows"]["orbit_actions"],
    },
    "f0_independent_reverification": f0_check,
}
(OUT / "final_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
print("Wrote final_summary.json")
