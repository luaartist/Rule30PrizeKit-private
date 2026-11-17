"""Independent raw-recon & finite-state verification of C1..C6 + complete summary rebuild."""
import json, os

DIR = r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\survivor_campaign_20261116\B_adversarial_game"

def raw_row1(vbits, K):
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

def raw_cycle_verify(pref, tail, expected):
    S0 = len(pref)
    T0 = 2 * S0
    M = len(tail)
    P = 2 * M
    pmask = (1 << T0) - 1 if T0 > 0 else 0
    tmask = (1 << P) - 1
    p0 = 0
    p1 = sum(((1 << (2 * s)) | ((1 - b) << (2 * s + 1))) for s, b in enumerate(pref))
    t0 = 0
    t1 = sum(((1 << (2 * s)) | ((1 - b) << (2 * s + 1))) for s, b in enumerate(tail))
    seen = {(p0, p1, t0, t1): 0}
    row1 = [(p0 >> 1) & 1 if T0 >= 2 else (t0 >> 1) & 1,
            (p1 >> 1) & 1 if T0 >= 2 else (t1 >> 1) & 1]
    pm1, p, tm1, t = p0, p1, t0, t1
    k0 = k1 = None
    for k in range(1, 10000):
        tp1 = (((t >> 1) | ((t & 1) << (P - 1))) ^ (t | tm1)) & tmask
        if T0 == 0:
            pm1, p, tm1, t = 0, 0, t, tp1
        else:
            pp1 = ((((p >> 1) | ((t & 1) << (T0 - 1))) & pmask) ^ (p | pm1)) & pmask
            pm1, p, tm1, t = p, pp1, t, tp1
        row1.append((p >> 1) & 1 if T0 >= 2 else (t >> 1) & 1)
        st = (pm1, p, tm1, t)
        if st in seen:
            k0, k1 = seen[st], k
            break
        seen[st] = k
    assert (k0, k1) == (expected["k0"], expected["k1"]), f"cycle mismatch {(k0, k1)} vs {expected}"
    # check no 010 in cycle (need indices k0+1..k1+2)
    L = k1 - k0
    while len(row1) <= max(k1 + 5, 5005):
        tp1 = (((t >> 1) | ((t & 1) << (P - 1))) ^ (t | tm1)) & tmask
        if T0 == 0:
            pm1, p, tm1, t = 0, 0, t, tp1
        else:
            pp1 = ((((p >> 1) | ((t & 1) << (T0 - 1))) & pmask) ^ (p | pm1)) & pmask
            pm1, p, tm1, t = p, pp1, t, tp1
        row1.append((p >> 1) & 1 if T0 >= 2 else (t >> 1) & 1)
    occ_cyc = [K for K in range(k0, k1) if (row1[K + 1], row1[K + 2], row1[K + 3]) == (0, 1, 0)]
    assert occ_cyc == [], f"010 in cycle: {occ_cyc}"
    occ_pre = [K for K in range(0, k1) if (row1[K + 1], row1[K + 2], row1[K + 3]) == (0, 1, 0)]
    assert occ_pre == expected["all_010_K"], f"pre 010 mismatch: {occ_pre} vs {expected['all_010_K']}"
    # Cross-check raw packed recon to K=5000
    v = list(pref) + list(tail) * (2510 // len(tail) + 2)
    r_raw = raw_row1(v, 5000)
    assert r_raw == row1[:5001], "raw_row1 mismatch vs FSM"
    occ_raw = [K for K in range(0, 4997) if (r_raw[K + 1], r_raw[K + 2], r_raw[K + 3]) == (0, 1, 0)]
    assert occ_raw == expected["all_010_K"], f"raw occ mismatch {occ_raw}"
    return True

cexs = json.load(open(os.path.join(DIR, "counterexamples_verified.json")))
for c in cexs:
    ok = raw_cycle_verify(c["prefix"], c["tail"], c["cycle"])
    print("INDEPENDENT RAW VERIFY OK:", c["id"], c["v_symbolic"], "gaps=", c["laws"]["gap_alphabet_from_first_black"], "K_avoid=", c["cycle"]["K_avoid"])

# Rebuild candidates_for_A.json cleanly preserving ALL 6 verified C1..C6 + the other 2 rotations of C1/C2 + beam W=500 S=10000
extra_final = json.load(open(os.path.join(DIR, "extra_checks_final.json")))
beam_w500 = json.load(open(os.path.join(DIR, "beam_g35_W500_S10000.json")))
beam_w200 = json.load(open(os.path.join(DIR, "beam_g35_w200_s10000_div.json")))

# Also verify extra rotations [1,1,1,0] and [1,1,0,1] via raw_cycle_verify
for rot in extra_final["rotations_0111"]:
    if rot["v_period"] in ([1, 1, 1, 0], [1, 1, 0, 1]):
        raw_cycle_verify([], rot["v_period"], {"k0": rot["mu"], "k1": rot["nu"], "all_010_K": rot["occ_up_to_nu"]})
        print("INDEPENDENT RAW VERIFY OK ROT:", rot["v_period"], "occ=", rot["occ_up_to_nu"])

candidates_for_A = {
    "source": "B_adversarial_game",
    "exact_010_avoiding_drivers": [
        {
            "id": e["id"],
            "description": e["description"],
            "type": "purely_periodic" if not e["prefix"] else "eventually_periodic",
            "prefix_v": e["prefix"],
            "periodic_tail_v": e["tail"],
            "v_symbolic": e["v_symbolic"],
            "P": e["P"],
            "T0": e["T0"],
            "K_avoid_from": e["cycle"]["K_avoid"],
            "all_010_K_ever": e["cycle"]["all_010_K"],
            "k0": e["cycle"]["k0"],
            "k1": e["cycle"]["k1"],
            "state_period_L": e["cycle"]["state_period_L"],
            "row1_cycle_period": e["cycle"]["row1_cycle_period"],
            "row1_cycle_pattern": e["cycle"]["row1_cycle_pattern"],
            "gap_alphabet_from_first_black": e["laws"]["gap_alphabet_from_first_black"],
            "first_black_s": e["laws"]["first_black_s"],
            "status": "COUNTEREXAMPLE_INDEPENDENTLY_VERIFIED",
        }
        for e in cexs
    ] + [
        {
            "id": "C1b_free_rot_1110" if rot["v_period"] == [1, 1, 1, 0] else "C1c_free_rot_1101",
            "description": "Cyclic shift of C1 ([0,1,1,1]), eliminates skeleton_only_free",
            "type": "purely_periodic",
            "prefix_v": [],
            "periodic_tail_v": rot["v_period"],
            "v_symbolic": "(" + "".join(map(str, rot["v_period"])) + ")^infty",
            "P": 8,
            "T0": 0,
            "K_avoid_from": (max(rot["occ_up_to_nu"]) + 1) if rot["occ_up_to_nu"] else 0,
            "all_010_K_ever": rot["occ_up_to_nu"],
            "k0": rot["mu"],
            "k1": rot["nu"],
            "state_period_L": rot["depth_period"],
            "row1_cycle_period": rot["depth_period"],
            "row1_cycle_pattern": "".join(map(str, rot["row1_cycle"])),
            "gap_alphabet_from_first_black": [1, 2],
            "first_black_s": 0,
            "status": "COUNTEREXAMPLE_INDEPENDENTLY_VERIFIED",
        }
        for rot in extra_final["rotations_0111"] if rot["v_period"] in ([1, 1, 1, 0], [1, 1, 0, 1])
    ],
    "g35_periodic_candidates": [],
    "g35_beam_longest_subwords_not_avoiding": [
        {
            "note": "Longest 010-free {3,5} run found by beam W=500 to S=10000 (depth 20001); terminated by 010 (not a counterexample).",
            "record_run": beam_w500["record_run"],
            "record_start_depth": beam_w500["record_start_depth"],
            "record_end_depth": beam_w500["record_end_depth"],
            "record_gap_word_tail": beam_w500["record_gap_word_tail"],
        },
        {
            "note": "Longest 010-free {3,5} run found by diverse beam W=200 to S=10000 (depth 19999); terminated by 010.",
            "record_run": beam_w200["record"]["record_run"],
            "record_start_depth": beam_w200["record"]["start_depth"],
            "record_end_depth": beam_w200["record"]["end_depth"],
            "record_gap_word_tail": beam_w200["record"]["gap_word_run_tail"],
        },
    ],
}
json.dump(candidates_for_A, open(os.path.join(DIR, "candidates_for_A.json"), "w"), indent=1)
print("Updated candidates_for_A.json cleanly with all C1..C6 + rotations + g35 longest non-avoiding subwords.")
