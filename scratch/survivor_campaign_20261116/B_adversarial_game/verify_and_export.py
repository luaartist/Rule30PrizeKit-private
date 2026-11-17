"""Independent 3-path verification of all exact counterexamples and export of candidates_for_A.json."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib


def path1_exact_cycle_detect(pref, tail, max_steps=100000):
    """Independent Path 1: exact FSM / cyclic-lattice (W_k, W_{k+1}) mod P cycle detection."""
    S0 = len(pref)
    T0 = 2 * S0
    M = len(tail)
    P = 2 * M
    pmask = (1 << T0) - 1 if T0 > 0 else 0
    tmask = (1 << P) - 1

    # Row 0 = 0, Row 1 = alt(!v)
    p0, p1 = 0, 0
    for s, b in enumerate(pref):
        p1 |= 1 << (2 * s)
        p1 |= (1 - b) << (2 * s + 1)
    t0, t1 = 0, 0
    for s, b in enumerate(tail):
        t1 |= 1 << (2 * s)
        t1 |= (1 - b) << (2 * s + 1)

    def advance(pm1, p, tm1, t):
        # Cyclic lattice mod P for t >= T0
        tp1 = (((t >> 1) | ((t & 1) << (P - 1))) ^ (t | tm1)) & tmask
        if T0 == 0:
            return 0, 0, t, tp1
        # Boundary coupling from bit 0 of W_k^{tail} into bit T0-1 of W_k^{pref}
        pp1 = ((((p >> 1) | ((t & 1) << (T0 - 1))) & pmask) ^ (p | pm1)) & pmask
        return p, pp1, t, tp1

    def get_row1_bit(p, t):
        return (p >> 1) & 1 if T0 >= 2 else (t >> 1) & 1

    seen = {(p0, p1, t0, t1): 0}
    row1 = [get_row1_bit(p0, t0), get_row1_bit(p1, t1)]
    pm1, p, tm1, t = p0, p1, t0, t1
    k0 = k1 = None
    for k in range(1, max_steps + 1):
        pm1, p, tm1, t = advance(pm1, p, tm1, t)
        row1.append(get_row1_bit(p, t))
        st = (pm1, p, tm1, t)
        if st in seen:
            k0, k1 = seen[st], k
            break
        seen[st] = k
    assert k0 is not None, "Did not cycle within max_steps"
    L = k1 - k0
    while len(row1) <= max(k1 + 2, 5005):
        pm1, p, tm1, t = advance(pm1, p, tm1, t)
        row1.append(get_row1_bit(p, t))

    occ_cycle = [K for K in range(k0, k1) if (row1[K + 1], row1[K + 2], row1[K + 3]) == (0, 1, 0)]
    assert not occ_cycle, f"Cycle contains 010 at {occ_cycle}"
    all_occ = [K for K in range(0, k1) if (row1[K + 1], row1[K + 2], row1[K + 3]) == (0, 1, 0)]
    K_avoid = max(all_occ) + 1 if all_occ else 0

    # Minimal period of row1 on the cycle
    min_row1_period = L
    for d in range(1, L + 1):
        if L % d == 0 and all(row1[k] == row1[k + d] for k in range(k0, k1)):
            min_row1_period = d
            break

    return {
        "k0": k0,
        "k1": k1,
        "state_period_L": L,
        "row1_cycle_period": min_row1_period,
        "row1_cycle_pattern": "".join(str(row1[k]) for k in range(k0, k0 + min_row1_period)),
        "all_010_K": all_occ,
        "K_avoid": K_avoid,
        "row1_5000": row1[:5001],
    }


def path2_and_3_verify(pref, tail, cyc_res, K_ver=5000):
    """Independent Path 2 (anti-diagonal recurrence) & Path 3 (packed recon)."""
    n_v = (K_ver + 10) // 2 + 2
    v = list(pref)
    while len(v) < n_v:
        v.extend(tail)
    v = v[:n_v]

    # Path 2: anti-diagonal
    st, r_ad = lib.state_from_v(v[:min(20, len(v))])
    for s in range(min(20, len(v)), len(v)):
        st, out = lib.push_v_free(st, v[s])
        r_ad.extend(out)

    # Path 3: direct packed recon
    r_pk = lib.direct_row1(v, K_ver)

    r_cyc = cyc_res["row1_5000"]
    mism_ad = sum(1 for k in range(K_ver + 1) if r_ad[k] != r_cyc[k])
    mism_pk = sum(1 for k in range(K_ver + 1) if r_pk[k] != r_cyc[k])
    k0, L, K_avoid = cyc_res["k0"], cyc_res["state_period_L"], cyc_res["K_avoid"]
    per_mism = sum(1 for k in range(k0, K_ver + 1 - L) if r_ad[k] != r_ad[k + L])
    occ_ad_after = [K for K in range(K_avoid, K_ver - 2) if (r_ad[K + 1], r_ad[K + 2], r_ad[K + 3]) == (0, 1, 0)]
    occ_pk_after = [K for K in range(K_avoid, K_ver - 2) if (r_pk[K + 1], r_pk[K + 2], r_pk[K + 3]) == (0, 1, 0)]
    occ_ad_before = [K for K in range(0, K_avoid) if (r_ad[K + 1], r_ad[K + 2], r_ad[K + 3]) == (0, 1, 0)]

    assert mism_ad == 0 and mism_pk == 0 and per_mism == 0
    assert len(occ_ad_after) == 0 and len(occ_pk_after) == 0
    assert occ_ad_before == cyc_res["all_010_K"]

    return {
        "K_verified": K_ver,
        "antidiag_vs_cyclic_mismatches": mism_ad,
        "packed_vs_cyclic_mismatches": mism_pk,
        "antidiag_period_L_mismatches": per_mism,
        "antidiag_010_after_K_avoid": len(occ_ad_after),
        "packed_010_after_K_avoid": len(occ_pk_after),
        "verified_exact_all_paths": True,
    }


def analyze_laws(pref, tail):
    v = list(pref) + list(tail) * 10
    ones = [i for i, b in enumerate(v) if b == 1]
    first_black = ones[0] if ones else None
    gaps = [ones[i + 1] - ones[i] for i in range(len(ones) - 1)]
    tail_ones = [i for i, b in enumerate(tail) if b == 1]
    tail_gaps = [tail_ones[i + 1] - tail_ones[i] for i in range(len(tail_ones) - 1)] + [len(tail) - tail_ones[-1] + tail_ones[0]] if tail_ones else []
    gset = sorted(set(gaps))
    laws = ["skeleton_only_free"]
    if all(g >= 2 for g in gset):
        laws.append("v(s)=1 => v(s+1)=0 (S=0)")
    if all(g >= 3 for g in gset):
        laws.append("black_then_ge2_whites (S=0)")
    return {
        "first_black_s": first_black,
        "gap_prefix_sample": gaps[:12],
        "tail_gaps": tail_gaps,
        "gap_alphabet_from_first_black": gset,
        "exact_laws_satisfied": laws,
    }


def main():
    cases = [
        ("C1_free_pure_periodic", [], [0, 1, 1, 1], "Eliminates skeleton_only_free (purely periodic M=4, P=8, avoids 010 for ALL K>=0)"),
        ("C2_free_pure_periodic_rot", [], [1, 0, 1, 1], "Eliminates skeleton_only_free starting with v(0)=1 (purely periodic M=4, P=8, avoids 010 for ALL K>=0)"),
        ("C3_ge2_gaps23_S0", [1, 0, 0], [1, 0], "Eliminates v(s)=1=>v(s+1)=0, gaps23, and gaps235 from S=0 (eventually periodic T0=6, P=4)"),
        ("C4_ge3_S0_gap7_4", [1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0], "Eliminates black_then_ge2_whites (gaps>=3) and v(s)=1=>v(s+1)=0 from S=0 (eventually periodic T0=14, P=8)"),
        ("C5_gaps34_345_346_S2", [0, 0, 1, 0, 0], [1, 0, 0, 0], "Eliminates black_then_ge2_whites (S=0) AND gaps34, gaps345, gaps346, gaps3456 from S=2 (eventually periodic T0=10, P=8)"),
        ("C6_gaps45_456_S2", [0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0], "Eliminates black_then_ge2_whites (S=0) AND gaps45, gaps345, gaps456 from S=2 (eventually periodic T0=14, P=8)"),
    ]

    verified = []
    for cid, pref, tail, desc in cases:
        cyc = path1_exact_cycle_detect(pref, tail)
        ver = path2_and_3_verify(pref, tail, cyc, K_ver=5000)
        law_info = analyze_laws(pref, tail)
        entry = {
            "id": cid,
            "description": desc,
            "prefix": pref,
            "tail_period_M": len(tail),
            "tail": tail,
            "v_symbolic": ("".join(map(str, pref)) + "(" + "".join(map(str, tail)) + ")^infty"),
            "T0": 2 * len(pref),
            "P": 2 * len(tail),
            "cycle": {k: val for k, val in cyc.items() if k != "row1_5000"},
            "verification": ver,
            "laws": law_info,
        }
        verified.append(entry)
        print(f"VERIFIED {cid}: k0={cyc['k0']} L_state={cyc['state_period_L']} L_row1={cyc['row1_cycle_period']} pat={cyc['row1_cycle_pattern']} K_avoid={cyc['K_avoid']} gaps={law_info['gap_alphabet_from_first_black']} S={law_info['first_black_s']}", flush=True)

    root = Path(__file__).resolve().parent
    root.joinpath("counterexamples_verified.json").write_text(json.dumps(verified, indent=1), encoding="utf-8")

    # Build candidates_for_A.json
    beam_10k = json.loads(root.joinpath("beam_g35_W500_S10000.json").read_text(encoding="utf-8"))
    candidates_for_A = {
        "source": "B_adversarial_game",
        "exact_010_avoiding_drivers": [
            {
                "id": e["id"],
                "type": "purely_periodic" if not e["prefix"] else "eventually_periodic",
                "prefix_v": e["prefix"],
                "periodic_tail_v": e["tail"],
                "v_symbolic": e["v_symbolic"],
                "P": e["P"],
                "T0": e["T0"],
                "K_avoid_from": e["cycle"]["K_avoid"],
                "k0": e["cycle"]["k0"],
                "state_period_L": e["cycle"]["state_period_L"],
                "row1_cycle_period": e["cycle"]["row1_cycle_period"],
                "row1_cycle_pattern": e["cycle"]["row1_cycle_pattern"],
                "gap_alphabet_from_first_black": e["laws"]["gap_alphabet_from_first_black"],
                "first_black_s": e["laws"]["first_black_s"],
                "status": "COUNTEREXAMPLE_VERIFIED_3_PATHS",
            }
            for e in verified
        ],
        "g35_beam_longest_subwords_not_avoiding": [
            {
                "note": "Longest 010-free {3,5} run found by beam W=500 to S=10000 (depth 20001); terminated by 010 (not a counterexample).",
                "record_run": beam_10k["record_run"],
                "record_start_depth": beam_10k["record_start_depth"],
                "record_end_depth": beam_10k["record_end_depth"],
                "record_gap_word_tail": beam_10k["record_gap_word_tail"],
            }
        ],
    }
    root.joinpath("candidates_for_A.json").write_text(json.dumps(candidates_for_A, indent=1), encoding="utf-8")
    print("Wrote counterexamples_verified.json and candidates_for_A.json successfully.")


if __name__ == "__main__":
    main()
