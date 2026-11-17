"""Test eventually periodic v = prefix + tail^infty across more prefixes (including S=0) and tails ({3}, {4}, {5}, {6}, {3,5}, {3,6}, {4,5}, {3,5,6}, {3,5,7})."""
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib
from test_ev_periodic import check_ev_periodic, gen_prefixes, valid_join


def verify_ev_antidiag(pref, tail, info):
    v_unit_len = len(tail)
    T0 = 2 * len(pref)
    P = 2 * v_unit_len
    K_ver = max(2500, info["k1"] + 2 * P + 50)
    n_v = (K_ver + 10) // 2 + 2
    v = list(pref) + list(tail) * ((n_v - len(pref)) // v_unit_len + 2)
    v = v[:n_v]
    st, r_ad = lib.state_from_v(v[:min(20, len(v))])
    for s in range(min(20, len(v)), len(v)):
        st, out = lib.push_v_free(st, v[s])
        r_ad.extend(out)
    r_pk = lib.direct_row1(v, K_ver)
    mism = sum(1 for k in range(K_ver + 1) if r_ad[k] != r_pk[k])
    k0, L = info["k0"], info["period"]
    per_mism = sum(1 for k in range(k0, K_ver + 1 - L) if r_ad[k] != r_ad[k + L])
    occ_after = [K for K in range(info["K_avoid"], K_ver - 2) if (r_ad[K + 1], r_ad[K + 2], r_ad[K + 3]) == (0, 1, 0)]
    return {
        "K_verified": K_ver,
        "antidiag_vs_packed_mismatches": mism,
        "antidiag_period_L_mismatches": per_mism,
        "antidiag_010_after_K_avoid": len(occ_after),
        "verified_ok": (mism == 0 and per_mism == 0 and len(occ_after) == 0),
        "tail_row1_cycle": "".join(map(str, r_ad[k0:k0 + L])),
    }


def scan_tail(name, tail, min_gap, allowed_gaps, max_pref_len, start_with_1=False, max_hits=3):
    t0 = time.time()
    # First get tail lattice cycle length
    cyc_only = check_ev_periodic((), tail, max_steps=50000)
    prefs = gen_prefixes(max_pref_len, min_gap=min_gap, allowed_gaps=allowed_gaps)
    hits = []
    tested = 0
    for p in prefs:
        if start_with_1 and p[0] != 1:
            continue
        if not valid_join(p, tail, min_gap=min_gap, allowed_gaps=allowed_gaps):
            continue
        tested += 1
        r = check_ev_periodic(p, tail, max_steps=50000)
        if r:
            ver = verify_ev_antidiag(p, tail, r)
            assert ver["verified_ok"], ver
            r["verification"] = ver
            hits.append(r)
            print(f"[{name}] HIT pref={''.join(map(str,p))} tail={''.join(map(str,tail))} k0={r['k0']} L={r['period']} K_avoid={r['K_avoid']} cyc={ver['tail_row1_cycle']}", flush=True)
            if len(hits) >= max_hits:
                break
    return {"name": name, "tail": list(tail), "tested": tested, "hits": hits, "t": round(time.time() - t0, 2)}


def main():
    results = {}
    # 1. S=0 clean hits (starting with v[0]=1) for ge2, g235, ge3, g345, g34
    results["g2_S0"] = scan_tail("g2_S0", (1, 0), 2, {2, 3, 5}, 10, start_with_1=True)
    results["g4_S0"] = scan_tail("g4_S0", (1, 0, 0, 0), 3, {3, 4, 5}, 14, start_with_1=True)
    results["g4_any_S0"] = scan_tail("g4_any_S0", (1, 0, 0, 0), 3, None, 12, start_with_1=True)
    # 2. Check {3}, {5}, {3,5}, {6}, {4,5}, {3,6} tails
    results["g3_pref14"] = scan_tail("g3_pref14", (1, 0, 0), 3, {3, 5}, 14, start_with_1=False)
    results["g5_pref14"] = scan_tail("g5_pref14", (1, 0, 0, 0, 0), 3, {3, 5}, 14, start_with_1=False)
    results["g35_8_pref12"] = scan_tail("g35_8_pref12", (1, 0, 0, 1, 0, 0, 0, 0), 3, {3, 5}, 12, start_with_1=False)
    results["g6_pref12"] = scan_tail("g6_pref12", (1, 0, 0, 0, 0, 0), 3, {3, 4, 5, 6}, 12, start_with_1=False)
    results["g36_pref12"] = scan_tail("g36_pref12", (1, 0, 0, 1, 0, 0, 0, 0, 0), 3, {3, 6}, 12, start_with_1=False)
    results["g45_pref12"] = scan_tail("g45_pref12", (1, 0, 0, 0), 3, {4, 5}, 12, start_with_1=False)
    results["all0_pref12"] = scan_tail("all0_pref12", (0,), 3, None, 12, start_with_1=True)
    Path(__file__).resolve().parent.joinpath("ev_periodic_more.json").write_text(json.dumps(results, indent=1), encoding="utf-8")
    for k, val in results.items():
        print(f"SUMMARY {k}: tested={val['tested']} hits={len(val['hits'])} t={val['t']}s")


if __name__ == "__main__":
    main()
