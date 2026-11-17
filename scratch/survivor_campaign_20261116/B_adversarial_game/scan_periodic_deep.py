"""Deep scan for periodic 010-avoiding words across gap laws (including no-filter small M and larger M)."""
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import find_counterexamples as fc


def scan(name, M_list, min_gap=1, allowed_gaps=None, pre_steps=1200, win_start=800, max_hits=3, no_filter_upto=10):
    t0 = time.time()
    hits = []
    tested = 0
    passed = 0
    for M in M_list:
        for v in fc.gen_necklaces_of_period(M, min_gap=min_gap, allowed_gaps=allowed_gaps):
            tested += 1
            if M <= no_filter_upto:
                cols = list(range(M))
            else:
                cols = fc.cyclic_row1_all_odd_cols(v, pre_steps=pre_steps, win_start=win_start)
            if not cols:
                continue
            passed += 1
            for j in cols:
                v_rot = tuple(v[j:] + v[:j])
                cyc = fc.verify_cyclic_exact(v_rot, max_steps=200000)
                if cyc and cyc["avoids_010_forever"]:
                    info = fc.classify_v_laws(v_rot)
                    ver = fc.verify_antidiag_and_packed(v_rot, cyc)
                    assert ver["verified_ok"]
                    hits.append({
                        "M": M, "P": 2 * M, "v_str": "".join(map(str, v_rot)),
                        "gap_info": info,
                        "cyclic": {k: val for k, val in cyc.items() if k != "row1_prefix"},
                        "verification": ver,
                    })
                    print(f"[{name}] HIT M={M} P={2*M} k0={cyc['k0']} L={cyc['period']} K_avoid={cyc['K_avoid_from']} gaps={info['gap_alphabet']} v={''.join(map(str, v_rot))}", flush=True)
                    if len(hits) >= max_hits:
                        return {"category": name, "tested": tested, "passed": passed, "hits": hits, "seconds": round(time.time() - t0, 2)}
    return {"category": name, "tested": tested, "passed": passed, "hits": hits, "seconds": round(time.time() - t0, 2)}


def main():
    out = {}
    configs = [
        ("ge2", range(2, 23), 2, None, 10),
        ("ge3", range(3, 29), 3, None, 11),
        ("g235", range(2, 29), 2, {2, 3, 5}, 11),
        ("g345", range(3, 35), 3, {3, 4, 5}, 12),
        ("g346", range(3, 35), 3, {3, 4, 6}, 12),
        ("g356", range(3, 35), 3, {3, 5, 6}, 12),
        ("g36", range(3, 35), 3, {3, 6}, 14),
        ("g23", range(2, 30), 2, {2, 3}, 12),
        ("g35", range(3, 35), 3, {3, 5}, 14),
    ]
    for name, Ms, mg, ag, nfu in configs:
        r = scan(name, Ms, min_gap=mg, allowed_gaps=ag, no_filter_upto=nfu)
        out[name] = r
        print(f"DONE {name}: M_max={max(Ms)} tested={r['tested']} passed={r['passed']} hits={len(r['hits'])} t={r['seconds']}s", flush=True)
    Path(__file__).resolve().parent.joinpath("scan_periodic_deep.json").write_text(json.dumps(out, indent=1), encoding="utf-8")


if __name__ == "__main__":
    main()
