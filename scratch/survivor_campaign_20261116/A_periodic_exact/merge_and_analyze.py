"""Merge and analyze all periodic and eventually-periodic results."""
import json, os, glob

def load_all_periodic():
    merged = {}
    files = [
        "fast_enum_L3_32.json",
        "dp_L24_27.json",
        "dp_L28.json",
    ]
    for fn in sorted(glob.glob("dp_*.json") + glob.glob("sweep_*.json")):
        if fn not in files:
            files.append(fn)
    for fn in files:
        if not os.path.exists(fn):
            continue
        data = json.load(open(fn))
        for r in data:
            key = tuple(r["word"])
            prev = merged.get(key)
            if prev is None:
                merged[key] = r
            elif r["status"] == "DECIDED" and prev["status"] != "DECIDED":
                merged[key] = r
            elif r["status"] != "DECIDED" and prev["status"] != "DECIDED":
                if r.get("cap", 0) > prev.get("cap", 0):
                    merged[key] = r
    out = sorted(merged.values(), key=lambda r: (r["L"], r["blocks"], r["word"]))
    return out


def load_all_tails():
    merged = {}
    files = [
        "tails_fast_L3_18.json",
        "tails_fast_L19_22_canon.json",
        "tails_fast_L20_canon.json",
    ]
    for fn in sorted(glob.glob("tails_fast_*.json")):
        if fn not in files:
            files.append(fn)
    for fn in files:
        if not os.path.exists(fn):
            continue
        data = json.load(open(fn))
        for r in data:
            key = (r["b"], tuple(r["tail_word"]))
            prev = merged.get(key)
            if prev is None or (r["status"] == "DECIDED" and prev["status"] != "DECIDED"):
                merged[key] = r
    out = sorted(merged.values(), key=lambda r: (r["L"], r["tail_word"], r["b"]))
    return out


def verify_u_empty():
    U = open("../data/u_empty_S20000.txt").read().strip()
    blacks = [i for i, c in enumerate(U) if c == '1' and i >= 146]
    gaps = [blacks[i+1] - blacks[i] for i in range(len(blacks)-1)]
    assert all(g in (3, 5) for g in gaps), "Unexpected gap in U from 146!"
    print(f"Verified u_empty[146..{len(U)-1}]: {len(blacks)} blacks, all {len(gaps)} gaps in {{3,5}}.")
    bsel = [blacks[0], blacks[1], blacks[2]] + [min(blacks, key=lambda x: abs(x - y)) for y in (300, 1000, 3000)]
    print("Actual bsel black indices:", bsel)


if __name__ == "__main__":
    verify_u_empty()
    ps = load_all_periodic()
    with open("periodic_enum_all.json", "w") as f:
        json.dump(ps, f, indent=1)
    dec_p = [r for r in ps if r["status"] == "DECIDED"]
    ce_p = [r for r in ps if r["status"] != "DECIDED"]
    bad_p = [r for r in dec_p if not r["all_phases_3A"]]
    print(f"Periodic: total={len(ps)}, DECIDED={len(dec_p)}, UNRESOLVED={len(ce_p)}, odd_phase_no_010={len(bad_p)}")
    for b in range(1, 13):
        sub = [r for r in ps if r["blocks"] == b]
        sd = [r for r in sub if r["status"] == "DECIDED"]
        print(f"  blocks={b:2d}: total={len(sub):3d}, decided={len(sd):3d}")
    print("\nAll DECIDED periodic words:")
    for r in dec_p:
        ratio = r["row1_010_per_cycle"] / r["cycle_lam"]
        print(f"  L={r['L']:2d} P={r['P']:2d} b={r['blocks']:2d} {str(r['word']):28s} mu={r['transient_mu']:11d} lam={r['cycle_lam']:12d} cnt1={r['row1_010_per_cycle']:11d} ratio={ratio:.6f} all3A={r['all_phases_3A']}")

    ts = load_all_tails()
    with open("tails_all.json", "w") as f:
        json.dump(ts, f, indent=1)
    dec_t = [r for r in ts if r["status"] == "DECIDED"]
    ce_t = [r for r in ts if r["status"] != "DECIDED"]
    bad_t = [r for r in dec_t if not r.get("3A", False)]
    print(f"\nTails: total={len(ts)}, DECIDED={len(dec_t)}, UNRESOLVED={len(ce_t)}, no_010={len(bad_t)}")
