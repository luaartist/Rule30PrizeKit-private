"""Generate exact summary tables and sanity checks from merged JSON files."""
import json
from collections import defaultdict

ps = json.load(open("periodic_enum_all.json"))
ts = json.load(open("tails_all.json"))

print("=== PERIODIC BY L (L=3..60) ===")
by_L = defaultdict(list)
for r in ps:
    by_L[r["L"]].append(r)

for L in sorted(by_L):
    rs = by_L[L]
    dec = [r for r in rs if r["status"] == "DECIDED"]
    unr = [r for r in rs if r["status"] != "DECIDED"]
    caps = sorted(set(r.get("cap", 0) for r in unr))
    lams = sorted(set(r["cycle_lam"] for r in dec))
    print(f"L={L:2d} P={2*L:3d}: total={len(rs):3d} decided={len(dec):2d} unres={len(unr):3d} lams={lams} caps={caps}")

print("\n=== PERIODIC BY BLOCKS (1..12) ===")
by_b = defaultdict(list)
for r in ps:
    by_b[r["blocks"]].append(r)
for b in sorted(by_b):
    rs = by_b[b]
    dec = [r for r in rs if r["status"] == "DECIDED"]
    unr = [r for r in rs if r["status"] != "DECIDED"]
    caps = sorted(set(r.get("cap", 0) for r in unr))
    print(f"blocks={b:2d}: total={len(rs):3d} decided={len(dec):2d} unres={len(unr):3d} minL={min(r['L'] for r in rs)} maxL={max(r['L'] for r in rs)} caps={caps}")

print("\n=== DECIDED ATTRACTOR GROUPS ===")
by_lam = defaultdict(list)
for r in ps:
    if r["status"] == "DECIDED":
        by_lam[(r["P"], r["cycle_lam"])].append(r)
for (P, lam), rs in sorted(by_lam.items()):
    if len(rs) > 1 or any(r["P"] != P for r in rs):
        words_str = ", ".join(f"{r['word']}(mu={r['transient_mu']},cnt1={r['row1_010_per_cycle']})" for r in rs)
        print(f"P={P:2d} lam={lam:12d} ({len(rs)} words): {words_str}")

print("\n=== TAILS SUMMARY BY (L, tail_word) ===")
by_tw = defaultdict(list)
for r in ts:
    by_tw[(r["L"], tuple(r["tail_word"]))].append(r)

print(f"Total distinct (L, tail_word): {len(by_tw)}, total runs: {len(ts)}")
all_sync_check = []
for (L, tw), rs in sorted(by_tw.items()):
    rs_sorted = sorted(rs, key=lambda x: x["b"])
    assert len(rs_sorted) == 6
    lams = sorted(set(r["row1_period"] for r in rs_sorted))
    cnts = [r["row1_010_per_period"] for r in rs_sorted]
    pres = [r["row1_preperiod"] for r in rs_sorted]
    tmu = sorted(set(r["tail_mu"] for r in rs_sorted))
    tlam = sorted(set(r["tail_lam"] for r in rs_sorted))
    ubps = sorted(set(r["unique_base_pers"] for r in rs_sorted))
    all3a = all(r["3A"] for r in rs_sorted)
    if len(set(cnts)) == 1:
        print(f"  L={L:2d} P={2*L:2d} {str(list(tw)):22s} tail_mu={tmu[0]:7d} tail_lam={tlam[0]:8d} row1_per={lams[0]:8d} cnt010={cnts[0]:7d} pre_range=[{min(pres)},{max(pres)}] ubp={ubps} 3A={all3a}")
    else:
        detail = ", ".join(f"b={r['b']}:pre={r['row1_preperiod']},per={r['row1_period']},cnt={r['row1_010_per_period']}" for r in rs_sorted)
        print(f"  L={L:2d} P={2*L:2d} {str(list(tw)):22s} [MULTI] {detail} ubp={ubps} 3A={all3a}")
