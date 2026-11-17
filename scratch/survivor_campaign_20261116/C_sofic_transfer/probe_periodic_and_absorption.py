"""1. Check if periodic f (in unconstrained, no_00, no_00_no_11111, col1_w6, and {3,5}-gap)
   can keep Theta f in Y forever (row 1 eventually 010-free)!
   Notice: if f is periodic of period P, then alt(f) has period 2P, and row 1 of Theta f
   has a finite state (pair of 2P-bit vectors)! Wait: actually row 1 is recon(alt f, k, 1),
   which is just index t=1 of the 2P-periodic array recon(alt f, k, t mod 2P)!
2. Check if Z_odd cycles (00111)^inf, (0001)^inf, (0000001)^inf absorb finite prefixes L[1..m-1]
   or let defects grow outward, and check Boundary m=12..15.
3. Check gap35 survival in Y for K0 = 50, 60, 70 and max span / beam for larger K0.
"""
from __future__ import annotations
import json, random
from itertools import product
from pathlib import Path

from sofic import BAD5
from task5_and_ether import step_ab, survive_Y_search

OUT = Path(__file__).parent
BAD5_INT = {int(w, 2) for w in BAD5}


def check_periodic_f_in_Y(f_cycle: list[int], max_steps: int = 5000):
    """Given periodic f of period P, alt(f) has period 2P.
    Track state (R_prev, R_cur) as 2P-bit ints, where bit t is recon(alt f, k, t) for t in 0..2P-1.
    Since row 1 at depth k is bit 1 of R_k, we detect exact cycle in (R_{k-1}, R_k) AND record
    whether ANY 010 appears in row 1 inside the cycle (meaning infinitely many 010s) vs
    ZERO 010s in the cycle (meaning eventually 010-free FOREVER!).
    Wait: ALSO verify Theta f is NOT eventually 0^inf (infinite support)!"""
    P = len(f_cycle)
    T = 2 * P
    mask = (1 << T) - 1
    a_int = 0
    for t in range(T):
        bit = 1 if t % 2 == 0 else f_cycle[t // 2]
        a_int |= bit << t

    def cyc_rshift1(x):
        return ((x >> 1) | ((x & 1) << (T - 1))) & mask

    Rp, Rc = 0, a_int
    seen = {}
    row0_hist = [0, Rp & 1 if False else (Rc & 1)]  # k=0 -> 0, k=1 -> Rc & 1
    row1_hist = [0, (Rc >> 1) & 1]
    seen[(Rp, Rc)] = 1
    for k in range(2, max_steps + 1):
        Rn = cyc_rshift1(Rc) ^ (Rc | Rp)
        Rp, Rc = Rc, Rn
        row0_hist.append(Rc & 1)
        row1_hist.append((Rc >> 1) & 1)
        if (Rp, Rc) in seen:
            k0 = seen[(Rp, Rc)]
            cyc_len = k - k0
            # Check row1[k0-2 .. k] for 010 (need cyclic wrap inside [k0..k-1])
            # Actually run 5 more steps to easily check all 3-windows starting at k0 .. k-1!
            ext_r1 = row1_hist[:]
            ext_r0 = row0_hist[:]
            tp, tc = Rp, Rc
            for _ in range(4):
                tn = cyc_rshift1(tc) ^ (tc | tp)
                tp, tc = tc, tn
                ext_r0.append(tc & 1)
                ext_r1.append((tc >> 1) & 1)
            occ_cyc = [j for j in range(k0 - 1, k - 1) if (ext_r1[j + 1], ext_r1[j + 2], ext_r1[j + 3]) == (0, 1, 0)]
            occ_all = [j for j in range(0, k - 1) if (ext_r1[j + 1], ext_r1[j + 2], ext_r1[j + 3]) == (0, 1, 0)]
            r0_cyc = "".join(str(ext_r0[j]) for j in range(k0, k))
            return {
                "period_f": P, "k0": k0, "cycle_len": cyc_len,
                "row0_cycle": r0_cyc,
                "row1_010_in_cycle": len(occ_cyc) > 0,
                "row1_all_010": occ_all,
                "last_010_K": occ_all[-1] if occ_all else None,
            }
        seen[(Rp, Rc)] = k
    return None


def classify_f_cycle(f_cycle: list[int]):
    """Check if f_cycle^inf satisfies no_00, no_11111, col1_w6, gap35."""
    P = len(f_cycle)
    f2 = f_cycle * 10
    s = "".join(map(str, f2))
    no_00 = "00" not in s
    no_11111 = "11111" not in s
    # gap lengths of 0s in f (which are 1s in v = 1 - f):
    zeros = [i for i, b in enumerate(f2) if b == 0]
    gaps = [zeros[i + 1] - zeros[i] for i in range(len(zeros) - 1)] if len(zeros) >= 2 else []
    gap35 = bool(zeros) and all(g in (3, 5) for g in gaps)
    # col1_w6: v has no 11 (=> no 00 in f), no 00000 (=> no 11111 in f),
    # no gap pairs (3,2),(3,4),(2,3), no gap triples (2,2,5),(2,4,3),(3,5,2),(3,5,4)
    col1_w6 = no_00 and no_11111 and bool(zeros) and all(g in (2, 3, 4, 5) for g in gaps)
    if col1_w6:
        for i in range(len(gaps) - 1):
            if (gaps[i], gaps[i + 1]) in ((3, 2), (3, 4), (2, 3)):
                col1_w6 = False; break
        if col1_w6:
            for i in range(len(gaps) - 2):
                if (gaps[i], gaps[i + 1], gaps[i + 2]) in ((2, 2, 5), (2, 4, 3), (3, 5, 2), (3, 5, 4)):
                    col1_w6 = False; break
    return {"no_00": no_00, "no_11111": no_11111, "col1_w6": col1_w6, "gap35": gap35, "gaps_sample": gaps[:10]}


def search_periodic_counterexamples():
    print("=== 1. Searching periodic f (unconstrained P=1..9; no_00 P=1..14) that stay in Y eventually ===")
    best = {"unconstrained": [], "no_00": [], "no_00_no_11111": [], "col1_w6": [], "gap35": []}
    for P in range(1, 15):
        for bits in range(1 << P):
            fc = [(bits >> i) & 1 for i in range(P)]
            # skip non-primitive
            if any(P % d == 0 and fc == fc[:d] * (P // d) for d in range(1, P)):
                continue
            cls = classify_f_cycle(fc)
            if P > 9 and not cls["no_00"]:
                continue
            res = check_periodic_f_in_Y(fc, max_steps=3000)
            if res and not res["row1_010_in_cycle"]:
                entry = {"f": "".join(map(str, fc)), **cls, **res}
                if len(best["unconstrained"]) < 5:
                    best["unconstrained"].append(entry)
                if cls["no_00"] and len(best["no_00"]) < 5:
                    best["no_00"].append(entry)
                if cls["no_00"] and cls["no_11111"] and len(best["no_00_no_11111"]) < 5:
                    best["no_00_no_11111"].append(entry)
                if cls["col1_w6"] and len(best["col1_w6"]) < 5:
                    best["col1_w6"].append(entry)
                if cls["gap35"]:
                    best["gap35"].append(entry)
    for k, v in best.items():
        print(f"Class {k}: {len(v)} periodic Y-survivors (P<=13)")
        for item in v[:3]:
            print(" ", {kk: vv for kk, vv in item.items() if kk != "row1_all_010"},
                  "n_010=", len(item["row1_all_010"]))

    # Also test ALL periodic {3,5}-gap words up to bit-period P <= 35 (all gap words of <= 10 gaps)!
    print("\n=== 2. Testing ALL periodic {3,5}-gap words with <= 12 gaps (up to bit-period 60) ===")
    gap35_hits = []
    tested_g35 = 0
    for glen in range(1, 13):
        for gbits in product((3, 5), repeat=glen):
            # skip non-primitive gap word
            if any(glen % d == 0 and gbits == gbits[:d] * (glen // d) for d in range(1, glen)):
                continue
            fc = []
            for g in gbits:
                fc.extend([0] + [1] * (g - 1))
            tested_g35 += 1
            res = check_periodic_f_in_Y(fc, max_steps=4000)
            if res is None:
                print(f"  gap word {gbits} (P={len(fc)}) didn't cycle by 4000!")
            elif not res["row1_010_in_cycle"]:
                gap35_hits.append({"gaps": gbits, "f": "".join(map(str, fc)), **res})
    print(f"Tested {tested_g35} primitive {{3,5}} periodic gap words (glen<=12): Y-survivors = {len(gap35_hits)}")

    # Also test col1_w6 periodic words up to P = 18 if none found in P<=13
    if not best["col1_w6"]:
        print("\n=== 3. Searching col1_w6 periodic words for P = 14..20 ===")
        # Generate valid col1_w6 gap words over {2,3,4,5} directly!
        bad2 = {(3, 2), (3, 4), (2, 3)}
        bad3 = {(2, 2, 5), (2, 4, 3), (3, 5, 2), (3, 5, 4)}
        col1_tested = 0
        for glen in range(1, 9):
            for gbits in product((2, 3, 4, 5), repeat=glen):
                P = sum(gbits)
                if P > 24:
                    continue
                if any(glen % d == 0 and gbits == gbits[:d] * (glen // d) for d in range(1, glen)):
                    continue
                g2 = gbits * 3
                if any((g2[i], g2[i + 1]) in bad2 for i in range(glen)):
                    continue
                if any((g2[i], g2[i + 1], g2[i + 2]) in bad3 for i in range(glen)):
                    continue
                col1_tested += 1
                fc = []
                for g in gbits:
                    fc.extend([0] + [1] * (g - 1))
                res = check_periodic_f_in_Y(fc, max_steps=4000)
                if res and not res["row1_010_in_cycle"]:
                    best["col1_w6"].append({"gaps": gbits, "f": "".join(map(str, fc)), **res})
                    if len(best["col1_w6"]) <= 5:
                        print("  col1_w6 survivor:", gbits, "k0=", res["k0"], "cyc_len=", res["cycle_len"],
                              "last_010=", res["last_010_K"])
        print(f"Tested {col1_tested} col1_w6 gap words (glen<=8, P<=24), total survivors={len(best['col1_w6'])}")
    return best, gap35_hits


def check_defect_propagation_in_cycles():
    print("\n=== 4. Defect boundary propagation for Z_odd cycles (00111, 0001, 0000001) ===")
    rng = random.Random(2026)
    res = {}
    for cyc in ["00111", "0001", "0000001"]:
        p = len(cyc)
        cbits = [int(c) for c in cyc]
        m = 15
        T = 60
        max_defect_k = [0] * (T + 1)
        for trial in range(100):
            phase = rng.randrange(p)
            P = [rng.randint(0, 1) for _ in range(m - 1)]
            L = [0] + P + [cbits[(phase + k) % p] for k in range(m, m + 2 * T + 30)]
            # Pure cycle evolution (no boundary) starting from L_pure:
            # Wait: pure bi-infinite F^t(cyc) at k >= 0:
            pure = [[cbits[(phase + k) % p] for k in range(len(L))]]
            sim = [L[:]]
            for t in range(T):
                # step pure
                pr = pure[-1]
                pn = [pr[(k + 1)] ^ (pr[k] | pr[(k - 1) % len(pr)]) for k in range(len(pr) - 1)]
                # step pure cleanly using mod p!
                pure_row = [cbits[(phase + k) % p] for k in range(p)]
                for _ in range(t + 1):
                    pure_row = [pure_row[(j + 1) % p] ^ (pure_row[j] | pure_row[(j - 1) % p]) for j in range(p)]
                pure.append([pure_row[k % p] for k in range(len(L))])

                sr = sim[-1]
                sn = [0] + [sr[k + 1] ^ (sr[k] | sr[k - 1]) for k in range(1, len(sr) - 1)] + [0]
                sim.append(sn)
                # Find max k < m + T + 10 where sim[t+1][k] != pure[t+1][k]
                diffs = [k for k in range(1, m + t + 5) if sim[-1][k] != pure[-1][k]]
                if diffs:
                    max_defect_k[t + 1] = max(max_defect_k[t + 1], max(diffs))
        print(f"Cycle ({cyc})^inf (m={m}): max defect depth at t=0,10,20,30,40,50,60:",
              [max_defect_k[t] for t in (0, 10, 20, 30, 40, 50, 60)])
        res[cyc] = max_defect_k
    return res


def check_gap35_higher_K0():
    print("\n=== 5. gap35 survival in Y for K0 = 50, 60, 70 ===")
    out = []
    for K0 in [50, 60, 70]:
        r = survive_Y_search("gap35", K0, max_s=150, branch_cap=50000)
        out.append(r)
        print(f"gap35 K0={K0}: max_s={r['max_s_reached']} (K={r['max_K_reached']}), "
              f"final_cnt={r['final_count']}, trunc={r['truncated']}", flush=True)
    return out


def main():
    best_per, gap35_per = search_periodic_counterexamples()
    defects = check_defect_propagation_in_cycles()
    g35_hi = check_gap35_higher_K0()
    (OUT / "periodic_and_absorption.json").write_text(json.dumps({
        "periodic_Y_survivors": best_per,
        "gap35_periodic_Y_survivors": gap35_per,
        "defect_max_depth": defects,
        "gap35_higher_K0": g35_hi,
    }, indent=1))


if __name__ == "__main__":
    main()
