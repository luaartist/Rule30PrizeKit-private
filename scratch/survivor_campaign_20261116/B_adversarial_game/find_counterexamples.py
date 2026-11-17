"""Search for and dual-verify exact periodic counterexamples to weaker gap-law hypotheses.

Tests:
  (a) skeleton_only_free (arbitrary periodic v)
  (b) v(s)=1 => v(s+1)=0  (gaps >= 2)
  (c) black_then_ge2_whites (gaps >= 3, including specific sub-alphabets)
  (d) gaps235, gaps345 (and {3,4,6}, {3,5,6}, {3,6}, {4,5,6}, {3,5})

Verification uses two independent code paths:
  Path 1: Cyclic-lattice (W_k, W_{k+1}) mod P=2M exact cycle detection (k0, k1),
          checking no 010 in row1[k0+1 .. k1+2].
  Path 2: Direct anti-diagonal recurrence (lib.state_from_v / push_v_free) AND
          lib.direct_row1 over 0 .. max(2000, k1 + 2*P + 50), confirming 0 mismatches
          and 0 occurrences of 010 for all K >= k0 in the verified prefix.
"""
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib


def gen_necklaces_of_period(M, min_gap=1, allowed_gaps=None):
    """Yield canonical binary tuples v of length M (least period = M) respecting gap rules.
    If allowed_gaps is None, any gap >= min_gap is allowed (plus all-zeros if min_gap>=1).
    """
    if M == 1:
        if allowed_gaps is None:
            yield (0,)
            if min_gap <= 1:
                yield (1,)
        else:
            if 1 in allowed_gaps:
                yield (1,)
        return

    # For allowed_gaps or min_gap >= 2, build via gap compositions summing to M
    if allowed_gaps is not None or min_gap >= 2:
        gaps = sorted(g for g in allowed_gaps if g <= M) if allowed_gaps is not None else list(range(min_gap, M + 1))
        seen = set()

        def bt(rem, cur):
            if rem == 0:
                # canonical rotation of gap word cur
                rots = [tuple(cur[i:] + cur[:i]) for i in range(len(cur))]
                can = min(rots)
                if can not in seen:
                    seen.add(can)
                    v = []
                    for g in can:
                        v.extend([1] + [0] * (g - 1))
                    vt = tuple(v)
                    # check primitive (least period == M)
                    is_prim = True
                    for d in range(1, M):
                        if M % d == 0 and vt == vt[:d] * (M // d):
                            is_prim = False
                            break
                    if is_prim:
                        yield vt
                return
            for g in gaps:
                if g <= rem:
                    cur.append(g)
                    yield from bt(rem - g, cur)
                    cur.pop()

        yield from bt(M, [])
        return

    # General binary primitive necklaces (FKM algorithm) for free M
    a = [0] * (M + 1)

    def fkm(t, p):
        if t > M:
            if M % p == 0 and p == M:
                yield tuple(a[1:M + 1])
        else:
            a[t] = a[t - p]
            yield from fkm(t + 1, p)
            for j in range(a[t - p] + 1, 2):
                a[t] = j
                yield from fkm(t + 1, t)

    yield from fkm(1, 1)


def cyclic_row1_all_odd_cols(v, pre_steps=400, win_start=200):
    """Run P=2M cyclic lattice for pre_steps; return odd cols j with no 010 in [win_start..pre_steps]."""
    M = len(v)
    P = 2 * M
    mask = (1 << P) - 1
    W0 = 0
    W1 = 0
    for s in range(M):
        W1 |= 1 << (2 * s)
        W1 |= (1 - v[s]) << (2 * s + 1)
    # Track 3-step history of all odd columns via bitmasks
    odd_mask = 0
    for j in range(M):
        odd_mask |= 1 << (2 * j + 1)
    alive_cols = odd_mask
    Wp, Wc = W0, W1
    r2, r1 = 0, W1
    for k in range(2, pre_steps + 1):
        Wn = (((Wc >> 1) | ((Wc & 1) << (P - 1))) ^ (Wc | Wp)) & mask
        Wp, Wc = Wc, Wn
        if k >= win_start:
            # 010 means (r2 == 0) & (r1 == 1) & (Wc == 0)
            hit010 = (~r2) & r1 & (~Wc) & odd_mask
            alive_cols &= ~hit010
            if alive_cols == 0:
                return []
        r2, r1 = r1, Wc
    cols = []
    for j in range(M):
        if (alive_cols >> (2 * j + 1)) & 1:
            cols.append(j)
    return cols


def verify_cyclic_exact(v_rot, max_steps=500000):
    """Path 1: Exact cyclic-lattice (W_k, W_{k+1}) mod P cycle detection for column 1."""
    M = len(v_rot)
    P = 2 * M
    mask = (1 << P) - 1
    W0 = 0
    W1 = 0
    for s in range(M):
        W1 |= 1 << (2 * s)
        W1 |= (1 - v_rot[s]) << (2 * s + 1)
    seen = {(W0, W1): 0}
    Wp, Wc = W0, W1
    row1 = [(W0 >> 1) & 1, (W1 >> 1) & 1]
    k0 = k1 = None
    for k in range(1, max_steps + 1):
        # Compute W_{k+1} from W_k (Wc) and W_{k-1} (Wp)
        Wn = (((Wc >> 1) | ((Wc & 1) << (P - 1))) ^ (Wc | Wp)) & mask
        Wp, Wc = Wc, Wn
        row1.append((Wc >> 1) & 1)
        st = (Wp, Wc)  # (W_k, W_{k+1})
        if st in seen:
            k0 = seen[st]
            k1 = k
            break
        seen[st] = k
    if k0 is None:
        return None
    L = k1 - k0
    # Need row1 up to k1 + 2 to check all K in [k0 .. k1-1]
    while len(row1) <= k1 + 2:
        Wn = (((Wc >> 1) | ((Wc & 1) << (P - 1))) ^ (Wc | Wp)) & mask
        Wp, Wc = Wc, Wn
        row1.append((Wc >> 1) & 1)
    occ_cycle = [K for K in range(k0, k1) if (row1[K + 1], row1[K + 2], row1[K + 3]) == (0, 1, 0)]
    if occ_cycle:
        return {"cycled": True, "k0": k0, "k1": k1, "period": L, "avoids_010_forever": False,
                "first_cycle_010": occ_cycle[0]}
    all_occ = [K for K in range(0, k1) if (row1[K + 1], row1[K + 2], row1[K + 3]) == (0, 1, 0)]
    last_010_K = max(all_occ) if all_occ else None
    K_avoid_from = (last_010_K + 1) if last_010_K is not None else 0
    return {"cycled": True, "k0": k0, "k1": k1, "period": L, "avoids_010_forever": True,
            "K_avoid_from": K_avoid_from, "last_010_K": last_010_K, "row1_prefix": row1[:min(len(row1), k1 + 3)]}


def verify_antidiag_and_packed(v_rot, cyc_info):
    """Path 2 & 3: Anti-diagonal recurrence (lib.state_from_v/push_v_free) & direct_row1."""
    M = len(v_rot)
    P = 2 * M
    k0, k1, L = cyc_info["k0"], cyc_info["k1"], cyc_info["period"]
    K_ver = max(2500, k1 + 2 * P + 50)
    n_v = (K_ver + 10) // 2 + 2
    v_full = (list(v_rot) * ((n_v // M) + 2))[:n_v]
    # Path 2: anti-diagonal
    st, r_ad = lib.state_from_v(v_full[:min(50, len(v_full))])
    for s in range(min(50, len(v_full)), len(v_full)):
        st, out = lib.push_v_free(st, v_full[s])
        r_ad.extend(out)
    # Path 3: packed recon
    r_pk = lib.direct_row1(v_full, K_ver)
    # Compare Path 1 extended vs Path 2 vs Path 3
    # Extend cyclic row1 up to K_ver
    mask = (1 << P) - 1
    W0 = 0
    W1 = 0
    for s in range(M):
        W1 |= 1 << (2 * s)
        W1 |= (1 - v_rot[s]) << (2 * s + 1)
    Wp, Wc = W0, W1
    r_cyc = [0, (W1 >> 1) & 1]
    for _ in range(2, K_ver + 1):
        Wn = (((Wc >> 1) | ((Wc & 1) << (P - 1))) ^ (Wc | Wp)) & mask
        Wp, Wc = Wc, Wn
        r_cyc.append((Wc >> 1) & 1)
    mism_ad = sum(1 for k in range(K_ver + 1) if r_ad[k] != r_cyc[k])
    mism_pk = sum(1 for k in range(K_ver + 1) if r_pk[k] != r_cyc[k])
    K_avoid = cyc_info["K_avoid_from"]
    occ_ad_after = [K for K in range(K_avoid, K_ver - 3) if (r_ad[K + 1], r_ad[K + 2], r_ad[K + 3]) == (0, 1, 0)]
    occ_pk_after = [K for K in range(K_avoid, K_ver - 3) if (r_pk[K + 1], r_pk[K + 2], r_pk[K + 3]) == (0, 1, 0)]
    # Check cycle periodicity directly on r_ad
    per_mism = sum(1 for k in range(k0, K_ver + 1 - L) if r_ad[k] != r_ad[k + L])
    return {
        "K_verified": K_ver,
        "antidiag_vs_cyclic_mismatches": mism_ad,
        "packed_vs_cyclic_mismatches": mism_pk,
        "antidiag_period_L_mismatches": per_mism,
        "antidiag_010_after_K_avoid": len(occ_ad_after),
        "packed_010_after_K_avoid": len(occ_pk_after),
        "verified_ok": (mism_ad == 0 and mism_pk == 0 and per_mism == 0 and len(occ_ad_after) == 0 and len(occ_pk_after) == 0),
    }


def classify_v_laws(v_rot):
    """Determine gap structure and which laws v_rot satisfies."""
    M = len(v_rot)
    ones = [i for i, b in enumerate(v_rot) if b == 1]
    if not ones:
        return {"gaps": [], "laws": ["skeleton_only_free", "v1_implies_vnext0", "black_then_ge2_whites"]}
    gaps = [ones[i + 1] - ones[i] for i in range(len(ones) - 1)] + [M - ones[-1] + ones[0]]
    gset = sorted(set(gaps))
    laws = ["skeleton_only_free"]
    if min(gset) >= 2:
        laws.append("v1_implies_vnext0")
    if min(gset) >= 3:
        laws.append("black_then_ge2_whites")
    laws.append("gaps" + "".join(map(str, gset)))
    # Check if starts with 1 (valid from s=0) vs starts with 0 (valid from first black s=ones[0])
    return {"gaps": gaps, "gap_alphabet": gset, "first_black_s": ones[0], "laws": laws}


def search_category(name, M_list, min_gap=1, allowed_gaps=None, max_hits=5):
    t0 = time.time()
    hits = []
    tested = 0
    filtered_pass = 0
    for M in M_list:
        for v in gen_necklaces_of_period(M, min_gap=min_gap, allowed_gaps=allowed_gaps):
            tested += 1
            cols = cyclic_row1_all_odd_cols(v, pre_steps=450, win_start=200)
            if not cols:
                continue
            filtered_pass += 1
            for j in cols:
                v_rot = tuple(v[j:] + v[:j])
                cyc = verify_cyclic_exact(v_rot, max_steps=500000)
                if cyc and cyc["avoids_010_forever"]:
                    info = classify_v_laws(v_rot)
                    # Prefer starting at 1 if possible, else still record
                    ver = verify_antidiag_and_packed(v_rot, cyc)
                    assert ver["verified_ok"], f"Verification failed for {v_rot}: {ver}"
                    hits.append({
                        "M": M,
                        "P": 2 * M,
                        "v_period": list(v_rot),
                        "v_str": "".join(map(str, v_rot)),
                        "gap_info": info,
                        "cyclic": {k: val for k, val in cyc.items() if k != "row1_prefix"},
                        "verification": ver,
                    })
                    print(f"[{name}] HIT M={M} P={2*M} k0={cyc['k0']} L={cyc['period']} K_avoid={cyc['K_avoid_from']} gaps={info['gap_alphabet']} first1={info['first_black_s']} v={''.join(map(str, v_rot))}", flush=True)
                    if len(hits) >= max_hits:
                        return {"category": name, "tested": tested, "filtered_pass": filtered_pass, "hits": hits, "seconds": round(time.time() - t0, 2)}
    return {"category": name, "tested": tested, "filtered_pass": filtered_pass, "hits": hits, "seconds": round(time.time() - t0, 2)}


def main():
    out = {}
    out["free"] = search_category("free", range(1, 15), min_gap=1, max_hits=6)
    out["ge2"] = search_category("ge2", range(2, 19), min_gap=2, max_hits=6)
    out["ge3"] = search_category("ge3", range(3, 25), min_gap=3, max_hits=6)
    for gs in [(2, 3, 5), (3, 4, 5), (3, 4, 6), (3, 5, 6), (3, 6), (4, 5, 6), (3, 5)]:
        gname = "g" + "".join(map(str, gs))
        out[gname] = search_category(gname, range(min(gs), 27), allowed_gaps=set(gs), max_hits=4)
    dest = Path(__file__).resolve().parent / "counterexamples_scan.json"
    dest.write_text(json.dumps(out, indent=1), encoding="utf-8")
    print("DONE. Summary:")
    for k, val in out.items():
        print(f"  {k}: tested={val['tested']} passed_filter={val['filtered_pass']} hits={len(val['hits'])} t={val['seconds']}s")


if __name__ == "__main__":
    main()
