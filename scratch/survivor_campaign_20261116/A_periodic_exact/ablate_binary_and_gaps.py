"""Exhaustive periodic 3A check over:
1. ALL primitive binary v of period L = 1..16 (P = 2..32)
2. ALL primitive no-adjacent-11 (gaps >= 2) v of period L = 2..20 (P = 4..40)
3. Primitive gap words over {3,4,5} (L <= 21) and {3,5,7} (L <= 24)
"""
import ctypes
import json
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from run_enum_deep import lib, run_word
from ablate_periodic import necklaces_alphabet

HERE = Path(__file__).resolve().parent


def run_v_bits(v_bits, cap):
    t0 = time.time()
    L = len(v_bits)
    P = 2 * L
    d = 0
    for t in range(P):
        bit = 1 if t % 2 == 0 else 1 - v_bits[t // 2]
        d |= bit << t
    d_lo = d & ((1 << 64) - 1)
    d_hi = d >> 64
    mu = ctypes.c_uint64()
    lam = ctypes.c_uint64()
    cnt1 = ctypes.c_uint64()
    first1 = ctypes.c_uint64()
    acc_lo = ctypes.c_uint64()
    acc_hi = ctypes.c_uint64()
    ok = lib.analyze_periodic(
        d_lo, d_hi, P, cap,
        ctypes.byref(mu), ctypes.byref(lam),
        ctypes.byref(cnt1), ctypes.byref(first1),
        ctypes.byref(acc_lo), ctypes.byref(acc_hi),
    )
    dt = round(time.time() - t0, 4)
    rec = {"v": "".join(map(str, v_bits)), "L": L, "P": P}
    if not ok:
        rec.update({"status": "CAP_EXCEEDED", "cap": cap, "sec": dt})
    else:
        acc = acc_lo.value | (acc_hi.value << 64)
        odd_missing = [t for t in range(1, P, 2) if not ((acc >> t) & 1)]
        rec.update({
            "status": "DECIDED",
            "mu": mu.value,
            "lam": lam.value,
            "row1_010_per_cycle": cnt1.value,
            "odd_rows_without_010": odd_missing,
            "all_phases_3A": (len(odd_missing) == 0),
            "cap_used": cap,
            "sec": dt,
        })
    return rec


def binary_necklaces(L, no_adj_11=False):
    """Primitive canonical necklaces of length L over {0,1} (with optional no-11 constraint)."""
    out = []
    def rec(buf):
        if len(buf) == L:
            if no_adj_11 and buf[0] == 1 and buf[-1] == 1:
                return
            w = tuple(buf)
            rots = [w[i:] + w[:i] for i in range(L)]
            if w == min(rots) and len(set(rots)) == L:
                out.append(w)
            return
        buf.append(0)
        rec(buf)
        buf.pop()
        if not (no_adj_11 and buf and buf[-1] == 1):
            buf.append(1)
            rec(buf)
            buf.pop()
    rec([])
    return out


def run_v_family(name, lmin, lmax, cap, no_adj_11=False, workers=12):
    vs = []
    for L in range(lmin, lmax + 1):
        vs.extend(binary_necklaces(L, no_adj_11=no_adj_11))
    t0 = time.time()
    decided = 0
    cap_ex = 0
    ces = []
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(run_v_bits, v, cap) for v in vs]
        for fut in as_completed(futs):
            rec = fut.result()
            if rec["status"] == "DECIDED":
                decided += 1
                if not rec["all_phases_3A"]:
                    ces.append(rec)
            else:
                cap_ex += 1
    dt = round(time.time() - t0, 2)
    print(f"[{name}] L={lmin}..{lmax} words={len(vs)} decided={decided} cap_ex={cap_ex} CEs={len(ces)} ({dt}s)", flush=True)
    for ce in ces:
        print("  CE:", json.dumps(ce), flush=True)
    return {"family": name, "L_range": [lmin, lmax], "cap": cap, "total": len(vs),
            "decided": decided, "cap_exceeded": cap_ex, "counterexamples": ces, "sec": dt}


def run_gap_family(name, alphabet, lmin, lmax, cap, workers=12):
    ws = []
    for L in range(lmin, lmax + 1):
        ws.extend(necklaces_alphabet(L, alphabet))
    t0 = time.time()
    decided = 0
    cap_ex = 0
    ces = []
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(run_word, w, cap) for w in ws]
        for fut in as_completed(futs):
            rec = fut.result()
            if rec["status"] == "DECIDED":
                decided += 1
                if not rec["all_phases_3A"]:
                    ces.append(rec)
            else:
                cap_ex += 1
    dt = round(time.time() - t0, 2)
    print(f"[{name}] L={lmin}..{lmax} words={len(ws)} decided={decided} cap_ex={cap_ex} CEs={len(ces)} ({dt}s)", flush=True)
    for ce in ces:
        print("  CE:", json.dumps(ce), flush=True)
    return {"family": name, "alphabet": list(alphabet), "L_range": [lmin, lmax], "cap": cap, "total": len(ws),
            "decided": decided, "cap_exceeded": cap_ex, "counterexamples": ces, "sec": dt}


def main():
    res = []
    res.append(run_v_family("all_binary_v", 1, 16, 20_000_000, no_adj_11=False))
    res.append(run_v_family("no_adj_11_gaps_ge2", 2, 20, 50_000_000, no_adj_11=True))
    res.append(run_gap_family("gaps_345", (3, 4, 5), 3, 21, 50_000_000))
    res.append(run_gap_family("gaps_357", (3, 5, 7), 3, 24, 100_000_000))
    (HERE / "ablate_binary_and_gaps_results.json").write_text(json.dumps(res, indent=1), encoding="utf-8")


if __name__ == "__main__":
    main()
