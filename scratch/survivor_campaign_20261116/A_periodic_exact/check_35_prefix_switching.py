"""Check whether finite prefixes (arbitrary short prefixes, {3,5}-gap prefixes, or U[0..146]+{3,5})
can switch periodic {3,5} tails into alternate attractors (especially 010-avoiding ones) via next_col,
and test the g35_beam_longest_subwords_not_avoiding word from candidates_for_A.json.
"""
import ctypes
import itertools
import json
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
U = (HERE.parent / "data" / "u_empty_S20000.txt").read_text(encoding="utf-8").strip()
lib = ctypes.CDLL(str(HERE / "fast_exact.dll"))
lib.compute_tail_row1.argtypes = [
    ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t,
    ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t,
    ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_size_t), ctypes.POINTER(ctypes.c_size_t),
    ctypes.POINTER(ctypes.c_size_t), ctypes.POINTER(ctypes.c_size_t),
]
lib.compute_tail_row1.restype = ctypes.c_int

TAIL_CACHE = {}


def get_tail_buf(tail_word):
    tw = tuple(tail_word)
    if tw not in TAIL_CACHE:
        bits = []
        for g in tw:
            bits.extend([0] * (g - 1) + [1])
        TAIL_CACHE[tw] = ((ctypes.c_uint8 * len(bits))(*bits), len(bits))
    return TAIL_CACHE[tw]


def run_prefix_tail(prefix_bits, tail_word, cap=2_000_000):
    t_arr, t_len = get_tail_buf(tail_word)
    u_arr = (ctypes.c_uint8 * len(prefix_bits))(*prefix_bits)
    b = len(prefix_bits) - 1
    mu, lam = ctypes.c_uint64(), ctypes.c_uint64()
    lp, pp, occ, max_pp = ctypes.c_size_t(), ctypes.c_size_t(), ctypes.c_size_t(), ctypes.c_size_t()
    rc = lib.compute_tail_row1(
        u_arr, b, t_arr, t_len, cap,
        ctypes.byref(mu), ctypes.byref(lam),
        ctypes.byref(lp), ctypes.byref(pp),
        ctypes.byref(occ), ctypes.byref(max_pp),
    )
    if rc != 1:
        raise RuntimeError(f"compute_tail_row1 failed rc={rc} for len={len(prefix_bits)} tail={tail_word}")
    return pp.value, occ.value, lp.value, lam.value


def gap_prefixes(max_k, z_range=range(0, 5)):
    out = []
    for z in z_range:
        if z > 0:
            out.append(([0] * z, f"z{z}"))
        for k in range(0, max_k + 1):
            for seq in itertools.product((3, 5), repeat=k):
                bits = [0] * z + [1]
                for g in seq:
                    bits.extend([0] * (g - 1) + [1])
                out.append((bits, f"z{z}_" + ",".join(map(str, seq))))
    return out


def test_beam_word():
    b_path = HERE.parent / "B_adversarial_game" / "beam_g35_W500_S10000.json"
    rec = json.loads(b_path.read_text(encoding="utf-8"))
    w = rec["record_gap_word_tail"]
    v_bits = []
    for g in w:
        v_bits.extend([0] * (g - 1) + [1])
    L = len(v_bits)
    P = 2 * L
    mask = (1 << P) - 1
    d = 0
    for t in range(P):
        bit = 1 if (t % 2 == 0) else (1 - v_bits[(t // 2) % L])
        d |= bit << t
    top = P - 1
    a, b = 0, d
    K_max = 100_000
    r = [0, (b >> 1) & 1]
    occ = []
    first_k = None
    for k in range(2, K_max + 1):
        c = ((b >> 1) | ((b & 1) << top)) ^ (b | a)
        a, b = b, c & mask
        r.append((b >> 1) & 1)
        if k >= 3 and r[k - 2] == 0 and r[k - 1] == 1 and r[k] == 0:
            kk = k - 3
            occ.append(kk)
            if first_k is None:
                first_k = kk
    # Also test U[0..146] followed by this periodic tail via packed row simulation up to K=30000
    u_pref = [int(ch) for ch in U[:147]]
    K_ep = 30_000
    T = K_ep + 4
    d_ep = 0
    for t in range(T):
        if t % 2 == 0:
            bit = 1
        else:
            s = t // 2
            bit = 1 - (u_pref[s] if s < len(u_pref) else v_bits[(s - len(u_pref)) % L])
        d_ep |= bit << t
    wp, wc = 0, d_ep
    rep = [0, (wc >> 1) & 1]
    occ_ep = []
    for k in range(2, K_ep + 1):
        wp, wc = wc, (wc >> 1) ^ (wc | wp)
        rep.append((wc >> 1) & 1)
        if k >= 3 and rep[k - 2] == 0 and rep[k - 1] == 1 and rep[k] == 0:
            occ_ep.append(k - 3)
    return {
        "word_len_gaps": len(w),
        "L": L,
        "P": P,
        "periodic_K_max": K_max,
        "periodic_010_count": len(occ),
        "periodic_first_010_K": first_k,
        "periodic_last_010_K": occ[-1] if occ else None,
        "periodic_max_gap_between_010": max((occ[i + 1] - occ[i] for i in range(len(occ) - 1)), default=None),
        "u147_prefix_K_max": K_ep,
        "u147_prefix_010_count": len(occ_ep),
        "u147_prefix_first_010_K": occ_ep[0] if occ_ep else None,
        "u147_prefix_last_010_K": occ_ep[-1] if occ_ep else None,
        "u147_prefix_max_gap_between_010": max((occ_ep[i + 1] - occ_ep[i] for i in range(len(occ_ep) - 1)), default=None),
    }


def main():
    t0 = time.time()
    results = {"arbitrary_prefixes": [], "g35_prefixes": [], "u147_plus_g35_prefixes": [], "beam_subword": None}

    # 1. Arbitrary prefixes up to length 12 (for [3], [5]) and length 10 (for [3,5], [5,3])
    arb_specs = [
        ((3,), 12),
        ((5,), 12),
        ((3, 5), 10),
        ((5, 3), 10),
    ]
    for tw, max_len in arb_specs:
        attractors = {}
        ces = []
        total = 0
        for plen in range(1, max_len + 1):
            for pat in range(1 << plen):
                bits = [(pat >> i) & 1 for i in range(plen)]
                pp, occ, lp, lam = run_prefix_tail(bits, tw)
                total += 1
                key = f"per={pp}_occ={occ}"
                attractors[key] = attractors.get(key, 0) + 1
                if occ == 0:
                    ces.append({"prefix_bits": bits, "tail": list(tw), "pp": pp, "lp": lp})
        rec = {"tail": list(tw), "max_prefix_len": max_len, "total_prefixes": total, "attractors": attractors, "counterexamples": ces[:20]}
        results["arbitrary_prefixes"].append(rec)
        print(f"[arb] tail={list(tw)} len<= {max_len} total={total} attractors={attractors} CEs={len(ces)}", flush=True)

    # 2. {3,5} gap prefixes
    prefs8 = gap_prefixes(8)
    prefs6 = gap_prefixes(6)
    prefs3 = gap_prefixes(3)
    g35_specs = [
        ((3,), prefs8),
        ((5,), prefs8),
        ((3, 5), prefs8),
        ((5, 3), prefs8),
        ((3, 3, 5), prefs6),
        ((3, 5, 3), prefs6),
        ((5, 3, 3), prefs6),
        ((3, 5, 5), prefs6),
        ((5, 3, 5), prefs6),
        ((5, 5, 3), prefs6),
        ((3, 3, 3, 5), prefs3),
        ((3, 3, 5, 3), prefs3),
        ((3, 5, 3, 3), prefs3),
        ((5, 3, 3, 3), prefs3),
    ]
    for tw, plist in g35_specs:
        attractors = {}
        ces = []
        for bits, label in plist:
            pp, occ, lp, lam = run_prefix_tail(bits, tw)
            key = f"per={pp}_occ={occ}"
            attractors[key] = attractors.get(key, 0) + 1
            if occ == 0:
                ces.append({"label": label, "prefix_bits": bits, "tail": list(tw), "pp": pp, "lp": lp})
        rec = {"tail": list(tw), "num_prefixes": len(plist), "attractors": attractors, "counterexamples": ces[:20]}
        results["g35_prefixes"].append(rec)
        print(f"[g35-pref] tail={list(tw)} count={len(plist)} attractors={attractors} CEs={len(ces)}", flush=True)

    # 3. U[0..146] + {3,5} bridge (0..5 blocks) + periodic tail
    u147 = [int(ch) for ch in U[:147]]
    bridge_prefs = []
    for k in range(0, 6):
        for seq in itertools.product((3, 5), repeat=k):
            bits = list(u147)
            for g in seq:
                bits.extend([0] * (g - 1) + [1])
            bridge_prefs.append((bits, "u147_" + ",".join(map(str, seq))))
    for tw in [(3,), (5,), (3, 5), (5, 3), (3, 3, 5), (3, 5, 3), (5, 3, 3), (3, 5, 5), (5, 3, 5), (5, 5, 3)]:
        attractors = {}
        ces = []
        for bits, label in bridge_prefs:
            pp, occ, lp, lam = run_prefix_tail(bits, tw)
            key = f"per={pp}_occ={occ}"
            attractors[key] = attractors.get(key, 0) + 1
            if occ == 0:
                ces.append({"label": label, "tail": list(tw), "pp": pp, "lp": lp})
        rec = {"tail": list(tw), "num_prefixes": len(bridge_prefs), "attractors": attractors, "counterexamples": ces[:20]}
        results["u147_plus_g35_prefixes"].append(rec)
        print(f"[u147+g35] tail={list(tw)} count={len(bridge_prefs)} attractors={attractors} CEs={len(ces)}", flush=True)

    # 4. Beam longest non-avoiding subword
    results["beam_subword"] = test_beam_word()
    print(f"[beam_subword] {json.dumps(results['beam_subword'])}", flush=True)

    results["sec"] = round(time.time() - t0, 2)
    (HERE / "prefix_switching_results.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"Done in {results['sec']}s", flush=True)


if __name__ == "__main__":
    main()
