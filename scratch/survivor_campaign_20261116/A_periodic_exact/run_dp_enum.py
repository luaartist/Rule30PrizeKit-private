import ctypes, json, time, sys, os
import numpy as np
from concurrent.futures import ProcessPoolExecutor, as_completed
from cyc import driver_from_word


def necklaces_by_L(L):
    out = []
    def rec(prefix, s):
        if s == L:
            w = tuple(prefix)
            n = len(w)
            rots = [w[i:] + w[:i] for i in range(n)]
            if w == min(rots) and len(set(rots)) == n:
                out.append(w)
            return
        for g in (3, 5):
            if s + g <= L:
                prefix.append(g); rec(prefix, s + g); prefix.pop()
    rec([], 0)
    return out

DLL_PATH = os.path.abspath("./fast_cyc.dll")


def _worker_init(cap_dp, ht_bits):
    global _lib, _ht64, _ck64, _ht128, _ck128, _ht_size, _dp_shift
    _lib = ctypes.CDLL(DLL_PATH)
    _lib.brent_scan_64.argtypes = [
        ctypes.c_uint64, ctypes.c_int, ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
    ]
    _lib.brent_scan_64.restype = ctypes.c_int
    _lib.brent_scan_128.argtypes = [
        ctypes.c_uint64, ctypes.c_uint64, ctypes.c_int, ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ]
    _lib.brent_scan_128.restype = ctypes.c_int
    _lib.dp_scan_64.argtypes = [
        ctypes.c_uint64, ctypes.c_int, ctypes.c_uint64,
        ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_int,
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
    ]
    _lib.dp_scan_64.restype = ctypes.c_int
    _lib.dp_scan_128.argtypes = [
        ctypes.c_uint64, ctypes.c_uint64, ctypes.c_int, ctypes.c_uint64,
        ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_int,
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ]
    _lib.dp_scan_128.restype = ctypes.c_int

    _ht_size = 1 << ht_bits
    # Choose dp_shift so expected DPs <= _ht_size // 2
    _dp_shift = 10
    while (cap_dp >> _dp_shift) > (_ht_size // 2):
        _dp_shift += 1
    _ht64 = np.zeros(_ht_size * 3, dtype=np.uint64)
    _ck64 = np.empty(((cap_dp >> 16) + 4) * 2, dtype=np.uint64)
    _ht128 = np.zeros(_ht_size * 5, dtype=np.uint64)
    _ck128 = np.empty(((cap_dp >> 16) + 4) * 4, dtype=np.uint64)


def run_dp_one(w, cap_dp, brent_pre_cap=1_000_000):
    d, P, _ = driver_from_word(w)
    L = sum(w)
    t0 = time.time()
    mu = ctypes.c_uint64()
    lam = ctypes.c_uint64()
    cnt1 = ctypes.c_uint64()
    first1 = ctypes.c_uint64()

    if P <= 64:
        acc = ctypes.c_uint64()
        ok = 0
        if brent_pre_cap > 0:
            ok = _lib.brent_scan_64(
                ctypes.c_uint64(d), P, brent_pre_cap,
                ctypes.byref(mu), ctypes.byref(lam), ctypes.byref(cnt1),
                ctypes.byref(first1), ctypes.byref(acc)
            )
        if not ok and cap_dp > brent_pre_cap:
            _ht64.fill(0)
            ok = _lib.dp_scan_64(
                ctypes.c_uint64(d), P, cap_dp,
                _ht64.ctypes.data, _ht_size, _ck64.ctypes.data, _dp_shift,
                ctypes.byref(mu), ctypes.byref(lam), ctypes.byref(cnt1),
                ctypes.byref(first1), ctypes.byref(acc)
            )
        acc_val = int(acc.value)
    else:
        alo = ctypes.c_uint64()
        ahi = ctypes.c_uint64()
        d_lo = d & ((1 << 64) - 1)
        d_hi = d >> 64
        ok = 0
        if brent_pre_cap > 0:
            ok = _lib.brent_scan_128(
                ctypes.c_uint64(d_lo), ctypes.c_uint64(d_hi), P, brent_pre_cap,
                ctypes.byref(mu), ctypes.byref(lam), ctypes.byref(cnt1),
                ctypes.byref(first1), ctypes.byref(alo), ctypes.byref(ahi)
            )
        if not ok and cap_dp > brent_pre_cap:
            _ht128.fill(0)
            ok = _lib.dp_scan_128(
                ctypes.c_uint64(d_lo), ctypes.c_uint64(d_hi), P, cap_dp,
                _ht128.ctypes.data, _ht_size, _ck128.ctypes.data, _dp_shift,
                ctypes.byref(mu), ctypes.byref(lam), ctypes.byref(cnt1),
                ctypes.byref(first1), ctypes.byref(alo), ctypes.byref(ahi)
            )
        acc_val = int(alo.value) | (int(ahi.value) << 64)

    dt = round(time.time() - t0, 3)
    rec = {"word": list(w), "blocks": len(w), "L": L, "P": P}
    if ok != 1:
        rec.update({"status": "CAP_EXCEEDED" if ok == 0 else "HT_FULL", "cap": cap_dp, "sec": dt})
    else:
        f1 = None if first1.value == 0xFFFFFFFFFFFFFFFF else int(first1.value)
        odd_miss = [t for t in range(1, P, 2) if not ((acc_val >> t) & 1)]
        rec.update({
            "status": "DECIDED",
            "transient_mu": int(mu.value),
            "cycle_lam": int(lam.value),
            "row1_010_per_cycle": int(cnt1.value),
            "row1_first_010_in_cycle_K": f1,
            "odd_rows_without_010_in_cycle": odd_miss,
            "all_phases_3A": (len(odd_miss) == 0),
            "rows_with_010_mask_hex": hex(acc_val),
            "sec": dt,
        })
    return rec


def validate_dp():
    ref = json.load(open("fast_enum_L3_32.json"))
    dec = [r for r in ref if r["status"] == "DECIDED"]
    # Test dp_scan_64 with brent_pre_cap=0 and small dp_shift=6 on first 14 words (up to lam=15M)
    _worker_init(600_000_000, 19)
    global _dp_shift
    # Test both 64-bit and 128-bit paths on small/medium words with brent_pre_cap=0!
    for r in dec[:16]:
        w = tuple(r["word"])
        _dp_shift = 8 if r["cycle_lam"] < 2_000_000 else 12
        r_dp = run_dp_one(w, 600_000_000, brent_pre_cap=0)
        for k in ["status", "transient_mu", "cycle_lam", "row1_010_per_cycle", "row1_first_010_in_cycle_K", "rows_with_010_mask_hex"]:
            assert r_dp[k] == r[k], f"DP mismatch on {w} key={k}: dp={r_dp[k]} vs ref={r[k]}"
        # Also force 128-bit path directly on first 6 words
        if r["L"] <= 14:
            d, P, _ = driver_from_word(w)
            _ht128.fill(0)
            mu = ctypes.c_uint64(); lam = ctypes.c_uint64(); cnt1 = ctypes.c_uint64()
            f1 = ctypes.c_uint64(); alo = ctypes.c_uint64(); ahi = ctypes.c_uint64()
            ok = _lib.dp_scan_128(d, 0, P, 1_000_000, _ht128.ctypes.data, _ht_size, _ck128.ctypes.data, 6,
                                    ctypes.byref(mu), ctypes.byref(lam), ctypes.byref(cnt1),
                                    ctypes.byref(f1), ctypes.byref(alo), ctypes.byref(ahi))
            assert ok == 1 and mu.value == r["transient_mu"] and lam.value == r["cycle_lam"] and cnt1.value == r["row1_010_per_cycle"]
    print(f"DP validation PASSED on {len(dec[:16])} decided words (64-bit + 128-bit paths, 0 mismatches)!")


def _task_wrapper(args):
    return run_dp_one(*args)


def main():
    mode = sys.argv[1]
    if mode == "validate":
        validate_dp()
        return
    # Usage: python run_dp_enum.py run <out_json> <log> <cap_dp> <ht_bits> <workers> <Lmin> <Lmax> [skip_json]
    out_json = sys.argv[2]
    log_path = sys.argv[3]
    cap_dp = int(sys.argv[4])
    ht_bits = int(sys.argv[5])
    workers = int(sys.argv[6])
    Lmin = int(sys.argv[7])
    Lmax = int(sys.argv[8])
    max_blocks = int(sys.argv[9]) if len(sys.argv) > 9 else 999
    skip_json = sys.argv[10] if len(sys.argv) > 10 else None

    existing = {}
    if skip_json:
        for sj in skip_json.split(","):
            if sj and os.path.exists(sj):
                for r in json.load(open(sj)):
                    if r["status"] == "DECIDED":
                        existing[tuple(r["word"])] = r

    tasks = []
    for L in range(Lmin, Lmax + 1):
        for w in necklaces_by_L(L):
            if len(w) <= max_blocks and w not in existing:
                tasks.append((w, cap_dp, 1_000_000))

    log = open(log_path, "w", encoding="utf-8")
    def say(s):
        print(s, flush=True)
        log.write(s + "\n")
        log.flush()

    say(f"=== DP enum L={Lmin}..{Lmax} max_blocks={max_blocks} pending={len(tasks)} pre_decided={len(existing)} cap_dp={cap_dp} workers={workers}")
    t_start = time.time()
    results = [r for w, r in existing.items() if Lmin <= r["L"] <= Lmax and r["blocks"] <= max_blocks]
    with ProcessPoolExecutor(max_workers=workers, initializer=_worker_init, initargs=(cap_dp, ht_bits)) as ex:
        futs = [ex.submit(_task_wrapper, t) for t in tasks]
        for fut in as_completed(futs):
            rec = fut.result()
            results.append(rec)
            say(json.dumps(rec))
    results.sort(key=lambda r: (r["L"], r["word"]))
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=1)
    dec = sum(1 for r in results if r["status"] == "DECIDED")
    ce = sum(1 for r in results if r["status"] != "DECIDED")
    say(f"=== done total={len(results)} decided={dec} unresolved={ce} wall={round(time.time() - t_start, 2)}s")


if __name__ == "__main__":
    main()
