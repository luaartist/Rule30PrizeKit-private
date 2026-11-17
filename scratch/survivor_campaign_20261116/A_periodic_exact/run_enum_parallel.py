import ctypes, json, time, sys, os
from concurrent.futures import ProcessPoolExecutor, as_completed
from cyc import driver_from_word
from enum_periodic import necklaces_by_L

DLL_PATH = os.path.abspath("./fast_cyc.dll")


def _worker_init():
    global _lib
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


def _run_word(args):
    w, cap = args
    d, P, _ = driver_from_word(w)
    L = sum(w)
    t0 = time.time()
    mu = ctypes.c_uint64()
    lam = ctypes.c_uint64()
    cnt1 = ctypes.c_uint64()
    first1 = ctypes.c_uint64()
    if P <= 64:
        acc = ctypes.c_uint64()
        ok = _lib.brent_scan_64(
            ctypes.c_uint64(d), P, cap,
            ctypes.byref(mu), ctypes.byref(lam), ctypes.byref(cnt1),
            ctypes.byref(first1), ctypes.byref(acc)
        )
        acc_val = int(acc.value)
    else:
        alo = ctypes.c_uint64()
        ahi = ctypes.c_uint64()
        ok = _lib.brent_scan_128(
            ctypes.c_uint64(d & ((1 << 64) - 1)), ctypes.c_uint64(d >> 64), P, cap,
            ctypes.byref(mu), ctypes.byref(lam), ctypes.byref(cnt1),
            ctypes.byref(first1), ctypes.byref(alo), ctypes.byref(ahi)
        )
        acc_val = int(alo.value) | (int(ahi.value) << 64)
    dt = round(time.time() - t0, 3)
    rec = {"word": list(w), "blocks": len(w), "L": L, "P": P}
    if not ok:
        rec.update({"status": "CAP_EXCEEDED", "cap": cap, "sec": dt})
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


def main():
    Lmin = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    Lmax = int(sys.argv[2]) if len(sys.argv) > 2 else 32
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 1_500_000_000
    workers = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    out_json = sys.argv[5] if len(sys.argv) > 5 else "fast_enum_L3_32.json"
    log_path = sys.argv[6] if len(sys.argv) > 6 else "fast_enum_L3_32.log"

    tasks = []
    for L in range(Lmin, Lmax + 1):
        for w in necklaces_by_L(L):
            tasks.append((w, cap))

    log = open(log_path, "w", encoding="utf-8")
    def say(s):
        print(s, flush=True)
        log.write(s + "\n")
        log.flush()

    say(f"=== parallel run L={Lmin}..{Lmax} words={len(tasks)} cap={cap} workers={workers}")
    t_start = time.time()
    results = []
    with ProcessPoolExecutor(max_workers=workers, initializer=_worker_init) as ex:
        futs = [ex.submit(_run_word, t) for t in tasks]
        for fut in as_completed(futs):
            rec = fut.result()
            results.append(rec)
            say(json.dumps(rec))
    results.sort(key=lambda r: (r["L"], r["word"]))
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=1)
    dec = sum(1 for r in results if r["status"] == "DECIDED")
    ce = sum(1 for r in results if r["status"] == "CAP_EXCEEDED")
    say(f"=== done total={len(results)} decided={dec} cap_exceeded={ce} wall={round(time.time() - t_start, 2)}s")


if __name__ == "__main__":
    main()
