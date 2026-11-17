import ctypes, time, json, sys
import numpy as np
from cyc import driver_from_word
from enum_periodic import brent_fast, cycle_scan, packed_row, necklaces_by_L
import tails_exact

lib = ctypes.CDLL("./fast_cyc.dll")

lib.brent_scan_64.argtypes = [
    ctypes.c_uint64, ctypes.c_int, ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint64),
]
lib.brent_scan_64.restype = ctypes.c_int

lib.brent_scan_128.argtypes = [
    ctypes.c_uint64, ctypes.c_uint64, ctypes.c_int, ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
]
lib.brent_scan_128.restype = ctypes.c_int

lib.extract_col0_64.argtypes = [
    ctypes.c_uint64, ctypes.c_int, ctypes.c_uint64, ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_uint8)
]
lib.extract_col0_64.restype = ctypes.c_int

lib.next_col_c.argtypes = [
    ctypes.POINTER(ctypes.c_uint8), ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8), ctypes.c_int,
    ctypes.c_uint8,
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_uint32), ctypes.c_uint32,
    ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
]
lib.next_col_c.restype = ctypes.c_int


def c_brent(d, P, cap):
    mu = ctypes.c_uint64()
    lam = ctypes.c_uint64()
    cnt1 = ctypes.c_uint64()
    first1 = ctypes.c_uint64()
    if P <= 64:
        acc = ctypes.c_uint64()
        ok = lib.brent_scan_64(
            ctypes.c_uint64(d), P, cap,
            ctypes.byref(mu), ctypes.byref(lam), ctypes.byref(cnt1),
            ctypes.byref(first1), ctypes.byref(acc)
        )
        if not ok:
            return None
        f1 = None if first1.value == 0xFFFFFFFFFFFFFFFF else int(first1.value)
        return int(mu.value), int(lam.value), int(cnt1.value), f1, int(acc.value)
    elif P <= 128:
        acc_lo = ctypes.c_uint64()
        acc_hi = ctypes.c_uint64()
        d_lo = d & ((1 << 64) - 1)
        d_hi = d >> 64
        ok = lib.brent_scan_128(
            ctypes.c_uint64(d_lo), ctypes.c_uint64(d_hi), P, cap,
            ctypes.byref(mu), ctypes.byref(lam), ctypes.byref(cnt1),
            ctypes.byref(first1), ctypes.byref(acc_lo), ctypes.byref(acc_hi)
        )
        if not ok:
            return None
        f1 = None if first1.value == 0xFFFFFFFFFFFFFFFF else int(first1.value)
        acc = int(acc_lo.value) | (int(acc_hi.value) << 64)
        return int(mu.value), int(lam.value), int(cnt1.value), f1, acc
    else:
        raise ValueError(f"P={P} > 128")


def antidiag_row1(d_bits_fn, K):
    """Exact anti-diagonal recurrence from FACT_SHEET.md:
    D_n[k] = recon a k (n-k), D_n[1] = a(n-1),
    D_n[k+2] = D_n[k+1] xor (D_{n-1}[k+1] || D_{n-2}[k]);
    row 1 depth n-1 = D_n[n-1].
    """
    # Compute D_n for n = 0 .. K+1, where D_n has entries k = 0 .. n
    D_prev2 = [0]          # D_0: k=0 -> 0
    D_prev1 = [0, d_bits_fn(0)]  # D_1: k=0 -> 0, k=1 -> a(0)
    r = [0, d_bits_fn(1)]  # wait: row 1 is t=1: recon a 0 1 = 0, recon a 1 1 = a(1)
    # Wait: D_n[n-1] = recon a (n-1) 1!
    # At n=1: D_1[0] = recon a 0 1 = 0.
    # At n=2: D_2[1] = recon a 1 1 = a(1).
    row1 = [0]  # k=0
    for n in range(2, K + 2):
        D_cur = [0, d_bits_fn(n - 1)]
        for k in range(0, n - 1):
            # k+2 goes from 2 to n
            v = D_cur[k + 1] ^ (D_prev1[k + 1] | D_prev2[k])
            D_cur.append(v)
        row1.append(D_cur[n - 1])
        D_prev2, D_prev1 = D_prev1, D_cur
    return row1


def test_validation():
    print("=== Validation 1: C cyclic vs Python cyclic vs packed_row vs anti-diagonal ===")
    test_words = [(3,), (5,), (3, 5), (3, 3, 5), (3, 5, 5), (3, 3, 3, 5), (3, 3, 5, 5)]
    for w in test_words:
        d, P, v = driver_from_word(w)
        r_c64 = c_brent(d, P, 3_000_000)
        # Also test 128-bit path by calling brent_scan_128 directly on P<=64!
        mu128 = ctypes.c_uint64(); lam128 = ctypes.c_uint64()
        cnt128 = ctypes.c_uint64(); f128 = ctypes.c_uint64()
        alo = ctypes.c_uint64(); ahi = ctypes.c_uint64()
        ok128 = lib.brent_scan_128(d, 0, P, 3_000_000, ctypes.byref(mu128), ctypes.byref(lam128),
                                   ctypes.byref(cnt128), ctypes.byref(f128), ctypes.byref(alo), ctypes.byref(ahi))
        assert ok128 == 1
        r_c128 = (mu128.value, lam128.value, cnt128.value,
                  None if f128.value == 0xFFFFFFFFFFFFFFFF else f128.value,
                  alo.value | (ahi.value << 64))
        mu_p, lam_p = brent_fast(d, P, 3_000_000)
        acc_p, cnt1_p, f1_p = cycle_scan(d, P, mu_p, lam_p)
        r_py = (mu_p, lam_p, cnt1_p, f1_p, acc_p)
        assert r_c64 == r_py == r_c128, f"Mismatch on {w}: c64={r_c64} c128={r_c128} py={r_py}"

        # Compare anti-diagonal and packed_row up to K=700
        K = 700
        fn = lambda t, d=d, P=P: (d >> (t % P)) & 1
        ad = antidiag_row1(fn, K)
        Ws = packed_row(fn, K, K + 4)
        pr = [(Ws[k] >> 1) & 1 for k in range(K + 1)]
        # Also expand cyclic row 1
        a, b = 0, d
        mask = (1 << P) - 1
        top = P - 1
        cy = []
        for k in range(K + 1):
            cy.append((a >> 1) & 1)
            a, b = b, (((b >> 1) | ((b & 1) << top)) ^ (b | a)) & mask
        mism_ad = sum(1 for k in range(K + 1) if ad[k] != pr[k])
        mism_cy = sum(1 for k in range(K + 1) if cy[k] != pr[k])
        assert mism_ad == 0 and mism_cy == 0, f"Row1 mismatch on {w}: ad={mism_ad}, cy={mism_cy}"
        print(f"  PASS {w} (P={P}): mu={mu_p}, lam={lam_p}, cnt1={cnt1_p}, 0 mismatches over K={K}")

    # Also test a P>64 word with direct non-cyclic recon over K=600 (even without finding its cycle)
    w_big = (3,)*10 + (5,)*2 # L=40, P=80
    d, P, v = driver_from_word(w_big)
    assert P == 80
    fn = lambda t, d=d, P=P: (d >> (t % P)) & 1
    K = 600
    ad = antidiag_row1(fn, K)
    Ws = packed_row(fn, K, K + 4)
    pr = [(Ws[k] >> 1) & 1 for k in range(K + 1)]
    mism_ad = sum(1 for k in range(K + 1) if ad[k] != pr[k])
    assert mism_ad == 0
    print(f"  PASS P={P} anti-diag vs packed_row over K={K}: 0 mismatches")

    print("\n=== Validation 2: C next_col_c vs Python tails_exact ===")
    for b, w in [(146, (3,)), (146, (5, 3)), (151, (3, 3, 5)), (302, (5,))]:
        res_py = tails_exact.row1_exact(b, w)
        d_fn, L = tails_exact.build_driver(b, w)
        P = 2 * L
        T0 = 2 * (b + 1)
        e_bits = 0
        for tau in range(P):
            e_bits |= d_fn(T0 + tau) << tau
        r = c_brent(e_bits, P, 3_000_000)
        mu, lam, _, _, _ = r
        col = np.empty(mu + lam, dtype=np.uint8)
        lib.extract_col0_64(e_bits, P, mu, lam, col.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)))
        pre_np, per_np = tails_exact.minimize(col[:mu].tolist(), col[mu:].tolist())
        cur_pre = np.array(pre_np, dtype=np.uint8)
        cur_per = np.array(per_np, dtype=np.uint8)
        cap_buf = T0 * 2 + 4 * lam + 100
        buf = np.empty(cap_buf, dtype=np.uint8)
        seen_k = np.empty(4 * lam + 100, dtype=np.int32)
        seen_stamp = np.zeros(4 * lam + 100, dtype=np.uint32)
        kmp_pi = np.empty(4 * lam + 100, dtype=np.int32)
        k0 = ctypes.c_int()
        k1 = ctypes.c_int()
        stamp = 1
        for t in range(T0 - 1, 0, -1):
            lp = len(cur_pre)
            pp = len(cur_per)
            if lp + 4 * pp + 8 > len(buf):
                buf = np.empty(lp + 4 * pp + 10000, dtype=np.uint8)
            if 4 * pp > len(seen_k):
                seen_k = np.empty(4 * pp + 1000, dtype=np.int32)
                seen_stamp = np.zeros(4 * pp + 1000, dtype=np.uint32)
                kmp_pi = np.empty(4 * pp + 1000, dtype=np.int32)
                stamp = 1
            lib.next_col_c(
                cur_pre.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)), lp,
                cur_per.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)), pp,
                d_fn(t),
                buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
                seen_k.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                seen_stamp.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                stamp,
                kmp_pi.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                ctypes.byref(k0), ctypes.byref(k1)
            )
            stamp += 1
            cur_pre = buf[:k0.value].copy()
            cur_per = buf[k0.value:k1.value].copy()
        assert cur_pre.tolist() == res_py["pre"] and cur_per.tolist() == res_py["per"]
        print(f"  PASS tail b={b}, w={w}: pre={len(cur_pre)}, per={len(cur_per)} exact match")


def benchmark_probe():
    print("\n=== Benchmark & Probe L=17..22 ===")
    for L in range(17, 23):
        ws = necklaces_by_L(L)
        for w in ws:
            d, P, v = driver_from_word(w)
            t0 = time.time()
            r = c_brent(d, P, 500_000_000)
            dt = time.time() - t0
            if r is None:
                print(f"  L={L} P={P} {list(w)} CAP_EXCEEDED(5e8) {dt:.2f}s", flush=True)
            else:
                mu, lam, cnt1, f1, acc = r
                odd_miss = [t for t in range(1, P, 2) if not ((acc >> t) & 1)]
                print(f"  L={L} P={P} {list(w)} mu={mu} lam={lam} cnt1={cnt1} odd_miss={odd_miss} {dt:.3f}s", flush=True)


if __name__ == "__main__":
    test_validation()
    benchmark_probe()
