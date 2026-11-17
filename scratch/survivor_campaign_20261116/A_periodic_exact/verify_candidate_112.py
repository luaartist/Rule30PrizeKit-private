"""Test and independently verify candidate [1, 1, 2] from B_adversarial_game/candidates_for_A.json."""
import ctypes
import json
from pathlib import Path
from cyc import driver_from_word, brent, cycle_010, make_step
from tails_exact import row1_exact, has010_cyclic, U

HERE = Path(__file__).resolve().parent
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
U_BUF = (ctypes.c_uint8 * len(U))(*[int(c) for c in U])


def c_tail(b, word, cap=1_000_000):
    tail = []
    for g in word:
        tail += [0] * (g - 1) + [1]
    t_arr = (ctypes.c_uint8 * len(tail))(*tail)
    mu, lam = ctypes.c_uint64(), ctypes.c_uint64()
    lp, pp, occ, max_pp = ctypes.c_size_t(), ctypes.c_size_t(), ctypes.c_size_t(), ctypes.c_size_t()
    rc = lib.compute_tail_row1(
        U_BUF, b, t_arr, len(tail), cap,
        ctypes.byref(mu), ctypes.byref(lam),
        ctypes.byref(lp), ctypes.byref(pp),
        ctypes.byref(occ), ctypes.byref(max_pp),
    )
    assert rc == 1
    return {
        "tail_mu": mu.value, "tail_lam": lam.value,
        "row1_preperiod": lp.value, "row1_period": pp.value,
        "row1_010_per_period": occ.value, "max_col_period": max_pp.value,
    }


def antidiag_row1(d_bits_fn, K_max):
    """Direct anti-diagonal recurrence from FACT_SHEET.md line 54."""
    D_m2 = [0]
    D_m1 = [0, d_bits_fn(0)]
    row1 = {0: 0, 1: D_m1[1]}
    for n in range(2, K_max + 2):
        D_cur = [0, d_bits_fn(n - 1)]
        for k in range(0, n - 1):
            D_cur.append(D_cur[k + 1] ^ (D_m1[k + 1] | D_m2[k]))
        row1[n - 1] = D_cur[n - 1]
        D_m2, D_m1 = D_m1, D_cur
    return [row1[k] for k in range(K_max + 1)]


def main():
    w = (1, 1, 2)
    d, P, v = driver_from_word(w)
    mu, lam = brent(d, P, 100_000)
    acc, cnt1, first1 = cycle_010(d, P, mu, lam)

    K_check = 1500
    r_anti = antidiag_row1(lambda t: (d >> (t % P)) & 1, K_check)
    occ_anti = [k for k in range(K_check - 3) if (r_anti[k + 1], r_anti[k + 2], r_anti[k + 3]) == (0, 1, 0)]

    step = make_step(P)
    a, b = 0, d
    cyc_row1 = []
    for _ in range(mu + lam):
        cyc_row1.append((a >> 1) & 1)
        a, b = step(a, b)
    mism_anti = 0
    for k in range(K_check + 1):
        exp = cyc_row1[k] if k < mu else cyc_row1[mu + (k - mu) % lam]
        if r_anti[k] != exp:
            mism_anti += 1

    # Also test actual survivor prefix u_empty[0..b] + [1,1,2] tail rotations
    blacks = [i for i, c in enumerate(U) if c == '1' and i >= 146]
    bsel = [blacks[0], blacks[1], blacks[2]] + [min(blacks, key=lambda x: abs(x - y)) for y in (300, 1000, 3001)]
    tail_tests = []
    for rot in [(1, 1, 2), (1, 2, 1), (2, 1, 1)]:
        # cross-check b=146 vs Python row1_exact
        py_res = row1_exact(bsel[0], rot)
        py_occ = len(has010_cyclic(py_res["per"]))
        c_res0 = c_tail(bsel[0], rot)
        assert c_res0["row1_preperiod"] == len(py_res["pre"])
        assert c_res0["row1_period"] == len(py_res["per"])
        assert c_res0["row1_010_per_period"] == py_occ
        for bv in bsel:
            cres = c_tail(bv, rot)
            tail_tests.append({
                "b": bv, "tail_word": list(rot),
                "row1_preperiod": cres["row1_preperiod"],
                "row1_period": cres["row1_period"],
                "row1_010_per_period": cres["row1_010_per_period"],
                "3A": bool(cres["row1_010_per_period"]),
            })

    out = {
        "word": list(w),
        "satisfies_35_gap_law": False,
        "law": "free_1234 (violates gap>=2 and {3,5} gap law)",
        "v_period": v,
        "P": P,
        "mu": mu,
        "lam": lam,
        "row1_cycle_bits": "".join(map(str, cyc_row1[mu:])),
        "row1_010_per_cycle": cnt1,
        "all_odd_rows_mask_hex": hex(acc),
        "antidiag_K_check": K_check,
        "antidiag_vs_cyclic_mismatches": mism_anti,
        "antidiag_all_010_K": occ_anti,
        "antidiag_max_010_K": max(occ_anti) if occ_anti else None,
        "actual_prefix_tail_tests": tail_tests,
    }
    Path(HERE / "candidate_112_verification.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
