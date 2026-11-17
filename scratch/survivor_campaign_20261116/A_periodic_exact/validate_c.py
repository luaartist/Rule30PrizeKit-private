import ctypes, json, time
from pathlib import Path
from cyc import driver_from_word

lib = ctypes.CDLL(str(Path(__file__).with_name("fast_exact.dll")))

lib.analyze_periodic.argtypes = [
    ctypes.c_uint64, ctypes.c_uint64, ctypes.c_int, ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
]
lib.analyze_periodic.restype = ctypes.c_int

lib.compute_tail_row1.argtypes = [
    ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t,
    ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t,
    ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_size_t), ctypes.POINTER(ctypes.c_size_t),
    ctypes.POINTER(ctypes.c_size_t), ctypes.POINTER(ctypes.c_size_t),
]
lib.compute_tail_row1.restype = ctypes.c_int

def c_analyze(word, cap):
    d, P, _ = driver_from_word(word)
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
    if not ok:
        return None
    acc = acc_lo.value | (acc_hi.value << 64)
    return {
        "mu": mu.value,
        "lam": lam.value,
        "cnt1": cnt1.value,
        "first1": None if first1.value == (1 << 64) - 1 else first1.value,
        "acc": acc,
    }

ref = json.loads(Path(__file__).with_name("enum_results_run1_cap3e6.json").read_text())
print("Validating analyze_periodic vs enum_results_run1_cap3e6.json + explore_small.log...")
for r in ref:
    if r["status"] != "DECIDED":
        continue
    t0 = time.time()
    c_res = c_analyze(r["word"], 3_000_000)
    dt = time.time() - t0
    assert c_res is not None
    assert c_res["mu"] == r["transient_mu"], (r["word"], c_res, r)
    assert c_res["lam"] == r["cycle_lam"], (r["word"], c_res, r)
    assert c_res["cnt1"] == r["row1_010_per_cycle"], (r["word"], c_res, r)
    assert c_res["first1"] == r["row1_first_010_in_cycle_K"], (r["word"], c_res, r)
    assert hex(c_res["acc"]) == r["rows_with_010_mask_hex"], (r["word"], c_res, r)
    print(f"  OK {r['word']} P={r['P']} mu={c_res['mu']} lam={c_res['lam']} ({dt:.4f}s)")

# Check [3,5,5,5] P=36 against explore_small.log
t0 = time.time()
c_res = c_analyze([3, 5, 5, 5], 10_000_000)
dt = time.time() - t0
assert c_res["mu"] == 63577 and c_res["lam"] == 1880784 and c_res["cnt1"] == 235918
print(f"  OK [3,5,5,5] P=36 mu={c_res['mu']} lam={c_res['lam']} ({dt:.4f}s)")

# Benchmark 1e9 cap on a cap-exceeded word to measure steps/sec
t0 = time.time()
c_bench = c_analyze([3, 3, 3, 3, 5], 1_000_000_000)
dt = time.time() - t0
print(f"Benchmark [3,3,3,3,5] P=34 cap=1e9 -> res={c_bench} in {dt:.3f}s")

# Validate compute_tail_row1 vs tails_stdout.log
U_str = Path(__file__).resolve().parent.parent.joinpath("data", "u_empty_S20000.txt").read_text().strip()
U_arr = (ctypes.c_uint8 * len(U_str))(*[int(c) for c in U_str])

def c_tail(b, word, cap=10_000_000):
    tail_list = []
    for g in word:
        tail_list += [0] * (g - 1) + [1]
    t_arr = (ctypes.c_uint8 * len(tail_list))(*tail_list)
    mu = ctypes.c_uint64()
    lam = ctypes.c_uint64()
    lp = ctypes.c_size_t()
    pp = ctypes.c_size_t()
    occ = ctypes.c_size_t()
    max_pp = ctypes.c_size_t()
    rc = lib.compute_tail_row1(
        U_arr, b, t_arr, len(tail_list), cap,
        ctypes.byref(mu), ctypes.byref(lam),
        ctypes.byref(lp), ctypes.byref(pp),
        ctypes.byref(occ), ctypes.byref(max_pp),
    )
    assert rc == 1, f"rc={rc}"
    return {
        "tail_mu": mu.value, "tail_lam": lam.value,
        "row1_preperiod": lp.value, "row1_period": pp.value,
        "row1_010_per_period": occ.value, "max_col_period": max_pp.value,
    }

print("Validating compute_tail_row1 vs tails.log...")
for line in Path(__file__).with_name("tails.log").read_text(encoding="utf-8").splitlines():
    if not line.startswith("{"):
        continue
    rec = json.loads(line)
    if rec["b"] in (146, 3001) or rec["tail_word"] == [3, 3, 3, 5]:
        t0 = time.time()
        cres = c_tail(rec["b"], rec["tail_word"])
        dt = time.time() - t0
        for k in ("tail_mu", "tail_lam", "row1_preperiod", "row1_period", "row1_010_per_period", "max_col_period"):
            assert cres[k] == rec[k], (rec, cres, k)
        print(f"  OK b={rec['b']} w={rec['tail_word']} pre={cres['row1_preperiod']} per={cres['row1_period']} occ={cres['row1_010_per_period']} ({dt:.3f}s)")
