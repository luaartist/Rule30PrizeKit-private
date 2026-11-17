"""Complete actual-prefix + periodic-tail table up to L <= 16 using fast_exact.dll.

Preserves all 61 already-computed entries from tails.log without re-running them,
and computes the remaining 47 entries (L=14 and L=16 rotations across b in
[146, 151, 154, 302, 999, 3001]) using the validated C engine.
"""
import ctypes
import json
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from enum_periodic import necklaces_by_L

HERE = Path(__file__).resolve().parent
U_STR = HERE.parent.joinpath("data", "u_empty_S20000.txt").read_text(encoding="utf-8").strip()
U_BYTES = bytes(int(c) for c in U_STR)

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

U_BUF = (ctypes.c_uint8 * len(U_BYTES)).from_buffer_copy(U_BYTES)


def run_one(b, w, cap=10_000_000):
    t0 = time.time()
    tail_list = []
    for g in w:
        tail_list += [0] * (g - 1) + [1]
    t_arr = (ctypes.c_uint8 * len(tail_list))(*tail_list)
    mu = ctypes.c_uint64()
    lam = ctypes.c_uint64()
    lp = ctypes.c_size_t()
    pp = ctypes.c_size_t()
    occ = ctypes.c_size_t()
    max_pp = ctypes.c_size_t()
    rc = lib.compute_tail_row1(
        U_BUF, b, t_arr, len(tail_list), cap,
        ctypes.byref(mu), ctypes.byref(lam),
        ctypes.byref(lp), ctypes.byref(pp),
        ctypes.byref(occ), ctypes.byref(max_pp),
    )
    dt = round(time.time() - t0, 3)
    rec = {"b": b, "tail_word": list(w), "L": sum(w)}
    if rc == 0:
        rec["status"] = "CAP_EXCEEDED"
    elif rc != 1:
        rec["status"] = f"ERROR_{rc}"
    else:
        rec.update({
            "status": "DECIDED",
            "T0": 2 * (b + 1),
            "tail_mu": mu.value,
            "tail_lam": lam.value,
            "row1_preperiod": lp.value,
            "row1_period": pp.value,
            "row1_010_per_period": occ.value,
            "3A": bool(occ.value),
            "max_col_period": max_pp.value,
        })
    rec["sec"] = dt
    return rec


def main():
    blacks = [i for i, c in enumerate(U_STR) if c == '1' and i >= 146]
    bsel = [blacks[0], blacks[1], blacks[2]] + [min(blacks, key=lambda x: abs(x - y)) for y in (300, 1000, 3000)]
    assert bsel == [146, 151, 154, 302, 999, 3001], bsel

    existing = {}
    for line in (HERE / "tails.log").read_text(encoding="utf-8").splitlines():
        if line.startswith("{"):
            rec = json.loads(line)
            if rec.get("status") == "DECIDED":
                existing[(rec["b"], tuple(rec["tail_word"]))] = rec

    tails = []
    for L in range(3, 17):
        for nk in necklaces_by_L(L):
            rots = sorted({nk[i:] + nk[:i] for i in range(len(nk))})
            tails += rots

    tasks = []
    ordered_keys = []
    for w in tails:
        for b in bsel:
            key = (b, tuple(w))
            ordered_keys.append(key)
            if key not in existing:
                tasks.append(key)

    log_f = open(HERE / "tails_L16_complete.log", "w", encoding="utf-8")
    def say(msg):
        print(msg, flush=True)
        log_f.write(msg + "\n")
        log_f.flush()

    say(f"Total target entries: {len(ordered_keys)}; reused from tails.log: {len(existing)}; remaining: {len(tasks)}")
    t_start = time.time()
    computed = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(run_one, b, w): (b, w) for (b, w) in tasks}
        for fut in as_completed(futs):
            rec = fut.result()
            key = (rec["b"], tuple(rec["tail_word"]))
            computed[key] = rec
            say(json.dumps(rec))

    all_records = []
    for key in ordered_keys:
        if key in existing:
            rec = dict(existing[key])
            rec.setdefault("source", "tails.log")
            all_records.append(rec)
        else:
            rec = dict(computed[key])
            rec["source"] = "fast_exact.dll"
            all_records.append(rec)

    out_path = HERE / "tails_results_L16.json"
    out_path.write_text(json.dumps(all_records, indent=1), encoding="utf-8")
    decided = [r for r in all_records if r.get("status") == "DECIDED"]
    ok_3a = [r for r in decided if r.get("3A")]
    fail_3a = [r for r in decided if not r.get("3A")]
    say(f"=== COMPLETE in {time.time() - t_start:.1f}s: total={len(all_records)}, decided={len(decided)}, 3A_true={len(ok_3a)}, 3A_false={len(fail_3a)}")
    if fail_3a:
        say(f"COUNTEREXAMPLES FOUND: {fail_3a}")
    log_f.close()


if __name__ == "__main__":
    main()
