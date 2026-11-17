"""Task 1: Deep periodic gap-word enumeration past P=32 using fast_exact.dll.

Uses progressive CAP tiers and parallel worker threads (ctypes releases the GIL)
while preserving all prior results from enum_results_run1_cap3e6.json.
Also checks ..\B_adversarial_game\candidates_for_A.json if present.
"""
import ctypes
import json
import sys
import time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
from cyc import driver_from_word
from enum_periodic import necklaces_by_L

HERE = Path(__file__).resolve().parent
lib = ctypes.CDLL(str(HERE / "fast_exact.dll"))
lib.analyze_periodic.argtypes = [
    ctypes.c_uint64, ctypes.c_uint64, ctypes.c_int, ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
]
lib.analyze_periodic.restype = ctypes.c_int


def run_word(word, cap):
    t0 = time.time()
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
    dt = round(time.time() - t0, 3)
    rec = {"word": list(word), "blocks": len(word), "L": sum(word), "P": P}
    if not ok:
        rec.update({"status": "CAP_EXCEEDED", "cap": cap, "sec": dt})
    else:
        acc = acc_lo.value | (acc_hi.value << 64)
        odd_missing = [t for t in range(1, P, 2) if not ((acc >> t) & 1)]
        f1 = None if first1.value == (1 << 64) - 1 else first1.value
        rec.update({
            "status": "DECIDED",
            "transient_mu": mu.value,
            "cycle_lam": lam.value,
            "row1_010_per_cycle": cnt1.value,
            "row1_first_010_in_cycle_K": f1,
            "odd_rows_without_010_in_cycle": odd_missing,
            "all_phases_3A": (len(odd_missing) == 0),
            "rows_with_010_mask_hex": hex(acc),
            "cap_used": cap,
            "sec": dt,
        })
    return rec


def load_b_candidates():
    cand_path = HERE.parent / "B_adversarial_game" / "candidates_for_A.json"
    if not cand_path.exists():
        return []
    try:
        data = json.loads(cand_path.read_text(encoding="utf-8"))
        words = []
        if isinstance(data, list):
            for item in data:
                if isinstance(item, list):
                    words.append(tuple(item))
                elif isinstance(item, dict) and "word" in item:
                    words.append(tuple(item["word"]))
        elif isinstance(data, dict) and "words" in data:
            for item in data["words"]:
                words.append(tuple(item))
        return words
    except Exception as e:
        print(f"WARN reading candidates_for_A.json: {e}", flush=True)
        return []


def main():
    max_workers = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    total_budget = float(sys.argv[2]) if len(sys.argv) > 2 else 1150.0
    lmin = int(sys.argv[3]) if len(sys.argv) > 3 else 17
    lmax = int(sys.argv[4]) if len(sys.argv) > 4 else 40

    log_path = HERE / "enum_deep.log"
    out_path = HERE / "enum_results_deep.json"

    results = {}
    prev = json.loads((HERE / "enum_results_run1_cap3e6.json").read_text(encoding="utf-8"))
    for r in prev:
        if r.get("status") == "DECIDED":
            results[tuple(r["word"])] = dict(r)

    if out_path.exists():
        for r in json.loads(out_path.read_text(encoding="utf-8")):
            k = tuple(r["word"])
            if r.get("status") == "DECIDED" or k not in results:
                results[k] = dict(r)

    words_all = []
    for L in range(lmin, lmax + 1):
        words_all.extend(necklaces_by_L(L))

    b_words = load_b_candidates()
    for bw in b_words:
        if bw not in words_all and sum(bw) <= 64:
            words_all.append(bw)

    log_f = open(log_path, "a", encoding="utf-8")
    def say(msg):
        print(msg, flush=True)
        log_f.write(msg + "\n")
        log_f.flush()

    say(f"=== run_enum_deep workers={max_workers} budget={total_budget}s L={lmin}..{lmax} total_words={len(words_all)} b_cands={len(b_words)} ===")

    def save():
        ordered = sorted(results.values(), key=lambda r: (r["L"], r["blocks"], r["word"]))
        out_path.write_text(json.dumps(ordered, indent=1), encoding="utf-8")

    t_start = time.time()
    tiers = [
        ("tier1_P80_2e8", lambda w: 2 * sum(w) <= 80, 200_000_000),
        ("tier2_P64_2e9", lambda w: 2 * sum(w) <= 64, 2_000_000_000),
        ("tier3_P48_2e10", lambda w: 2 * sum(w) <= 48, 20_000_000_000),
        ("tier4_P64_1e10", lambda w: 2 * sum(w) <= 64, 10_000_000_000),
        ("tier5_P48_1e11", lambda w: 2 * sum(w) <= 48, 100_000_000_000),
        ("tier6_P48_3e11", lambda w: 2 * sum(w) <= 48, 300_000_000_000),
    ]

    for name, pred, cap in tiers:
        if time.time() - t_start > total_budget:
            say(f"Budget reached before {name}")
            break
        pending = [
            w for w in words_all
            if pred(w) and (w not in results or (results[w]["status"] != "DECIDED" and results[w].get("cap", 0) < cap))
        ]
        if not pending:
            say(f"[{name}] nothing pending")
            continue
        say(f"[{name}] running {len(pending)} words at cap={cap} (elapsed={time.time()-t_start:.1f}s)")
        it = iter(pending)
        with ThreadPoolExecutor(max_workers=max_workers) as ex:
            active = set()
            while len(active) < max_workers:
                if time.time() - t_start > total_budget:
                    break
                try:
                    w = next(it)
                except StopIteration:
                    break
                active.add(ex.submit(run_word, w, cap))
            while active:
                done, active = wait(active, return_when=FIRST_COMPLETED)
                for fut in done:
                    rec = fut.result()
                    w = tuple(rec["word"])
                    results[w] = rec
                    say(json.dumps(rec))
                    if rec["status"] == "DECIDED" and not rec["all_phases_3A"]:
                        say(f"!!! COUNTEREXAMPLE CANDIDATE FOUND: {rec}")
                    save()
                while len(active) < max_workers and time.time() - t_start <= total_budget:
                    try:
                        w = next(it)
                    except StopIteration:
                        break
                    active.add(ex.submit(run_word, w, cap))

    save()
    decided = [r for r in results.values() if r["status"] == "DECIDED"]
    cap_ex = [r for r in results.values() if r["status"] != "DECIDED"]
    say(f"=== done in {time.time() - t_start:.1f}s: total={len(results)}, decided={len(decided)}, unresolved={len(cap_ex)} ===")
    log_f.close()


if __name__ == "__main__":
    main()
