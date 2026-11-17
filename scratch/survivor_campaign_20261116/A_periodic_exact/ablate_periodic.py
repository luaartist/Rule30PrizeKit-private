"""Periodic 3A ablation scan across relaxed gap alphabets using fast_exact.dll.

Tests whether relaxing {3,5} to {1,2,3,4}, {2,3,5}, {3,4,5}, or {2,3,4,5} produces
any periodic word avoiding row-1 010 (or missing 010 in any odd row/phase).
"""
import json
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from run_enum_deep import run_word

HERE = Path(__file__).resolve().parent


def necklaces_alphabet(L, alphabet):
    out = []
    def rec(prefix, s):
        if s == L:
            w = tuple(prefix)
            n = len(w)
            rots = [w[i:] + w[:i] for i in range(n)]
            if w == min(rots) and len(set(rots)) == n:
                out.append(w)
            return
        for g in alphabet:
            if s + g <= L:
                prefix.append(g)
                rec(prefix, s + g)
                prefix.pop()
    rec([], 0)
    return out


def scan_family(name, alphabet, lmin, lmax, cap, workers=12):
    words = []
    for L in range(lmin, lmax + 1):
        words.extend(necklaces_alphabet(L, alphabet))
    t0 = time.time()
    decided = 0
    cap_ex = 0
    counterexamples = []
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(run_word, w, cap) for w in words]
        for fut in as_completed(futs):
            rec = fut.result()
            if rec["status"] == "DECIDED":
                decided += 1
                if not rec["all_phases_3A"]:
                    counterexamples.append(rec)
            else:
                cap_ex += 1
    dt = round(time.time() - t0, 2)
    summary = {
        "family": name,
        "alphabet": list(alphabet),
        "L_range": [lmin, lmax],
        "cap": cap,
        "total_words": len(words),
        "decided": decided,
        "cap_exceeded": cap_ex,
        "counterexamples_count": len(counterexamples),
        "counterexamples": counterexamples,
        "sec": dt,
    }
    print(f"[{name}] words={len(words)} decided={decided} cap_ex={cap_ex} counterexamples={len(counterexamples)} ({dt}s)", flush=True)
    for ce in counterexamples[:20]:
        print("  CE:", json.dumps(ce), flush=True)
    return summary


def main():
    families = [
        ("free_1234", (1, 2, 3, 4), 1, 11, 10_000_000),
        ("gaps_ge2_2345", (2, 3, 4, 5), 2, 14, 20_000_000),
        ("gaps_235", (2, 3, 5), 2, 16, 20_000_000),
        ("gaps_345", (3, 4, 5), 3, 17, 20_000_000),
        ("gaps_34", (3, 4), 3, 20, 20_000_000),
        ("gaps_45", (4, 5), 4, 22, 20_000_000),
    ]
    out = [scan_family(*f) for f in families]
    (HERE / "ablate_periodic_results.json").write_text(json.dumps(out, indent=1), encoding="utf-8")


if __name__ == "__main__":
    main()
