"""Quick scan of periodic {2, 3} gap words (L=17..24, P=34..48) using fast_exact.dll."""
import json
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from run_enum_deep import run_word
from ablate_periodic import necklaces_alphabet

HERE = Path(__file__).resolve().parent


def main():
    words = []
    for L in range(17, 25):
        words.extend(necklaces_alphabet(L, (2, 3)))
    t0 = time.time()
    cap = 50_000_000
    decided = 0
    cap_ex = 0
    ces = []
    with ThreadPoolExecutor(max_workers=12) as ex:
        futs = [ex.submit(run_word, w, cap) for w in words]
        for fut in as_completed(futs):
            rec = fut.result()
            if rec["status"] == "DECIDED":
                decided += 1
                if not rec["all_phases_3A"]:
                    ces.append(rec)
            else:
                cap_ex += 1
    dt = round(time.time() - t0, 2)
    out = {
        "family": "gaps_23",
        "L_range": [17, 24],
        "cap": cap,
        "total": len(words),
        "decided": decided,
        "cap_exceeded": cap_ex,
        "counterexamples": ces,
        "sec": dt,
    }
    (HERE / "gaps23_L17_24_results.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"[gaps_23 L=17..24] words={len(words)} decided={decided} cap_ex={cap_ex} CEs={len(ces)} ({dt}s)", flush=True)
    for ce in ces[:10]:
        print("  CE:", json.dumps(ce), flush=True)


if __name__ == "__main__":
    main()
