"""Push unresolved words in P=52..64 (and P=66..72) deeper after run_enum_deep."""
import json
import time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
from run_enum_deep import run_word, load_b_candidates
from enum_periodic import necklaces_by_L

HERE = Path(__file__).resolve().parent


def main():
    out_path = HERE / "enum_results_deep.json"
    log_path = HERE / "enum_deep_push.log"
    results = {}
    for r in json.loads(out_path.read_text(encoding="utf-8")):
        results[tuple(r["word"])] = dict(r)

    words_all = []
    for L in range(3, 41):
        words_all.extend(necklaces_by_L(L))
    for bw in load_b_candidates():
        if bw not in words_all and sum(bw) <= 64:
            words_all.append(bw)

    log_f = open(log_path, "a", encoding="utf-8")
    def say(msg):
        print(msg, flush=True)
        log_f.write(msg + "\n")
        log_f.flush()

    def save():
        ordered = sorted(results.values(), key=lambda r: (r["L"], r["blocks"], r["word"]))
        out_path.write_text(json.dumps(ordered, indent=1), encoding="utf-8")

    t_start = time.time()
    budget = 900.0  # 15 minutes
    max_workers = 12

    tiers = [
        ("push_P56_1e11", lambda w: 2 * sum(w) <= 56, 100_000_000_000),
        ("push_P64_3e10", lambda w: 2 * sum(w) <= 64, 30_000_000_000),
        ("push_P72_1e9", lambda w: 66 <= 2 * sum(w) <= 72, 1_000_000_000),
        ("push_P56_2.5e11", lambda w: 2 * sum(w) <= 56, 250_000_000_000),
    ]

    for name, pred, cap in tiers:
        if time.time() - t_start > budget:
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
            while len(active) < max_workers and time.time() - t_start <= budget:
                try:
                    active.add(ex.submit(run_word, next(it), cap))
                except StopIteration:
                    break
            while active:
                done, active = wait(active, return_when=FIRST_COMPLETED)
                for fut in done:
                    rec = fut.result()
                    results[tuple(rec["word"])] = rec
                    say(json.dumps(rec))
                    if rec["status"] == "DECIDED" and not rec["all_phases_3A"]:
                        say(f"!!! COUNTEREXAMPLE CANDIDATE FOUND: {rec}")
                    save()
                while len(active) < max_workers and time.time() - t_start <= budget:
                    try:
                        active.add(ex.submit(run_word, next(it), cap))
                    except StopIteration:
                        break

    save()
    decided = [r for r in results.values() if r["status"] == "DECIDED"]
    say(f"=== push done in {time.time()-t_start:.1f}s: total={len(results)}, decided={len(decided)} ===")
    log_f.close()


if __name__ == "__main__":
    main()
