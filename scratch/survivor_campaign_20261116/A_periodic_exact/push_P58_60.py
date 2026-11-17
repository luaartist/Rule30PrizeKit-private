"""Push the 9 remaining unresolved words in L=29..30 (P=58..60) to CAP=2e11."""
import json
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from run_enum_deep import run_word

HERE = Path(__file__).resolve().parent


def main():
    out_path = HERE / "enum_results_deep.json"
    log_path = HERE / "enum_deep_push58_60.log"
    rows = json.loads(out_path.read_text(encoding="utf-8"))
    results = {tuple(r["word"]): dict(r) for r in rows}

    cap = 200_000_000_000
    pending = [
        tuple(r["word"]) for r in rows
        if r["L"] in (29, 30) and r["status"] != "DECIDED" and r.get("cap", 0) < cap
    ]
    log_f = open(log_path, "a", encoding="utf-8")
    def say(msg):
        print(msg, flush=True)
        log_f.write(msg + "\n")
        log_f.flush()

    say(f"=== push_P58_60 running {len(pending)} words at cap={cap} ===")
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=len(pending) or 1) as ex:
        futs = {ex.submit(run_word, w, cap): w for w in pending}
        for fut in as_completed(futs):
            rec = fut.result()
            results[tuple(rec["word"])] = rec
            say(json.dumps(rec))
            if rec["status"] == "DECIDED" and not rec["all_phases_3A"]:
                say(f"!!! COUNTEREXAMPLE CANDIDATE FOUND: {rec}")
            ordered = sorted(results.values(), key=lambda r: (r["L"], r["blocks"], r["word"]))
            out_path.write_text(json.dumps(ordered, indent=1), encoding="utf-8")

    decided = [r for r in results.values() if r["status"] == "DECIDED"]
    say(f"=== done in {time.time()-t0:.1f}s: total={len(results)}, decided={len(decided)} ===")
    log_f.close()


if __name__ == "__main__":
    main()
