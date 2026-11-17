"""DP sweep strictly for primitive necklaces with 11 or 12 blocks (L=33..60)."""
import json, time
from concurrent.futures import ProcessPoolExecutor, as_completed
import run_dp_enum as dp

if __name__ == "__main__":
    cap_dp = 50_000_000
    ht_bits = 17
    workers = 8
    tasks = []
    for L in range(33, 61):
        for w in dp.necklaces_by_L(L):
            if len(w) in (11, 12):
                tasks.append((w, cap_dp, 1_000_000))

    log = open("sweep_blocks11_12_cap5e7.log", "w", encoding="utf-8")
    def say(s):
        print(s, flush=True)
        log.write(s + "\n")
        log.flush()

    say(f"=== DP sweep blocks in {{11,12}} pending={len(tasks)} cap_dp={cap_dp} workers={workers}")
    t0 = time.time()
    results = []
    with ProcessPoolExecutor(max_workers=workers, initializer=dp._worker_init, initargs=(cap_dp, ht_bits)) as ex:
        futs = [ex.submit(dp._task_wrapper, t) for t in tasks]
        for fut in as_completed(futs):
            rec = fut.result()
            results.append(rec)
            if rec["status"] == "DECIDED":
                say("DECIDED: " + json.dumps(rec))
    results.sort(key=lambda r: (r["L"], r["word"]))
    with open("sweep_blocks11_12_cap5e7.json", "w", encoding="utf-8") as f:
        json.dump(results, f, indent=1)
    dec = sum(1 for r in results if r["status"] == "DECIDED")
    ce = sum(1 for r in results if r["status"] != "DECIDED")
    say(f"=== done total={len(results)} decided={dec} unresolved={ce} wall={round(time.time() - t0, 2)}s")
