#!/usr/bin/env python3
"""Massive-parallel survivor sweep on Modal.

Each remote call handles a (Delta, n-chunk) and returns the deepest surviving
stage (<= SMAX) for every n via the exact-Lean-predicate SAT encoding in
survivor_sat.py. Results are also persisted per chunk to a Volume.

Run (from this dir, PYTHONUTF8=1):
  modal run survivor_modal.py --dmin 5 --dmax 40 --nmax 4096 --smax 24 --chunk 16
"""
import json, os, sys, threading, time
import modal

HERE = os.path.dirname(os.path.abspath(__file__))
app = modal.App("rule30-survivor-sweep")
vol = modal.Volume.from_name("rule30-survivor-results", create_if_missing=True)

image = (
    modal.Image.debian_slim(python_version="3.11")
    .pip_install("python-sat==1.9.dev17")
    .add_local_file(os.path.join(HERE, "survivor_sat.py"), "/root/survivor_sat.py")
)


@app.function(image=image, cpu=2.0, memory=4096, timeout=3600, volumes={"/out": vol},
              max_containers=1000)
def chunk(delta: int, n_lo: int, n_hi: int, smax: int):
    sys.setrecursionlimit(10_000_000)
    threading.stack_size(256 * 1024 * 1024)
    out = {}
    err = []

    def work():
        sys.path.insert(0, "/root")
        from survivor_sat import max_survival
        try:
            for n in range(n_lo, n_hi + 1):
                out[n] = max_survival(delta, n, smax)
        except BaseException as e:  # noqa
            err.append(repr(e))

    t0 = time.time()
    th = threading.Thread(target=work)
    th.start()
    th.join()
    res = dict(delta=delta, n_lo=n_lo, n_hi=n_hi, smax=smax, per_n=out,
               error=err[0] if err else None, secs=round(time.time() - t0, 2))
    os.makedirs(f"/out/s{smax}", exist_ok=True)
    with open(f"/out/s{smax}/D{delta}_n{n_lo}-{n_hi}.json", "w") as f:
        json.dump(res, f)
    vol.commit()
    return res


@app.function(image=image, timeout=600)
def selftest():
    sys.path.insert(0, "/root")
    import survivor_sat
    return survivor_sat.selftest()


@app.local_entrypoint()
def main(dmin: int = 5, dmax: int = 40, nmin: int = 2, nmax: int = 4096,
         smax: int = 24, chunk_size: int = 16):
    print("remote selftest:", selftest.remote())
    jobs = []
    for d in range(dmin, dmax + 1):
        lo = nmin
        while lo <= nmax:
            hi = min(lo + chunk_size - 1, nmax)
            jobs.append((d, lo, hi, smax))
            lo = hi + 1
    print(f"{len(jobs)} chunks")
    t0 = time.time()
    per_delta = {}
    errors = []
    for r in chunk.starmap(jobs, order_outputs=False):
        if r["error"]:
            errors.append((r["delta"], r["n_lo"], r["error"]))
        pd = per_delta.setdefault(r["delta"], {})
        pd.update({int(k): v for k, v in r["per_n"].items()})
    summary = {}
    for d in sorted(per_delta):
        row = per_delta[d]
        best = max(row.values()) if row else -1
        arg = sorted([n for n, v in row.items() if v == best])[:8]
        hist = {}
        for v in row.values():
            hist[v] = hist.get(v, 0) + 1
        summary[d] = dict(best=best, argmax_n=arg, hist=dict(sorted(hist.items())))
        print(f"Delta={d:3d} max_stage={best:3d} n_at_max={arg} hist={dict(sorted(hist.items()))}")
    fn = f"modal_sweep_D{dmin}-{dmax}_n{nmin}-{nmax}_S{smax}.json"
    json.dump(dict(summary=summary, per_delta={d: per_delta[d] for d in per_delta},
                   errors=errors, secs=round(time.time() - t0, 1)), open(os.path.join(HERE, fn), "w"))
    print(f"errors: {len(errors)}  wall: {time.time()-t0:.0f}s  -> {fn}")
