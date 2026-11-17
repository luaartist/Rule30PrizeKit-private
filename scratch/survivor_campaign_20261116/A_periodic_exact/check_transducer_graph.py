"""Exact cycle decomposition and multi-step BFS closure of the 4*pp transducer graph next_col(per)
for [2], [4], [3], [5], [3,5], [3,3,5], [3,5,5].
Compares {2}, {4} (which have 010-avoiding cycles reachable by prefixes)
against {3,5} tails.
"""
import json
import time
from collections import deque
from pathlib import Path
from cyc import driver_from_word, brent, make_step

HERE = Path(__file__).resolve().parent


def tail_cycle_row(word, row_t=0):
    d, P, _ = driver_from_word(word)
    mu, lam = brent(d, P, 500_000)
    step = make_step(P)
    a, b = 0, d
    for _ in range(mu):
        a, b = step(a, b)
    per = []
    for _ in range(lam):
        per.append((a >> row_t) & 1)
        a, b = step(a, b)
    return per


def canon_rot(bits):
    # Minimal lexicographic rotation of tuple(bits)
    n = len(bits)
    s = tuple(bits)
    best = s
    for i in range(1, n):
        r = s[i:] + s[:i]
        if r < best:
            best = r
    return best


def analyze_graph(per, keep_bits=False):
    pp = len(per)
    n = 4 * pp
    nxt = [0] * n
    out_bit = [0] * n
    for ph in range(pp):
        p1 = (ph + 1) % pp
        pbit = per[ph]
        for a in (0, 1):
            for b in (0, 1):
                c = pbit ^ (b | a)
                v = (ph << 2) | (a << 1) | b
                nxt[v] = (p1 << 2) | (b << 1) | c
                out_bit[v] = a

    state = [0] * n
    cycles = []
    for start in range(n):
        if state[start] != 0:
            continue
        path = []
        pos = {}
        cur = start
        while state[cur] == 0:
            state[cur] = 1
            pos[cur] = len(path)
            path.append(cur)
            cur = nxt[cur]
        if state[cur] == 1:
            idx = pos[cur]
            cyc_nodes = path[idx:]
            bits = [out_bit[v] for v in cyc_nodes]
            L = len(bits)
            min_p = L
            for d in range(1, L + 1):
                if L % d == 0 and bits == bits[:d] * (L // d):
                    min_p = d
                    break
            mbits = bits[:min_p]
            occ = sum(1 for i in range(min_p) if mbits[i] == 0 and mbits[(i + 1) % min_p] == 1 and mbits[(i + 2) % min_p] == 0)
            rec = {
                "raw_len": L,
                "min_period": min_p,
                "occ_010": occ,
                "avoids_010": (occ == 0),
                "min_bits_preview": "".join(map(str, mbits[:40])),
            }
            if keep_bits:
                rec["min_bits"] = tuple(mbits)
            cycles.append(rec)
        for v in path:
            state[v] = 2
    return {"in_period": pp, "graph_vertices": n, "num_cycles": len(cycles), "cycles": cycles}


def bfs_closure(word, row_t=0, max_nodes=200, max_pp=5000):
    root_per = tail_cycle_row(word, row_t=row_t)
    # Minimal period of root
    L = len(root_per)
    mp = L
    for d in range(1, L + 1):
        if L % d == 0 and root_per == root_per[:d] * (L // d):
            mp = d
            break
    root_c = canon_rot(root_per[:mp])
    seen = {root_c: 0}
    q = deque([root_c])
    nodes = []
    while q and len(nodes) < max_nodes:
        cur = q.popleft()
        depth = seen[cur]
        occ_cur = sum(1 for i in range(len(cur)) if cur[i] == 0 and cur[(i + 1) % len(cur)] == 1 and cur[(i + 2) % len(cur)] == 0)
        nodes.append({"depth": depth, "min_period": len(cur), "occ_010": occ_cur, "avoids_010": (occ_cur == 0)})
        if len(cur) > max_pp:
            continue
        g = analyze_graph(list(cur), keep_bits=True)
        for c in g["cycles"]:
            cb = canon_rot(c["min_bits"])
            if cb not in seen:
                seen[cb] = depth + 1
                q.append(cb)
    avoiders = [n for n in nodes if n["avoids_010"]]
    return {
        "word": list(word),
        "start_row": row_t,
        "root_min_period": len(root_c),
        "closed_exhaustively": (len(q) == 0),
        "total_attractors_reached": len(nodes),
        "avoiding_attractors_count": len(avoiders),
        "avoiding_attractors": avoiders[:20],
        "attractor_periods_sample": sorted({(n["min_period"], n["occ_010"]) for n in nodes})[:30],
    }


def main():
    t0 = time.time()
    words = [(2,), (4,), (3,), (5,), (3, 5), (3, 3, 5), (3, 5, 5)]
    one_step = []
    for w in words:
        per = tail_cycle_row(w, row_t=0)
        g = analyze_graph(per, keep_bits=False)
        rec = {
            "word": list(w),
            "in_period": g["in_period"],
            "graph_vertices": g["graph_vertices"],
            "num_cycles": g["num_cycles"],
            "any_cycle_avoids_010": any(c["avoids_010"] for c in g["cycles"]),
            "cycles": g["cycles"],
        }
        one_step.append(rec)
        cyc_summary = [(c["raw_len"], c["min_period"], c["occ_010"]) for c in g["cycles"]]
        print(f"[1-step] word={str(list(w)):10s} pp={g['in_period']:5d} cycles={len(cyc_summary):2d} avoid010={rec['any_cycle_avoids_010']} -> {cyc_summary}", flush=True)

    closures = []
    for w in [(2,), (4,), (3,), (5,), (3, 5)]:
        res = bfs_closure(w, row_t=0, max_nodes=100, max_pp=2000)
        closures.append(res)
        print(f"[BFS] word={str(list(w)):8s} closed={res['closed_exhaustively']} nodes={res['total_attractors_reached']} avoid010_cnt={res['avoiding_attractors_count']} periods={res['attractor_periods_sample']}", flush=True)

    out = {"one_step": one_step, "bfs_closures": closures, "sec": round(time.time() - t0, 2)}
    (HERE / "transducer_graph_results.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Done in {out['sec']}s")


if __name__ == "__main__":
    main()
