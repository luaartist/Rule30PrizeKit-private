"""Full multi-shift transducer BFS closure for periodic tails using O(n) Booth's algorithm
and string-periodicity reduction:
Tests {3,5} tails: [3], [5], [3,5], [3,5,5], [3,3,5], and 1-step checks on larger L,
plus contrast tails [2], [4], [3,4], [4,5].
If the BFS closure from ALL P cyclic shifts of a periodic tail is finite and every
attractor cycle contains 010, then EVERY driver ending in that periodic tail (with ANY
arbitrary finite prefix of ANY length T0) satisfies 3A!
"""
import json
import time
from collections import deque
from pathlib import Path
from cyc import driver_from_word, brent, make_step

HERE = Path(__file__).resolve().parent


def minimal_period_str(s: str) -> str:
    n = len(s)
    if n == 0:
        return s
    p = (s + s).find(s, 1)
    if 0 < p < n and n % p == 0:
        return s[:p]
    return s


def booth_min_rot(s: str) -> str:
    n = len(s)
    if n <= 1:
        return s
    ss = s + s
    f = [-1] * (2 * n)
    k = 0
    for j in range(1, 2 * n):
        sj = ss[j]
        i = f[j - k - 1]
        while i != -1 and sj != ss[k + i + 1]:
            if sj < ss[k + i + 1]:
                k = j - i - 1
            i = f[i]
        if sj != ss[k + i + 1]:
            if sj < ss[k]:
                k = j
            f[j - k] = -1
        else:
            f[j - k] = i + 1
    return ss[k:k + n]


def count_010_cyc(s: str) -> int:
    n = len(s)
    t = s + s[:2]
    occ = 0
    for i in range(n):
        if t[i] == "0" and t[i + 1] == "1" and t[i + 2] == "0":
            occ += 1
    return occ


def analyze_graph_fast(per_str: str):
    pp = len(per_str)
    per = [1 if ch == "1" else 0 for ch in per_str]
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
            s = "".join("1" if out_bit[v] else "0" for v in cyc_nodes)
            ms = minimal_period_str(s)
            cycles.append(booth_min_rot(ms))
        for v in path:
            state[v] = 2
    return cycles


def all_root_cycles(word):
    d0, P, _ = driver_from_word(word)
    roots = set()
    step = make_step(P)
    for sh in range(P):
        d_sh = 0
        for j in range(P):
            b = (d0 >> ((j + sh) % P)) & 1
            d_sh |= b << j
        mu, lam = brent(d_sh, P, 2_000_000)
        a, b = 0, d_sh
        for _ in range(mu):
            a, b = step(a, b)
        cols = [[] for _ in range(P)]
        for _ in range(lam):
            for t in range(P):
                cols[t].append("1" if ((a >> t) & 1) else "0")
            a, b = step(a, b)
        for t in range(P):
            s = minimal_period_str("".join(cols[t]))
            roots.add(booth_min_rot(s))
    return P, roots


def bfs_from_all_shifts(word, max_nodes=250, max_pp=20000):
    P, roots = all_root_cycles(word)
    seen = {}
    q = deque()
    for cr in sorted(roots):
        seen[cr] = 0
        q.append(cr)
    nodes = []
    skipped_large = 0
    while q and len(nodes) < max_nodes:
        cur = q.popleft()
        depth = seen[cur]
        occ_cur = count_010_cyc(cur)
        nodes.append({
            "depth": depth,
            "min_period": len(cur),
            "occ_010": occ_cur,
            "avoids_010": (occ_cur == 0),
        })
        if len(cur) > max_pp:
            skipped_large += 1
            continue
        for cb in analyze_graph_fast(cur):
            if cb not in seen:
                seen[cb] = depth + 1
                q.append(cb)
    avoiders = [n for n in nodes if n["avoids_010"]]
    closed = (len(q) == 0 and skipped_large == 0)
    return {
        "word": list(word),
        "P": P,
        "distinct_root_cycles": len(roots),
        "closed_exhaustively": closed,
        "queue_remaining": len(q),
        "skipped_large": skipped_large,
        "total_attractors_reached": len(nodes),
        "avoiding_attractors_count": len(avoiders),
        "min_010_per_cycle": min(n["occ_010"] for n in nodes),
        "attractor_summary": sorted({(n["min_period"], n["occ_010"]) for n in nodes}),
    }


def main():
    # Validate Booth vs naive on small strings
    for s in ["0", "10", "110010", "0101011", "0010110010111"]:
        naive = min(s[i:] + s[:i] for i in range(len(s)))
        assert booth_min_rot(s) == naive, (s, booth_min_rot(s), naive)

    t0 = time.time()
    out = []
    for w, max_n, max_p in [
        ((3,), 100, 20000),
        ((5,), 100, 20000),
        ((3, 5), 250, 20000),
        ((3, 5, 5), 100, 20000),
        ((3, 3, 5), 60, 20000),
        ((2,), 60, 2000),
        ((4,), 60, 2000),
        ((3, 4), 100, 5000),
        ((4, 5), 100, 5000),
    ]:
        res = bfs_from_all_shifts(w, max_nodes=max_n, max_pp=max_p)
        out.append(res)
        print(
            f"word={str(res['word']):10s} P={res['P']:2d} roots={res['distinct_root_cycles']:2d} "
            f"closed={str(res['closed_exhaustively']):5s} total={res['total_attractors_reached']:3d} "
            f"avoid010={res['avoiding_attractors_count']:2d} min_occ={res['min_010_per_cycle']:4d} "
            f"summary={res['attractor_summary'][:12]}",
            flush=True,
        )
    (HERE / "transducer_closure_results.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Done in {round(time.time()-t0, 2)}s")


if __name__ == "__main__":
    main()
