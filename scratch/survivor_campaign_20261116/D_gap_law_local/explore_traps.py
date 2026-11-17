"""Explore window states, invariants, and minimality across w and t0 for u empty."""
import json
import time
from collections import deque

T_SIM = 4000
row = 1
rows = [row]
for t in range(T_SIM):
    nxt = (row << 1) ^ (row | (row >> 1))
    nxt &= ~1
    if (t + 1) % 2 == 0:
        nxt |= 1
    row = nxt
    rows.append(row)

v = [(rows[2 * s + 1] >> 1) & 1 for s in range(T_SIM // 2)]
ref = open("../data/u_empty_S20000.txt").read().strip()
assert "".join(map(str, v)) == ref[: len(v)], "ground truth mismatch"


def actual_state(t, w):
    return (rows[t] >> 1) & ((1 << w) - 1)


def step(state, par, x, w):
    full = (1 if par == 0 else 0) | (state << 1) | (x << (w + 1))
    nxt = (full << 1) ^ (full | (full >> 1))
    return (nxt >> 1) & ((1 << w) - 1)


def counter_at(t):
    s_cur = (t - 1) // 2
    sb = max(s for s in range(146, s_cur + 1) if v[s])
    return s_cur - sb


def bfs_raw(w, t0, cap=500_000):
    """BFS on (state, par) with NO gap automaton."""
    start = (actual_state(t0, w), t0 % 2)
    seen = {start}
    dq = deque([start])
    while dq:
        st, par = dq.popleft()
        npar = 1 - par
        for x in (0, 1):
            nn = (step(st, par, x, w), npar)
            if nn not in seen:
                seen.add(nn)
                if len(seen) > cap:
                    return None
                dq.append(nn)
    return seen


def bfs_gap(w, t0, cap=500_000):
    """BFS on (state, par, c) with {3,5} gap automaton."""
    assert t0 >= 293
    start = (actual_state(t0, w), t0 % 2, counter_at(t0))
    parent = {start: None}
    dq = deque([start])
    while dq:
        node = dq.popleft()
        st, par, c = node
        npar = 1 - par
        for x in (0, 1):
            ns = step(st, par, x, w)
            nc = c
            bad = False
            if npar == 1:
                b = ns & 1
                d = c + 1
                if b:
                    if d not in (3, 5):
                        bad = True
                    nc = 0
                else:
                    if d >= 5:
                        bad = True
                    nc = d
            nn = (ns, npar, nc)
            if bad:
                path = [x]
                cur = node
                while parent[cur] is not None:
                    pnode, px = parent[cur]
                    path.append(px)
                    cur = pnode
                path.reverse()
                return {"closed": False, "explored": len(parent), "inflow": "".join(map(str, path))}
            if nn not in parent:
                parent[nn] = (node, x)
                if len(parent) > cap:
                    return {"closed": None, "explored": len(parent)}
                dq.append(nn)
    return {"closed": True, "size": len(parent), "nodes": set(parent.keys())}


# 1. Check raw (st, par) reachable sizes for w=1..18 at t0=293 and t0=301
raw_stats = []
for w in range(1, 19):
    r293 = bfs_raw(w, 293)
    r301 = bfs_raw(w, 301)
    g293 = bfs_gap(w, 293)
    g301 = bfs_gap(w, 301)
    # Check if raw states are closed under step (they always are!) and check unique (st, par) in gap set
    entry = {
        "w": w,
        "raw_t293": len(r293) if r293 is not None else None,
        "raw_t301": len(r301) if r301 is not None else None,
        "gap_t293_closed": g293["closed"],
        "gap_t293_size": g293.get("size", g293.get("explored")),
        "gap_t301_closed": g301["closed"],
        "gap_t301_size": g301.get("size", g301.get("explored")),
    }
    if g293["closed"]:
        entry["gap_t293_proj_raw_size"] = len({(st, par) for (st, par, _) in g293["nodes"]})
    if g301["closed"]:
        entry["gap_t301_proj_raw_size"] = len({(st, par) for (st, par, _) in g301["nodes"]})
    raw_stats.append(entry)
    print(entry, flush=True)

# 2. For w=16, scan t0 in range(293, 600) to find smallest closed gap trap size
t0_scan = []
min_size = 10**9
min_t0 = None
for t0 in range(293, 601):
    # Note: counter_at(t0) is valid for any t0 >= 293 (even or odd)
    # Wait: at even t0 = 2s, s_cur = s-1 (last emitted odd time was 2(s-1)+1 = 2s-1).
    g = bfs_gap(16, t0)
    if g["closed"]:
        sz = g["size"]
        proj = len({(st, par) for (st, par, _) in g["nodes"]})
        t0_scan.append({"t0": t0, "size": sz, "proj_raw_size": proj})
        if sz < min_size:
            min_size = sz
            min_t0 = t0
    else:
        t0_scan.append({"t0": t0, "closed": False, "explored": g.get("explored")})

print(f"W=16 min closed size across t0 in [293, 600]: {min_size} at t0={min_t0}")

# 3. Also check what happens at t0=293..1500 every 2 steps or check actual states visited
actual_w16_states = {(actual_state(t, 16), t % 2, counter_at(t)) for t in range(293, T_SIM)}
print("Actual distinct (st, par, c) states for t in [293, 4000):", len(actual_w16_states))
actual_w16_raw = {(actual_state(t, 16), t % 2) for t in range(293, T_SIM)}
print("Actual distinct (st, par) states for t in [293, 4000):", len(actual_w16_raw))

# 4. Inspect column behavior in the closed W=16 trap from t0=293
g293 = bfs_gap(16, 293)
nodes293 = g293["nodes"]
# Check which columns are constant or constrained in par=0 vs par=1, and analyze terminal SCC!
adj = {}
for n in nodes293:
    st, par, c = n
    npar = 1 - par
    succs = []
    for x in (0, 1):
        ns = step(st, par, x, 16)
        nc = c
        if npar == 1:
            b = ns & 1
            nc = 0 if b else c + 1
        succs.append((ns, npar, nc))
    adj[n] = succs

# Tarjan/Kosaraju SCC to find sink SCC (closed attractor!)
visited = set()
order = []
def dfs1(start):
    stack = [(start, 0)]
    while stack:
        u, idx = stack[-1]
        if idx == 0:
            if u in visited:
                stack.pop()
                continue
            visited.add(u)
        if idx < len(adj[u]):
            stack[-1] = (u, idx + 1)
            nxt = adj[u][idx]
            if nxt not in visited:
                stack.append((nxt, 0))
        else:
            order.append(u)
            stack.pop()

for n in nodes293:
    if n not in visited:
        dfs1(n)

radj = {n: [] for n in nodes293}
for u, vs in adj.items():
    for nxt in vs:
        radj[nxt].append(u)

comp = {}
comps = []
for u in reversed(order):
    if u in comp:
        continue
    cid = len(comps)
    cset = []
    stack = [u]
    comp[u] = cid
    while stack:
        cur = stack.pop()
        cset.append(cur)
        for p in radj[cur]:
            if p not in comp:
                comp[p] = cid
                stack.append(p)
    comps.append(cset)

sink_sccs = []
for cid, cset in enumerate(comps):
    is_sink = all(comp[nxt] == cid for u in cset for nxt in adj[u])
    if is_sink:
        sink_sccs.append((cid, len(cset)))

print("Total SCCs in W=16 t0=293 graph:", len(comps), "Sink SCCs:", sink_sccs)
# Check when actual trajectory enters the sink SCC!
if len(sink_sccs) == 1:
    sink_cid = sink_sccs[0][0]
    sink_set = set(comps[sink_cid])
    first_in_sink = next((t for t in range(293, T_SIM) if (actual_state(t, 16), t % 2, counter_at(t)) in sink_set), None)
    print("Actual trajectory enters unique sink SCC at t =", first_in_sink)
    # Check if every node reaches sink_set
    # Check fixed bits in sink_set by parity
    for par in (0, 1):
        sub = [st for (st, p, c) in sink_set if p == par]
        fixed = {}
        for col in range(1, 17):
            vals = {(st >> (col - 1)) & 1 for st in sub}
            if len(vals) == 1:
                fixed[col] = next(iter(vals))
        print(f"Sink SCC par={par} ({len(sub)} raw states) fixed columns:", fixed)

# Also check if there is a bit-projection / minimal set of columns within 1..16 that is NOT 1..16?
# Check if actual trajectory at t0=293 has fixed bits, etc.
for par in (0, 1):
    sub = [st for (st, p, c) in nodes293 if p == par]
    fixed = {}
    for col in range(1, 17):
        vals = {(st >> (col - 1)) & 1 for st in sub}
        if len(vals) == 1:
            fixed[col] = next(iter(vals))
    print(f"t0=293 full trap par={par} fixed columns:", fixed)

out = {
    "raw_vs_gap_w1_18": raw_stats,
    "w16_t0_scan_293_600": t0_scan,
    "w16_min_size": min_size,
    "w16_min_t0": min_t0,
    "w16_t293_sink_sccs": sink_sccs,
    "w16_actual_t293_4000_gap_states": len(actual_w16_states),
    "w16_actual_t293_4000_raw_states": len(actual_w16_raw),
}
json.dump(out, open("explore_traps.json", "w"), indent=2)
print("Saved explore_traps.json")
