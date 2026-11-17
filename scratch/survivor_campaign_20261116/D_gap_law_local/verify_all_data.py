"""Verify BFS sizes for w=1..20 across t0=293,301,311, independently re-verify w=15 counterexamples,
and record actual window states t=290..450."""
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
assert "".join(map(str, v)) == ref[: len(v)]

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

def bfs_gap(w, t0, cap=500_000):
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
                return {
                    "w": w, "t0": t0, "closed": False, "explored": len(parent),
                    "inflow_len": len(path), "inflow": "".join(map(str, path)),
                }
            if nn not in parent:
                parent[nn] = (node, x)
                if len(parent) > cap:
                    return {"w": w, "t0": t0, "closed": None, "explored": len(parent)}
                dq.append(nn)
    raw_sz = len({(st, par) for (st, par, _) in parent})
    return {"w": w, "t0": t0, "closed": True, "closed_size": len(parent), "raw_size": raw_sz, "nodes": parent}

# Re-verify a violation inflow independently by explicit cell-by-cell Rule 30 grid
def verify_inflow_violation(w, t0, inflow_str):
    # Initialize cols 0..w at t=t0 from actual simulation
    cols = [(rows[t0] >> p) & 1 for p in range(0, w + 1)]
    # Collect emitted v values starting from s_cur = (t0 - 1)//2
    # Wait: track last black s starting from actual sb <= (t0-1)//2
    s_cur = (t0 - 1) // 2
    sb = max(s for s in range(146, s_cur + 1) if v[s])
    emitted = []
    for step_idx, ch in enumerate(inflow_str):
        t = t0 + step_idx
        x = int(ch)
        assert cols[0] == (1 if t % 2 == 0 else 0)
        ext = cols + [x]
        nxt = [1 if (t + 1) % 2 == 0 else 0]
        for p in range(1, w + 1):
            nxt.append(ext[p - 1] ^ (ext[p] | ext[p + 1]))
        cols = nxt
        if (t + 1) % 2 == 1:
            s_new = (t + 1 - 1) // 2
            b = cols[1]
            emitted.append((s_new, b, s_new - sb))
            if b == 1:
                if (s_new - sb) not in (3, 5):
                    return {"verified_violation": True, "at_step": step_idx, "t_new": t + 1,
                            "s_new": s_new, "b": b, "dist_from_last_black": s_new - sb,
                            "reason": f"black at distance {s_new - sb} not in {{3,5}}"}
                sb = s_new
            else:
                if (s_new - sb) >= 5:
                    return {"verified_violation": True, "at_step": step_idx, "t_new": t + 1,
                            "s_new": s_new, "b": b, "dist_from_last_black": s_new - sb,
                            "reason": f"white at distance {s_new - sb} >= 5 forces next gap >= 6"}
    return {"verified_violation": False}

summary_w = []
for w in range(1, 21):
    row_res = {"w": w}
    for t0 in (293, 301, 311):
        t_start = time.time()
        r = bfs_gap(w, t0)
        sec = round(time.time() - t_start, 3)
        if "nodes" in r:
            del r["nodes"]
        r["sec"] = sec
        if not r["closed"]:
            ver = verify_inflow_violation(w, t0, r["inflow"])
            assert ver["verified_violation"], f"Failed verify for w={w}, t0={t0}"
            r["verified"] = ver
        row_res[f"t0_{t0}"] = r
    summary_w.append(row_res)
    def fmt(d):
        return str(d["closed_size"]) if d["closed"] else f"FAIL({d['inflow_len']})"
    print(f"w={w:2d}: t293={fmt(row_res['t0_293'])} t301={fmt(row_res['t0_301'])} t311={fmt(row_res['t0_311'])}", flush=True)

# Check actual trajectory containment in t0=293 (1727) and t0=311 (1570)
r293 = bfs_gap(16, 293)["nodes"]
r311 = bfs_gap(16, 311)["nodes"]
for t in range(293, T_SIM):
    nd = (actual_state(t, 16), t % 2, counter_at(t))
    assert nd in r293, f"t={t} not in r293"
    if t >= 311:
        assert nd in r311, f"t={t} not in r311"
print("Verified: actual trajectory t=293..3999 in 1727-state trap, t=311..3999 in 1570-state trap!")

# Record actual window states for t=290..450
actual_windows = []
for t in range(290, 451):
    bits = "".join(str((rows[t] >> p) & 1) for p in range(1, 17))
    actual_windows.append({
        "t": t,
        "even": (t % 2 == 0),
        "s": (t - 1) // 2 if t % 2 == 1 else None,
        "v_s": ((rows[t] >> 1) & 1) if t % 2 == 1 else None,
        "w16_bits_1_to_16": bits,
        "w16_int": actual_state(t, 16),
        "c": counter_at(t) if t >= 293 else None,
    })

json.dump(summary_w, open("bfs_summary_w1_20.json", "w"), indent=2)
json.dump(actual_windows, open("actual_windows_t290_450.json", "w"), indent=2)
print("Saved bfs_summary_w1_20.json and actual_windows_t290_450.json")
