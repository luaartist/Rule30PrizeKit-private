"""Save compact JSON summaries for W=16 invariants (T0=293, T0=311) and weak-law BFS at t0=293."""
import json
from collections import deque

T_SIM = 400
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

def dump_inv(t0, out_name):
    start = (actual_state(t0, 16), t0 % 2, counter_at(t0))
    seen = {start}
    dq = deque([start])
    while dq:
        st, par, c = dq.popleft()
        npar = 1 - par
        for x in (0, 1):
            ns = step(st, par, x, 16)
            nc = (0 if (ns & 1) else c + 1) if npar == 1 else c
            nn = (ns, npar, nc)
            if nn not in seen:
                seen.add(nn)
                dq.append(nn)
    encoded = [f"{par}:{c}:{st:016b}" for (st, par, c) in sorted(seen, key=lambda z: (z[1], z[2], z[0]))]
    json.dump({"w": 16, "t0": t0, "size": len(seen), "format": "par:c:col16..col1_msb_to_lsb", "states": encoded},
              open(out_name, "w"), indent=1)
    print(f"Saved {out_name}: {len(seen)} states")

dump_inv(293, "invariant_W16_T293_1727.json")
dump_inv(311, "invariant_W16_T311_1570.json")

# Weak law BFS at t0=293 for w=1..6
weak_res = []
for w in range(1, 7):
    start = (actual_state(293, w), 293 % 2, 1 if v[146] else 0)
    seen = {start}
    dq = deque([start])
    bad = False
    while dq:
        st, par, last_b = dq.popleft()
        npar = 1 - par
        for x in (0, 1):
            ns = step(st, par, x, w)
            nb = last_b
            if npar == 1:
                b = ns & 1
                if b and last_b:
                    bad = True
                nb = b
            nn = (ns, npar, nb)
            if nn not in seen:
                seen.add(nn)
                dq.append(nn)
    weak_res.append({"w": w, "t0": 293, "law": "weak", "violation": bad, "closed_size": len(seen)})
json.dump(weak_res, open("bfs_weak_t293_w1-6.json", "w"), indent=2)
print("Weak t0=293:", weak_res)
