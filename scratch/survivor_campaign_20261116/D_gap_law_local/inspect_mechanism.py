"""Inspect why W=16 closes (vs W=15), multi-c states, DFA-minimized size, and w=19..20 raw sizes."""
import json
from collections import defaultdict, deque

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

def bfs_gap(w, t0):
    start = (actual_state(t0, w), t0 % 2, counter_at(t0))
    seen = {start}
    dq = deque([start])
    while dq:
        st, par, c = dq.popleft()
        npar = 1 - par
        for x in (0, 1):
            ns = step(st, par, x, w)
            nc = c
            if npar == 1:
                b = ns & 1
                d = c + 1
                if b:
                    assert d in (3, 5)
                    nc = 0
                else:
                    assert d < 5
                    nc = d
            nn = (ns, npar, nc)
            if nn not in seen:
                seen.add(nn)
                dq.append(nn)
    return seen

# Check multi-c states at t0=293 and t0=311
for t0 in (293, 311):
    nodes = bfs_gap(16, t0)
    by_raw = defaultdict(set)
    for st, par, c in nodes:
        by_raw[(st, par)].add(c)
    multi = {k: sorted(cs) for k, cs in by_raw.items() if len(cs) > 1}
    print(f"t0={t0}: {len(multi)} multi-c raw states; distinct c-sets: {sorted({tuple(cs) for cs in multi.values()})}")
    # Check if there exists ANY violation if we replace c by the UNION of possible c's? No, each (st, par, c) has a specific c!
    # Check how many states have c in {0,1,2,3,4}
    c_hist = defaultdict(int)
    for st, par, c in nodes:
        c_hist[c] += 1
    print(f"  c histogram: {dict(sorted(c_hist.items()))}")

# Why does W=15 fail while W=16 closes?
# Compare actual col 16 values in the W=15 counterexample!
# Wait: in bfs_gap_t293_w14-16.json, w=15 violation inflow length was 108!
# Let's check which step of w=15's violation inflow diverges from W=16's reachable set!
nodes16 = bfs_gap(16, 293)
raw16 = {(st, par) for st, par, _ in nodes16}
inflow15 = json.load(open("bfs_gap_t293_w14-16.json"))[1]["inflow"]
print("\nTracing W=15 violation inflow (len", len(inflow15), ") in W=15 vs W=16:")
st15 = actual_state(293, 15)
par = 1
c = counter_at(293)
# In W=15, inflow[i] is col 16! Look at whether that col 16 bit is compatible with W=16 trap!
cur16_possible = {(actual_state(293, 16), 1, c)}
for i, ch in enumerate(inflow15):
    x15 = int(ch)
    npar = 1 - par
    nxt16 = set()
    for (s16, p16, c16) in cur16_possible:
        if ((s16 >> 15) & 1) == x15:  # col 16 matches inflow15!
            for x16 in (0, 1):
                ns16 = step(s16, p16, x16, 16)
                nc16 = (0 if (ns16 & 1) else c16 + 1) if npar == 1 else c16
                nxt16.add((ns16, npar, nc16))
    st15 = step(st15, par, x15, 15)
    par = npar
    if not nxt16:
        print(f"  Step {i} (t={293+i+1}): W=15 inflow bit x15={x15} becomes IMPOSSIBLE inside W=16 trap!")
        break
    cur16_possible = nxt16

# Check DFA minimization of the 1570-state sink SCC (at t0=311) and 1727-state trap (at t0=293)
def minimize_dfa(nodes):
    nodes = sorted(nodes)
    idx = {n: i for i, n in enumerate(nodes)}
    trans = []
    # Partition by (par, output_col1_if_par1, c) initially? Actually if we only observe output b = st & 1 at npar==1,
    # and we want exact transition bisimulation preserving (par, b_out):
    # Wait: just partition by (par, st & 1, c) -> coarsen/refine by transitions on x=0,1!
    part = {}
    init_groups = defaultdict(list)
    for i, (st, par, c) in enumerate(nodes):
        init_groups[(par, st & 1, c)].append(i)
    cls = [0] * len(nodes)
    for gid, mems in enumerate(init_groups.values()):
        for m in mems:
            cls[m] = gid
    for st, par, c in nodes:
        npar = 1 - par
        t_pair = []
        for x in (0, 1):
            ns = step(st, par, x, 16)
            nc = (0 if (ns & 1) else c + 1) if npar == 1 else c
            t_pair.append(idx[(ns, npar, nc)])
        trans.append(tuple(t_pair))
    while True:
        sig_groups = defaultdict(list)
        for i in range(len(nodes)):
            sig = (cls[i], cls[trans[i][0]], cls[trans[i][1]])
            sig_groups[sig].append(i)
        new_cls = [0] * len(nodes)
        for gid, mems in enumerate(sig_groups.values()):
            for m in mems:
                new_cls[m] = gid
        if len(sig_groups) == len(set(cls)):
            break
        cls = new_cls
    return len(sig_groups)

print("Minimized bisimulation classes for t0=293 (1727):", minimize_dfa(bfs_gap(16, 293)))
print("Minimized bisimulation classes for t0=311 (1570):", minimize_dfa(bfs_gap(16, 311)))

# Also check w=19, 20 raw and gap sizes at t0=293 and t0=301
extra_w = []
for w in (19, 20):
    for t0 in (293, 301):
        g = bfs_gap(w, t0)
        raw_sz = len({(st, par) for st, par, _ in g})
        extra_w.append({"w": w, "t0": t0, "gap_size": len(g), "raw_size": raw_sz})
        print(extra_w[-1], flush=True)
json.dump(extra_w, open("extra_w19_20.json", "w"), indent=2)
