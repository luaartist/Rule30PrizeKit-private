"""Analyze the W=16 closed trap structure, uniqueness of c given (st, par), and why W=16 closes."""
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

def get_trap(w, t0):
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

for t0 in (293, 301, 311):
    nodes = get_trap(16, t0)
    by_raw = defaultdict(set)
    for st, par, c in nodes:
        by_raw[(st, par)].add(c)
    multi = {k: sorted(cs) for k, cs in by_raw.items() if len(cs) > 1}
    print(f"t0={t0}: total={len(nodes)}, unique_raw={len(by_raw)}, multi_c_raw_count={len(multi)}")
    # Check bit patterns across columns 1..16 (for par=0 and par=1)
    for par in (0, 1):
        sts = [st for st, p in by_raw if p == par]
        # check 2-col or 3-col patterns at right edge (cols 14,15,16, or 1..16)
        pair15_16 = sorted({((st >> 14) & 1, (st >> 15) & 1) for st in sts})
        triple14_16 = sorted({((st >> 13) & 1, (st >> 14) & 1, (st >> 15) & 1) for st in sts})
        # check if any column j is determined by cols < j, or if OR saturation blocks inflow at some col!
        print(f"  par={par}: n_raw={len(sts)}, (c15,c16)={pair15_16}, (c14,c15,c16)={triple14_16}")

# Check why col 17 inflow gets blocked at W=16!
# Specifically, for each (st, par) in t0=293 trap, does x=0 vs x=1 lead to the SAME next state (st', par') or only differ in col 16, etc.?
nodes293 = get_trap(16, 293)
raw293 = {(st, par) for st, par, _ in nodes293}
same_succ = sum(1 for (st, par) in raw293 if step(st, par, 0, 16) == step(st, par, 1, 16))
print(f"t0=293 raw states where x=0 and x=1 give IDENTICAL col 1..16 next step: {same_succ}/{len(raw293)}")

# For each state in raw293, check max Hamming distance / which columns can differ between two trajectories!
# Even better: check which columns of actual state at t=293..320 look like ether or wall!
print("\nActual states t=290..320 cols 0..20:")
for t in range(290, 321):
    bits = "".join(str((rows[t] >> p) & 1) for p in range(0, 21))
    print(f"t={t:3d} (s={(t-1)//2 if t%2==1 else '-':>3}): {bits[:1]} | {bits[1:17]} | {bits[17:]}")

# Also check if any subset of 1727 states from t0=293 collapses when we use an invariant that ONLY tracks:
# What is the smallest subset of {0,1}^16 x {0,1} x {0..4} closed under both x=0,1 that contains start(293)?
# Wait: BFS FROM start(293) IS THE UNIQUE SMALLEST forward-closed set containing start(293)!
# Wait: what about MINIMIZING the automaton (or using fewer columns)? No, w=15 failed!
# Wait: what about using w=15 + ONE condition on col 16, or a non-contiguous prefix?
# Let's check which columns in 1..16 are constant or paired when col 16 is white/black!
print("\nCheck (c16 == 1) vs (c15 == 1) in raw293:")
for par in (0, 1):
    sts = [st for st, p in raw293 if p == par]
    or15_16 = sorted({((st >> 14) & 1) | ((st >> 15) & 1) for st in sts})
    print(f"  par={par}: (c15 | c16) values = {or15_16}")

# Check at how many steps from t0=293 a difference at col 17 can propagate to col 1 without violating gap law?
# Wait: in raw293, what is the maximum number of consecutive steps where x=0 and x=1 produce different states?
# Let's check for each col p in 1..16 whether col p at t+1 ever depends on x at t=t0!
# Well, col 16 depends on x iff col 16 == 0 and col 15 == 0? No!
# rule(c15, c16, x) = c15 xor (c16 or x). So col 16 depends on x iff c16 == 0!
# Let's check the max depth inward from col 16 that x=0 vs x=1 can EVER differ inside raw293!
diff_cols = defaultdict(int)
for st, par in raw293:
    s0 = step(st, par, 0, 16)
    s1 = step(st, par, 1, 16)
    d = s0 ^ s1
    diff_cols[d] += 1
print("XOR of step(0) and step(1) across raw293:", {bin(k): v for k, v in diff_cols.items()})
# Check 2-step divergence!
#Wait: for any state, track set of possible states after k steps under two inflows; check max XOR mask!
# Actually track which bits can differ in the reachable set of (st_a, st_b, par) starting from st_a == st_b!
pair_seen = {(st, st, par) for st, par in raw293}
dq = deque(pair_seen)
max_mask = 0
while dq:
    sa, sb, par = dq.popleft()
    max_mask |= (sa ^ sb)
    npar = 1 - par
    for xa in (0, 1):
        na = step(sa, par, xa, 16)
        for xb in (0, 1):
            nb = step(sb, par, xb, 16)
            # wait: that mixes ANY two trajectories from same start!
            st_pair = (na, nb, npar)
            if st_pair not in pair_seen:
                pair_seen.add(st_pair)
                dq.append(st_pair)
print(f"Pair-divergence reachable pairs: {len(pair_seen)}, all bits that can EVER differ from a common ancestor in raw293: 0b{max_mask:016b}")
for col in range(1, 17):
    if not (max_mask & (1 << (col - 1))):
        print(f"  Column {col} NEVER diverges from any common ancestor at t >= 293!")
