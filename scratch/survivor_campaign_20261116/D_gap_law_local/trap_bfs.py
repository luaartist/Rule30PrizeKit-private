"""Approach D: time-direction finite trap search.
Window = columns 1..w, column 0 = altCol(t) = (t even), column w+1 = arbitrary inflow bit each step.
Product with gap-law automaton on output v(s) = col1 at time 2s+1.
"""
import sys, json, time
from collections import deque

T_SIM = 6000
row = 1; rows = [row]
for t in range(T_SIM):
    nxt = (row << 1) ^ (row | (row >> 1)); nxt &= ~1
    if (t + 1) % 2 == 0: nxt |= 1
    row = nxt; rows.append(row)
v = [(rows[2*s+1] >> 1) & 1 for s in range(T_SIM//2)]
ref = open('../data/u_empty_S20000.txt').read().strip()
assert ''.join(map(str, v)) == ref[:len(v)], 'mismatch with ground truth'

def actual_state(t, w):
    return (rows[t] >> 1) & ((1 << w) - 1)

def counter_at(t):
    # c = s_cur - s_lastblack, where s_cur = last emitted s (largest s with 2s+1 <= t)
    s_cur = (t - 1) // 2
    sb = max(s for s in range(146, s_cur + 1) if v[s])
    return s_cur - sb

def step(state, t, x, w):
    full = (1 if t % 2 == 0 else 0) | (state << 1) | (x << (w + 1))
    nxt = (full << 1) ^ (full | (full >> 1))
    return (nxt >> 1) & ((1 << w) - 1)

def bfs(w, t0, law='gap', cap=4_000_000):
    """returns dict. law in {'gap','weak'}. node=(state, t%2, c)."""
    start = (actual_state(t0, w), t0 % 2, counter_at(t0) if law == 'gap' else (1 if v[(t0-1)//2] else 0))
    parent = {start: None}
    dq = deque([start])
    while dq:
        node = dq.popleft()
        st, par, c = node
        for x in (0, 1):
            ns = step(st, par, x, w)  # t%2 suffices for altCol
            npar = 1 - par
            nc = c; bad = False
            if npar == 1:  # emitted v at new odd time
                b = ns & 1
                if law == 'gap':
                    d = c + 1
                    if b:
                        if d not in (3, 5): bad = True
                        nc = 0
                    else:
                        if d >= 5: bad = True
                        nc = d
                else:
                    if b and c == 1: bad = True
                    nc = b
            nn = (ns, npar, nc)
            if bad:
                path = [x]; cur = node
                while parent[cur] is not None:
                    pnode, px = parent[cur]; path.append(px); cur = pnode
                path.reverse()
                return {'w': w, 't0': t0, 'law': law, 'violation': True, 'explored': len(parent), 'inflow': path}
            if nn not in parent:
                parent[nn] = (node, x)
                if len(parent) > cap:
                    return {'w': w, 't0': t0, 'law': law, 'violation': None, 'explored': len(parent), 'capped': True}
                dq.append(nn)
    return {'w': w, 't0': t0, 'law': law, 'violation': False, 'closed_size': len(parent)}

if __name__ == '__main__':
    law = sys.argv[1]; t0 = int(sys.argv[2]); ws = [int(a) for a in sys.argv[3:]]
    res = []
    for w in ws:
        a = time.time(); r = bfs(w, t0, law); r['sec'] = round(time.time() - a, 2)
        if 'inflow' in r: r['inflow_len'] = len(r['inflow']); r['inflow'] = ''.join(map(str, r['inflow']))
        print(json.dumps(r), flush=True); res.append(r)
    json.dump(res, open(f'bfs_{law}_t{t0}_w{ws[0]}-{ws[-1]}.json', 'w'), indent=1)
