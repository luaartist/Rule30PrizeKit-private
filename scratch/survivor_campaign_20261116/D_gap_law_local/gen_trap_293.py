"""Generate and cross-verify the w=16, t0=293 closed trap (1,727 states) for Lean kernel verification."""
import json
from collections import deque

# 1. Exact simulation of drv altCol empty from t=0..350 using arbitrary-precision ints
T_SIM = 400
row = 1
rows = [row]
for t in range(T_SIM):
    nxt = ((row << 1) ^ (row | (row >> 1))) & ~1
    if (t + 1) % 2 == 0:
        nxt |= 1
    row = nxt
    rows.append(row)

v = [(rows[2 * s + 1] >> 1) & 1 for s in range(T_SIM // 2)]
ref = open('../data/u_empty_S20000.txt').read().strip()
assert ''.join(map(str, v)) == ref[:len(v)], "ground truth mismatch"

# Verify t0 = 293 (s = 146)
T0 = 293
assert T0 == 2 * 146 + 1
assert v[146] == 1
m0 = (rows[T0] >> 1) & 0xFFFF
par0 = (T0 % 2 == 0)  # altCol(293) = False
c0 = 0
print(f"T0={T0}, rowNat(293) bit length={rows[T0].bit_length()}, m0={m0} (0x{m0:04x}), par0={par0}, c0={c0}")

def step16(e: bool, x: bool, m: int) -> int:
    a = 1 if e else 0
    z = 1 if x else 0
    return (((m << 1) | a) ^ (m | (m >> 1) | (z << 15))) & 0xFFFF

# Verify step16 matches actual rows
for t in range(T0, T0 + 100):
    m = (rows[t] >> 1) & 0xFFFF
    e = (t % 2 == 0)
    x = bool((rows[t] >> 17) & 1)
    m_next = (rows[t + 1] >> 1) & 0xFFFF
    assert step16(e, x, m) == m_next, f"step16 mismatch at t={t}"

# 2. BFS closure from (m0, par0, c0)
start = (m0, par0, c0)
seen = {start}
dq = deque([start])
trans = {}

while dq:
    st = dq.popleft()
    m, e, c = st
    nxt_pair = []
    for x in (False, True):
        ns = step16(e, x, m)
        ne = not e
        if e:
            b = (ns & 1) == 1
            d = c + 1
            if b:
                assert d in (3, 5), f"Bad gap d={d} at {st}, x={x}"
                nc = 0
            else:
                assert d < 5, f"Bad gap d>=5 at {st}, x={x}"
                nc = d
        else:
            nc = c
        nn = (ns, ne, nc)
        nxt_pair.append(nn)
        if nn not in seen:
            seen.add(nn)
            dq.append(nn)
    trans[st] = tuple(nxt_pair)

nodes = sorted(seen, key=lambda s: (0 if s == start else 1, s))
assert nodes[0] == start
idx_of = {s: i for i, s in enumerate(nodes)}
N = len(nodes)
print(f"Closed trap size N = {N} (start at idx 0)")
assert N == 1727

# Verify all transitions satisfy the exact Lean check predicate
for i, st in enumerate(nodes):
    m, e, c = st
    assert m < 65536 and c < 5
    for x_bit, x in enumerate((False, True)):
        j = idx_of[trans[st][x_bit]]
        jm, je, jc = nodes[j]
        assert jm == step16(e, x, m)
        assert je == (not e)
        if not e:
            assert jc == c
        else:
            b = (jm & 1) == 1
            if b:
                assert (c in (2, 4)) and jc == 0
            else:
                assert c < 4 and jc == c + 1

# Pack into Nat tables (little-endian base-2 chunks)
def pack(vals, bits):
    acc = 0
    for i, val in enumerate(vals):
        assert 0 <= val < (1 << bits)
        acc |= (val << (i * bits))
    return acc

masks_list = [s[0] for s in nodes]
pars_list = [1 if s[1] else 0 for s in nodes]
cs_list = [s[2] for s in nodes]
next0_list = [idx_of[trans[s][0]] for s in nodes]
next1_list = [idx_of[trans[s][1]] for s in nodes]

data = {
    'W': 16,
    'T0': T0,
    'N': N,
    'start_m0': m0,
    'start_par0': par0,
    'start_c0': c0,
    'nodes': [{'idx': i, 'mask': s[0], 'par': s[1], 'c': s[2],
               'next0': next0_list[i], 'next1': next1_list[i]} for i, s in enumerate(nodes)],
    'masksP_hex': hex(pack(masks_list, 16)),
    'parsP_hex': hex(pack(pars_list, 1)),
    'csP_hex': hex(pack(cs_list, 3)),
    'next0P_hex': hex(pack(next0_list, 11)),
    'next1P_hex': hex(pack(next1_list, 11)),
}
with open('trap_nodes_W16_T293.json', 'w') as f:
    json.dump(data, f, indent=1)
print("Wrote trap_nodes_W16_T293.json successfully.")
