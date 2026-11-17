"""History-based trap BFS (node = [altCol t] + hist5 + window16) and Lean certificate generator."""
import json, sys
from collections import deque, Counter
W = int(sys.argv[1]) if len(sys.argv) > 1 else 16
T0 = int(sys.argv[2]) if len(sys.argv) > 2 else 301

T_SIM = 2000
row = 1; rows = [row]
for t in range(T_SIM):
    nxt = (row << 1) ^ (row | (row >> 1)); nxt &= ~1
    if (t + 1) % 2 == 0: nxt |= 1
    row = nxt; rows.append(row)
v = [(rows[2*s+1] >> 1) & 1 for s in range(T_SIM//2)]
ref = open('../data/u_empty_S20000.txt').read().strip()
assert ''.join(map(str, v)) == ref[:len(v)]

def col(t, p): return bool((rows[t] >> p) & 1)
def node_at(t):
    s = (t - 1) // 2
    return tuple([t % 2 == 0] + [bool(v[s - 4 + i]) for i in range(5)] + [col(t, p) for p in range(1, W + 1)])

def rule(a, b, c): return a != (b or c)
def step_tail(l): return [rule(l[i], l[i+1], l[i+2]) for i in range(len(l) - 2)]
def viol6(a, b, c, d, e, f): return a and not ((not b) and (not c) and (d or ((not e) and f)))
def succ(n, x):
    e, h, w = n[0], list(n[1:6]), list(n[6:])
    w2 = step_tail([e] + w + [x])
    if e:
        bad = viol6(*h, w2[0])
        return tuple([not e] + h[1:] + [w2[0]] + w2), bad
    return tuple([not e] + h + w2), False

# sanity: succ matches the actual dynamics
for t in range(T0, T0 + 1500):
    nn, bad = succ(node_at(t), col(t, W + 1))
    assert nn == node_at(t + 1) and not bad, t

start = node_at(T0)
seen = {start}; dq = deque([start]); violation = None
while dq:
    n = dq.popleft()
    for x in (False, True):
        m, bad = succ(n, x)
        if bad: violation = (n, x); break
        if m not in seen: seen.add(m); dq.append(m)
    if violation: break
print('W', W, 'T0', T0, 'closed' if not violation else 'VIOLATION', 'size', len(seen))
if violation: sys.exit(0)

def enc(bits): return sum(1 << i for i, b in enumerate(bits) if b)
K1, M2 = 6, 64
table = {}
for n in seen:
    k1 = enc(n[:K1]); k2 = enc(n[K1:]) % M2
    table.setdefault(k1, {}).setdefault(k2, []).append(n)
print('level1 keys', len(table), 'max bucket', max(len(b) for d in table.values() for b in d.values()))
# visited actual nodes
actual = {node_at(t) for t in range(T0, T0 + 1500)}
print('actual distinct nodes in 1500 steps', len(actual), 'subset', actual <= seen)

def lb(b): return 'true' if b else 'false'
def ll(n): return '[' + ','.join('1' if b else '0' for b in n) + ']'
lines = []
lines.append('def trapTable : List (List (List (List Bool))) := [')
l1 = []
for k1 in range(1 << K1):
    d = table.get(k1, {})
    if not d: l1.append('  []'); continue
    maxk2 = max(d)
    l2 = []
    for k2 in range(maxk2 + 1):
        l2.append('[' + ','.join('b' + ll(n) for n in sorted(d.get(k2, []))) + ']')
    l1.append('  [' + ',\n   '.join(l2) + ']')
lines.append(',\n'.join(l1))
lines.append(']')
open(f'trap_table_W{W}_T{T0}.lean.txt', 'w').write('\n'.join(lines))
json.dump({'W': W, 'T0': T0, 'size': len(seen), 'start': ll(start),
           'nodes': sorted(''.join('1' if b else '0' for b in n) for n in seen)},
          open(f'trap_nodes_W{W}_T{T0}.json', 'w'))

