#!/usr/bin/env python3
"""
res_forest.py -- reservoir computer x grok_400_trees, coupled loosely and on purpose.

The reservoir's pole is 33/40 (Rule30FadedMemoryReservoir.lean: 8250/10000). It is a contracting
linear memory, so its state carries a faded trace of past input. The forest is an injective-but-blind
partition (measured earlier). Neither is a bridge. The question here is not "is the bridge rigorous" --
it is WHAT BLEEDS: does the composite carry structure that neither part shows alone.

Modes are deliberately inexact: random fixed W, random projection into the forest's 100 features,
optional feedback of the readout into the reservoir. Nothing is tuned to succeed.
"""

import importlib.util, math, random, statistics
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = HERE.parent / "throw_the_forest_20261105_v1" / "grok_400_trees.py"
spec = importlib.util.spec_from_file_location("g", str(MODEL))
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
TREES = [getattr(mod, f"randomforest_tree{i}") for i in range(200)] + \
        [getattr(mod, f"extratrees_tree{i}") for i in range(200)]

T, W, D = 400, 200, 64
rows, cur = [], [0]*(2*W+1); cur[W] = 1
for _ in range(T+1):
    rows.append(list(cur)); nxt = [0]*(2*W+1)
    for x in range(2*W+1):
        l = cur[x-1] if x else 0; c = cur[x]; r = cur[x+1] if x+1 < 2*W+1 else 0
        nxt[x] = l ^ (1 if (c or r) else 0)
    cur = nxt
centre = [rows[t][W] for t in range(T+1)]

# ---- faded-memory reservoir: s_{t+1} = p*W@s_t + b*u_t , spectral radius ~ p ----------
p = 33/40
random.seed(30)
Wm = [[0.0]*D for _ in range(D)]
for i in range(D):
    for _ in range(3):                      # sparse
        Wm[i][random.randrange(D)] = random.gauss(0, 1)
# scale so spectral radius ~ p  (power iteration)
v = [1.0]*D
for _ in range(200):
    w = [sum(Wm[i][j]*v[j] for j in range(D)) for i in range(D)]
    n = math.sqrt(sum(x*x for x in w)) or 1.0
    v = [x/n for x in w]
rho = math.sqrt(sum(x*x for x in v)) and math.sqrt(sum(x*x for x in [sum(Wm[i][j]*v[j] for j in range(D)) for i in range(D)]))
sc = p/max(rho, 1e-9)
Wm = [[x*sc for x in row] for row in Wm]
B = [random.gauss(0, 1) for _ in range(D)]
PROJ = [[random.gauss(0, 1) for _ in range(D)] for _ in range(100)]

def run(feedback=0.0, u_of=None):
    """u_of(t) -> scalar input. feedback mixes previous readout into the input."""
    s = [0.0]*D; states = []; reads = []
    prev = 0.0
    for t in range(T+1):
        base = u_of(t) if u_of else float(centre[t])
        u = base + feedback*prev
        nxt = [sum(Wm[i][j]*s[j] for j in range(D)) + B[i]*u for i in range(D)]
        s = nxt
        states.append(list(s))
        f = [sum(PROJ[k][j]*s[j] for j in range(D)) for k in range(100)]
        m = sum(tr(f) for tr in TREES)/len(TREES)
        reads.append(m); prev = m
    return states, reads

def per(seq, cap=80):
    n = len(seq)
    for pp in range(1, cap+1):
        if all(seq[t] == seq[t+pp] for t in range(n-pp)): return pp
    return None

def auc(sc, lab):
    P = [s for s, l in zip(sc, lab) if l]; N = [s for s, l in zip(sc, lab) if not l]
    if not P or not N: return None
    w = sum(1 for a in P for b in N if a > b) + .5*sum(1 for a in P for b in N if a == b)
    return w/(len(P)*len(N))

def corr(a, b):
    ma, mb = statistics.mean(a), statistics.mean(b)
    num = sum((x-ma)*(y-mb) for x, y in zip(a, b))
    da = math.sqrt(sum((x-ma)**2 for x in a)); db = math.sqrt(sum((y-mb)**2 for y in b))
    return num/(da*db) if da and db else 0.0

lab = [centre[i]==0 and centre[i+1]==1 and centre[i+2]==0 if i+2 < T+1 else False for i in range(T+1)]
key = lambda v: tuple(round(x, 9) for x in v)

print(f"rows={T+1}  reservoir dim={D}  pole={p}  spectral radius target*p  centretriples={sum(lab)}")
print()
for fb in (0.0, 0.15, 0.4, 0.8):
    st, rd = run(feedback=fb)
    nstate = len(set(key(s) for s in st))
    nread = len(set(round(x, 9) for x in rd))
    print(f"feedback={fb:<5}  distinct reservoir STATES={nstate}/{len(st)}   distinct reads={nread}")
    print(f"                 read period={per([round(x,9) for x in rd])}   "
          f"corr(read,centre)={corr(rd, [float(c) for c in centre]):+.4f}   "
          f"AUC(read,010)={auc(rd, lab)}")
    print(f"                 state period(cap 40)={per([key(s) for s in st], 40)}")

print()
print("=== does the reservoir state alone carry the 010 predicate? ===")
st, rd = run(feedback=0.0)
# 1-nearest-neighbour discrimination on reservoir state (crude, inexact on purpose)
import random as _r
idx = list(range(T+1)); _r.seed(7); _r.shuffle(idx)
tr, te = idx[:250], idx[250:]
def dist(a, b): return sum((x-y)**2 for x, y in zip(a, b))
pred = []
for t in te:
    j = min(tr, key=lambda i: dist(st[i], st[t]))
    pred.append(lab[j])
tp = sum(1 for t, q in zip(te, pred) if lab[t] and q)
fp = sum(1 for t, q in zip(te, pred) if (not lab[t]) and q)
fn = sum(1 for t, q in zip(te, pred) if lab[t] and not q)
prec = tp/(tp+fp) if tp+fp else 0.0; rec = tp/(tp+fn) if tp+fn else 0.0
print(f"1-NN on reservoir state: precision={prec:.3f} recall={rec:.3f} "
      f"(base rate {sum(lab)/len(lab):.3f}, test n={len(te)})")