#!/usr/bin/env python3
"""
clone_probe.py -- the untried object, plus an instrumented clone of the trees.

  * sound light cone: W = T
  * <=7-tree subset (the greedy-reduced set), reservoir state, LEARNED readout
  * strictly held out: train t in [0,200], test t in [500,800]
  * DEBUG WINDOW: per-row feature sensitivity, i.e. which of the 100 features actually move each
    tree's output at that point. That is the reaction the tree shows us about the probe itself.
"""
import importlib.util, math, random
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = HERE.parent / "throw_the_forest_20261105_v1" / "grok_400_trees.py"
spec = importlib.util.spec_from_file_location("g", str(MODEL))
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
TREES = [getattr(mod, f"randomforest_tree{i}") for i in range(200)] + \
        [getattr(mod, f"extratrees_tree{i}") for i in range(200)]

T = 802; W = T
rows, cur = [], [0]*(2*W+1); cur[W] = 1
for _ in range(T+1):
    rows.append(list(cur)); nxt = [0]*(2*W+1)
    for x in range(2*W+1):
        l = cur[x-1] if x else 0; c = cur[x]; r = cur[x+1] if x+1 < 2*W+1 else 0
        nxt[x] = l ^ (1 if (c or r) else 0)
    cur = nxt
centre = [rows[t][W] for t in range(T+1)]
feats = lambda t: [float(rows[t][W-49+k]) for k in range(100)]
lab = lambda t: bool(centre[t] == 0 and centre[t+1] == 1 and centre[t+2] == 0)
TRAIN = list(range(0, 201)); TEST = list(range(500, 801))

# ---- reservoir (pole 33/40) ------------------------------------------------
D = 64; p = 33/40; random.seed(30)
Wm = [[0.0]*D for _ in range(D)]
for i in range(D):
    for _ in range(3): Wm[i][random.randrange(D)] = random.gauss(0, 1)
v = [1.0]*D
for _ in range(200):
    w = [sum(Wm[i][j]*v[j] for j in range(D)) for i in range(D)]
    n = math.sqrt(sum(x*x for x in w)) or 1.0; v = [x/n for x in w]
rho = math.sqrt(sum(sum(Wm[i][j]*v[j] for j in range(D))**2 for i in range(D)))
Wm = [[x*p/max(rho,1e-9) for x in row] for row in Wm]
Bv = [random.gauss(0,1) for _ in range(D)]
s = [0.0]*D; res = {}
for t in range(T+1):
    s = [sum(Wm[i][j]*s[j] for j in range(D)) + Bv[i]*float(centre[t]) for i in range(D)]
    if t in res or t <= T: res[t] = list(s)

# ---- debug window: which features move each tree ---------------------------
def sensitivity(tree, f, eps=0.5):
    base = tree(f); out = []
    for k in range(100):
        g = list(f); g[k] += eps if g[k] < 0.5 else -eps
        if abs(tree(g) - base) > 1e-12: out.append(k)
    return out

print("=== DEBUG WINDOW: feature sensitivity for 3 trees on 3 rows ===")
for j in (194, 138, 0):
    for t in (5, 60, 120):
        ss = sensitivity(TREES[j], feats(t))
        print(f"  tree{j:3d} row{t:3d}: {len(ss):3d}/100 features move it   first={ss[:8]}")
print()

def auc(sc, ts):
    P = [sc[t] for t in ts if lab(t)]; N = [sc[t] for t in ts if not lab(t)]
    if not P or not N: return None
    w = sum(1 for a in P for b in N if a > b) + .5*sum(1 for a in P for b in N if a == b)
    return w/(len(P)*len(N))

def logistic(X, y, iters=4000, lr=0.05):
    n, d = len(X), len(X[0]); w = [0.0]*d; b = 0.0
    for _ in range(iters):
        gw = [0.0]*d; gb = 0.0
        for i in range(n):
            z = b + sum(w[j]*X[i][j] for j in range(d))
            q = 1/(1+math.exp(-max(-30, min(30, z))))
            e = q - (1.0 if y[i] else 0.0)
            for j in range(d): gw[j] += e*X[i][j]
            gb += e
        w = [w[j] - lr*gw[j]/n for j in range(d)]; b -= lr*gb/n
    return lambda x: b + sum(w[j]*x[j] for j in range(d))

seven = [194, 138, 0, 12, 55, 201, 300]
def build(ts):
    return [[res[t][d] for d in range(D)] + [TREES[j](feats(t)) for j in seven] for t in ts]

Xtr = build(TRAIN); ytr = [lab(t) for t in TRAIN]
Xte = build(TEST);  yte = [lab(t) for t in TEST]
f = logistic(Xtr, ytr)
tr = {t: f(Xtr[i]) for i, t in enumerate(TRAIN)}
te = {t: f(Xte[i]) for i, t in enumerate(TEST)}
n1 = sum(yte); n2 = len(yte)-n1
se = math.sqrt((len(yte)+1)/(12*n1*n2))
print("=== HELD-OUT: learned readout on reservoir(64) + 7 trees ===")
print(f"  TRAIN AUC={auc(tr,TRAIN):.4f}   TEST AUC={auc(te,TEST):.4f}   "
      f"SE~{se:.4f}  => {abs(auc(te,TEST)-.5)/se:.2f} SE from chance")
print(f"  test base rate={n1/len(yte):.3f}  train base={sum(ytr)/len(ytr):.3f}")

# ablations
for name, cols in (("reservoir only", range(D)),
                   ("7 trees only", range(D, D+7))):
    g = logistic([[r[c] for c in cols] for r in Xtr], ytr)
    t2 = {t: g([Xte[i][c] for c in cols]) for i, t in enumerate(TEST)}
    print(f"  ablation {name:16s} TEST AUC={auc(t2,TEST):.4f}  "
          f"({abs(auc(t2,TEST)-.5)/se:.2f} SE)")
