#!/usr/bin/env python3
"""
knownbit.py -- the decisive control. Is 0.7682 future information, or is it c_t?

Every positive of Y_t = 1{c_t=0, c_{t+1}=1, c_{t+2}=0} has c_t = 0, so s_t = 1 - c_t discriminates
without predicting any future bit.  If q = P(c_t = 1 | negative) then AUC(1-c_t) = 1/2 + q/2.

Arms, all on the SAME rows with ONE consistent ledger:
  A0  known-bit          1 - c_t                     (no learning at all)
  A1  7 trees, static    logistic on 7 tree outputs
  A2  res + 7 trees      logistic on reservoir(64) + 7 trees
  A3  A2 + reset         reservoir zeroed every step (memory destroyed, same budget)
  A4  res only           logistic on reservoir(64)

Cone: features read a window of radius 50, so W >= T + 60, not merely W >= T.
"""
import importlib.util, math, random
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = HERE.parent / "throw_the_forest_20261105_v1" / "grok_400_trees.py"
spec = importlib.util.spec_from_file_location("g", str(MODEL))
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
TREES = [getattr(mod, f"randomforest_tree{i}") for i in range(200)] + \
        [getattr(mod, f"extratrees_tree{i}") for i in range(200)]

T = 802; R = 50; W = T + R + 10          # cone guard: W >= T + r
rows, cur = [], [0]*(2*W+1); cur[W] = 1
for _ in range(T+1):
    rows.append(list(cur)); nxt = [0]*(2*W+1)
    for x in range(2*W+1):
        l = cur[x-1] if x else 0; c = cur[x]; r = cur[x+1] if x+1 < 2*W+1 else 0
        nxt[x] = l ^ (1 if (c or r) else 0)
    cur = nxt
centre = [rows[t][W] for t in range(T+1)]
feats = lambda t: [float(rows[t][W - R + k]) for k in range(100)]
#                  [float(rows[t][W-R+1+k]) for k in range(100)]
lab = lambda t: bool(centre[t] == 0 and centre[t+1] == 1 and centre[t+2] == 0)
TRAIN = list(range(0, 201)); TEST = list(range(500, 801))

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
Bv = [random.gauss(0, 1) for _ in range(D)]

def reservoir(reset):
    s = [0.0]*D; out = {}
    for t in range(T+1):
        if reset: s = [0.0]*D
        s = [sum(Wm[i][j]*s[j] for j in range(D)) + Bv[i]*float(centre[t]) for i in range(D)]
        out[t] = list(s)
    return out

res = reservoir(False); resR = reservoir(True)
seven = [194, 138, 0, 12, 55, 201, 300]
tv = {t: [TREES[j](feats(t)) for j in seven] for t in TRAIN + TEST}

def auc(sc, ts):
    P = [sc[t] for t in ts if lab(t)]; N = [sc[t] for t in ts if not lab(t)]
    if not P or not N: return None
    w = sum(1 for a in P for b in N if a > b) + .5*sum(1 for a in P for b in N if a == b)
    return w/(len(P)*len(N))

def logistic(X, y, it=1500, lr=0.08):
    n, d = len(X), len(X[0]); w = [0.0]*d; b = 0.0
    for _ in range(it):
        gw = [0.0]*d; gb = 0.0
        for i in range(n):
            z = b + sum(w[j]*X[i][j] for j in range(d))
            q = 1/(1+math.exp(-max(-30, min(30, z))))
            e = q - (1.0 if y[i] else 0.0)
            for j in range(d): gw[j] += e*X[i][j]
            gb += e
        w = [w[j]-lr*gw[j]/n for j in range(d)]; b -= lr*gb/n
    return lambda x: b + sum(w[j]*x[j] for j in range(d))

print(f"LEDGER  train={len(TRAIN)} pos={sum(lab(t) for t in TRAIN)} "
      f"({sum(lab(t) for t in TRAIN)/len(TRAIN):.4f})   "
      f"test={len(TEST)} pos={sum(lab(t) for t in TEST)} ({sum(lab(t) for t in TEST)/len(TEST):.4f})")
print()

# ---- A0 known-bit, no learning -------------------------------------------------
neg = [t for t in TEST if not lab(t)]
q = sum(1 for t in neg if centre[t] == 1)/len(neg)
knownBit = {t: 1.0 - float(centre[t]) for t in TEST}
a0 = auc(knownBit, TEST)
print(f"A0 known-bit  1 - c_t :  q={q:.4f}  AUC={a0:.4f}   formula 0.5+q/2 = {0.5+q/2:.4f}")
print()

def arm(name, Xtr, Xte):
    f = logistic(Xtr, [lab(t) for t in TRAIN])
    tr = {t: f(Xtr[i]) for i, t in enumerate(TRAIN)}
    te = {t: f(Xte[i]) for i, t in enumerate(TEST)}
    sub = [t for t in TEST if centre[t] == 0]
    print(f"{name:22s} TRAIN={auc(tr,TRAIN):.4f}  TEST={auc(te,TEST):.4f}  "
          f"TEST|c_t=0 ({len(sub)} rows, {sum(lab(t) for t in sub)} pos)={auc(te,sub)}")
    return te

arm("A1 7 trees static", [tv[t] for t in TRAIN], [tv[t] for t in TEST])
te2 = arm("A2 res+7 trees", [[res[t][d] for d in range(D)]+tv[t] for t in TRAIN],
                            [[res[t][d] for d in range(D)]+tv[t] for t in TEST])
arm("A3 A2 + reset", [[resR[t][d] for d in range(D)]+tv[t] for t in TRAIN],
                      [[resR[t][d] for d in range(D)]+tv[t] for t in TEST])
arm("A4 res only", [[res[t][d] for d in range(D)] for t in TRAIN],
                   [[res[t][d] for d in range(D)] for t in TEST])
print()
print(f"A0 restricted to c_t=0 is constant (=1) so AUC undefined there; that is the point: "
      f"within that subset the known bit carries nothing and only future information can score.")
