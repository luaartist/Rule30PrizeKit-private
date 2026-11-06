#!/usr/bin/env python3
"""oracle.py -- the four-cell oracle and the representation question it settles.

Wolfram reports:  Y_t = 1{c_t=0, c_{t+1}=1, c_{t+2}=0}  <=>  the 4-cell word at positions
(-2,-1,0,+1) is 0100 or 1001, with x_t(+2) cancelling.  For offsets -50..+49 those are feature
indices 48,49,50,51.

Derivation check (independent): let a,b,c,d,e = x_t(-2..2).  Rule 30:
  x_{t+1}(0) = b ^ (c|d)
  x_{t+1}(-1)= a ^ (b|c)      x_{t+1}(1) = c ^ (d|e)
x_{t+2}(0) = x_{t+1}(-1) ^ (x_{t+1}(0) | x_{t+1}(1))
  with c=0:  x_{t+1}(0)=b^d ; x_{t+1}(-1)=a^b ; x_{t+1}(1)=d|e
  x_{t+2}(0) = (a^b) ^ ( (b^d) | (d|e) )
  require b^d=1  ->  (1 | anything) = 1  ->  x_{t+2}(0) = (a^b)^1 = NOT(a^b)
  so x_{t+2}(0)=0  <=>  b = 1-a
=> label <=> c=0 AND b=1-a AND d=a  <=>  (a,b,c,d) in {0100, 1001}.   e cancels, as reported.

TESTS: 1 oracle vs every label (alignment) | 2 oracle AUC on val | 3 learn from 4 bits only
       4 do the selected 7 tree outputs merge opposite labels
"""
import importlib.util, math, random
from pathlib import Path

T, R, Wd = 802, 50, 862
HERE = Path(__file__).resolve().parent
MODEL = HERE.parent / "throw_the_forest_20261105_v1" / "grok_400_trees.py"
spec = importlib.util.spec_from_file_location("g", str(MODEL))
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
TREES = [getattr(mod, f"randomforest_tree{i}") for i in range(200)] + \
        [getattr(mod, f"extratrees_tree{i}") for i in range(200)]

rows, cur = [], [0]*(2*Wd+1); cur[Wd] = 1
for _ in range(T+1):
    rows.append(list(cur)); nxt = [0]*(2*Wd+1)
    for x in range(2*Wd+1):
        l = cur[x-1] if x else 0; c = cur[x]; r = cur[x+1] if x+1 < 2*Wd+1 else 0
        nxt[x] = l ^ (1 if (c or r) else 0)
    cur = nxt
feats = lambda t: [float(rows[t][Wd - 50 + k]) for k in range(100)]
lab = lambda t: bool(rows[t][Wd] == 0 and rows[t+1][Wd] == 1 and rows[t+2][Wd] == 0)
def oracle(t):
    f = feats(t)
    return int(f[50] == 0 and f[48] == f[51] and f[49] == 1 - f[48])

# ---- TEST 1: alignment over EVERY row -------------------------------------
ALL = list(range(0, T-1))
mis = [t for t in ALL if bool(oracle(t)) != lab(t)]
print(f"TEST 1  oracle vs label over {len(ALL)} rows: {len(mis)} mismatches"
      f"   {'ALIGNED' if not mis else 'MISALIGNED at ' + str(mis[:5])}")

# ---- TEST 2: oracle AUC on validation -------------------------------------
VA = list(range(300, 501))
def auc(sc, ts):
    P = [sc[t] for t in ts if lab(t)]; N = [sc[t] for t in ts if not lab(t)]
    if not P or not N: return None
    w = sum(1 for a in P for b in N if a > b) + .5*sum(1 for a in P for b in N if a == b)
    return w/(len(P)*len(N))
osc = {t: float(oracle(t)) for t in VA}
sub = [t for t in VA if rows[t][Wd] == 0]
print(f"TEST 2  oracle AUC val={auc(osc,VA)}   val|c_t=0={auc(osc,sub)}  "
      f"(n={len(sub)}, pos={sum(lab(t) for t in sub)})")

# ---- TEST 3: can a learner recover it from ONLY those 4 bits --------------
def logi(X, y, it=1500, lr=0.3):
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
TR = list(range(0, 201))
four = lambda t: [feats(t)[k] for k in (48, 49, 50, 51)]
f4 = logi([four(t) for t in TR], [lab(t) for t in TR])
s4 = {t: f4(four(t)) for t in VA}
print(f"TEST 3  learner on 4 bits only: val={auc(s4,VA)}  val|c_t=0={auc(s4,sub)}")

# ---- TEST 4: do the 7 selected trees merge opposite labels? ---------------
seven = [122, 303, 289, 352, 48, 73, 157]
tv = {t: tuple(TREES[j](feats(t)) for j in seven) for t in VA}
from collections import defaultdict
g = defaultdict(list)
for t in VA: g[tv[t]].append(t)
merged = [k for k, v in g.items() if len({lab(t) for t in v}) > 1]
print(f"TEST 4  7-tree vectors on val: {len(g)} distinct / {len(VA)} rows; "
      f"{len(merged)} merge BOTH labels")
print(f"        => the compressed representation {'OBSCURES' if merged else 'preserves'} the local rule"
      f" on this sample")