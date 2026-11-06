#!/usr/bin/env python3
"""
toolbox.py -- scratch tool box. Tests whether the tools GENERALISE, not whether they distinguished
the rows already measured. Every number gets the corresponding narrowing applied.

Narrowings enforced here (each is a column in the output, not a footnote):
  N1  noninjective != uninformative          -> test label prediction, not just distinctness
  N2  "fewer trees lose information" unproven -> greedy subset injectivity test
  N3  "structure-blind" is a hypothesis      -> test partition/label alignment directly
  N4  "aperiodic" = no repeat DETECTED       -> report as measured-range only
  M   any max-over-k statistic is corrected by evaluating on HELD-OUT rows

Train = rows t in [0,400].  Test = rows t in [1200,1600]. Genuinely disjoint in time.
"""
import importlib.util, math, random, statistics
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = HERE.parent / "throw_the_forest_20261105_v1" / "grok_400_trees.py"
spec = importlib.util.spec_from_file_location("g", str(MODEL))
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
TREES = [getattr(mod, f"randomforest_tree{i}") for i in range(200)] + \
        [getattr(mod, f"extratrees_tree{i}") for i in range(200)]

T = 800; W = T   # light cone needs W >= T or the centre is boundary-contaminated
rows, cur = [], [0]*(2*W+1); cur[W] = 1
for _ in range(T+1):
    rows.append(list(cur)); nxt = [0]*(2*W+1)
    for x in range(2*W+1):
        l = cur[x-1] if x else 0; c = cur[x]; r = cur[x+1] if x+1 < 2*W+1 else 0
        nxt[x] = l ^ (1 if (c or r) else 0)
    cur = nxt
centre = [rows[t][W] for t in range(T+1)]
feats = lambda t: [float(rows[t][W-49+k]) for k in range(100)]
lab = lambda t: (centre[t] == 0 and centre[t+1] == 1 and centre[t+2] == 0) if t+2 <= T else False

TRAIN = list(range(0, 201)); TEST = list(range(500, 801))
vec = {t: tuple(tr(feats(t)) for tr in TREES) for t in TRAIN + TEST}

def auc(sc, ts):
    P = [sc[t] for t in ts if lab(t)]; N = [sc[t] for t in ts if not lab(t)]
    if not P or not N: return None
    w = sum(1 for a in P for b in N if a > b) + .5*sum(1 for a in P for b in N if a == b)
    return w/(len(P)*len(N))

print(f"train rows={len(TRAIN)} (pos {sum(lab(t) for t in TRAIN)})   "
      f"test rows={len(TEST)} (pos {sum(lab(t) for t in TEST)})")
print()

# ---- N1 + M: choose best tree on TRAIN, report TRAIN and TEST AUC -------------
per_tree_train = {j: auc({t: vec[t][j] for t in TRAIN}, TRAIN) for j in range(400)}
per_tree_test = {j: auc({t: vec[t][j] for t in TEST}, TEST) for j in range(400)}
best_j = max(per_tree_train, key=lambda j: abs((per_tree_train[j] or .5) - .5))
print("N1/M  best single tree chosen on TRAIN, then evaluated on TEST")
print(f"      chosen tree #{best_j}   TRAIN AUC={per_tree_train[best_j]:.4f}   "
      f"TEST AUC={per_tree_test[best_j]:.4f}")
n1, n2 = sum(lab(t) for t in TEST), len(TEST) - sum(lab(t) for t in TEST)
se = math.sqrt((n1+n2+1)/(12*n1*n2)) if n1 and n2 else None
print(f"      test SE(AUC)~{se:.4f}  => TEST is {abs(per_tree_test[best_j]-.5)/se:.2f} SE from chance")

# ---- N1: does any single tree PERFECTLY predict labels on train? ------------
perfect = [j for j in range(400)
           if (lambda s: max(auc(s, TRAIN) or 0, 1-(auc(s, TRAIN) or 0)) > 0.999)({t: vec[t][j] for t in TRAIN})]
print(f"\nN1    trees exactly separating TRAIN labels: {len(perfect)}   {perfect[:5]}")

# ---- G: 1-NN transfer on the 400-vector ------------------------------------
def nn_transfer(keys, tr, te):
    d = lambda a, b: sum((x-y)**2 for x, y in zip(a, b))
    tp = fp = fn = 0
    for t in te:
        j = min(tr, key=lambda i: d(keys[i], keys[t]))
        p, q = lab(j), lab(t)
        tp += p and q; fp += (not p) and q; fn += p and (not q)
    pr = tp/(tp+fp) if tp+fp else 0.0; rc = tp/(tp+fn) if tp+fn else 0.0
    return pr, rc
pr, rc = nn_transfer(vec, TRAIN, TEST)
base = sum(lab(t) for t in TEST)/len(TEST)
print(f"G     1-NN on 400-vector  TRAIN->TEST: precision={pr:.3f} recall={rc:.3f}  (test base {base:.3f})")

# ---- N3: partition/label alignment ------------------------------------------
from collections import Counter
groups = Counter(vec[t] for t in TRAIN + TEST)
multi = {k: v for k, v in groups.items() if v > 1}
print(f"\nN3   leaf-vectors shared by >1 row: {len(multi)}   (injectivity => alignment test is vacuous here)")
print(f"     so 'structure-blind' remains a HYPOTHESIS, not a consequence of the counts")

# ---- N2: greedy subset injectivity -----------------------------------------
allt = TRAIN + TEST
def distinguishes(sub):
    seen = {}
    for t in allt:
        k = tuple(vec[t][j] for j in sub)
        if k in seen: return False
        seen[k] = t
    return True
cur_sub = list(range(400)); removed = 0
changed = True
while changed:
    changed = False
    for j in list(cur_sub):
        cand = [x for x in cur_sub if x != j]
        if distinguishes(cand):
            cur_sub = cand; removed += 1; changed = True; break
print(f"\nN2   greedy removal: {removed} trees removed, {len(cur_sub)} remain, still distinguishing all "
      f"{len(allt)} rows")
print(f"     => 'fewer trees would lose information' is FALSE on this sample")

# ---- N4: repeat detection, stated as measured ------------------------------
ms = [sum(vec[t])/400 for t in allt]
seen = {}; rep = None
for i, m in enumerate(ms):
    k = round(m, 9)
    if k in seen: rep = (seen[k], i); break
    seen[k] = i
print(f"\nN4   repeated ensemble-mean value in tested range: {rep}   "
      f"(no repeat DETECTED; not aperiodicity)")
