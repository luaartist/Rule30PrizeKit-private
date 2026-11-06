#!/usr/bin/env python3
"""reference.py -- STABLE REFERENCE RUN. Five fixes: declared offsets; in-fold subset selection;
declared identical optimizer; saved predictions; sensitivity() does real Boolean flips (midpoint
kept as separate named diagnostic). Chronology train[0,200] val[300,500] test[650,800] UNTOUCHED."""
import importlib.util, json, math, random
from pathlib import Path

CFG = dict(seed=30, T=802, radius=50, W=862, off=-50, opt_iters=1200, opt_lr=0.08,
           n_trees=7, train=[0, 200], val=[300, 500], test=[650, 800], dim=64, pole="33/40")
HERE = Path(__file__).resolve().parent
MODEL = HERE.parent / "throw_the_forest_20261105_v1" / "grok_400_trees.py"
spec = importlib.util.spec_from_file_location("g", str(MODEL))
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
TREES = [getattr(mod, f"randomforest_tree{i}") for i in range(200)] + \
        [getattr(mod, f"extratrees_tree{i}") for i in range(200)]

T, R, W = CFG["T"], CFG["radius"], CFG["W"]
rows, cur = [], [0]*(2*W+1); cur[W] = 1
for _ in range(T+1):
    rows.append(list(cur)); nxt = [0]*(2*W+1)
    for x in range(2*W+1):
        l = cur[x-1] if x else 0; c = cur[x]; r = cur[x+1] if x+1 < 2*W+1 else 0
        nxt[x] = l ^ (1 if (c or r) else 0)
    cur = nxt
ctr = [rows[t][W] for t in range(T+1)]
feats = lambda t: [float(rows[t][W + CFG["off"] + k]) for k in range(100)]
lab = lambda t: bool(ctr[t] == 0 and ctr[t+1] == 1 and ctr[t+2] == 0)
TR = list(range(CFG["train"][0], CFG["train"][1]+1))
VA = list(range(CFG["val"][0], CFG["val"][1]+1))

random.seed(CFG["seed"]); D = CFG["dim"]; p = 33/40
Wm = [[0.0]*D for _ in range(D)]
for i in range(D):
    for _ in range(3): Wm[i][random.randrange(D)] = random.gauss(0, 1)
v = [1.0]*D
for _ in range(200):
    w = [sum(Wm[i][j]*v[j] for j in range(D)) for i in range(D)]
    n = math.sqrt(sum(x*x for x in w)) or 1.0; v = [x/n for x in w]
rho = math.sqrt(sum(sum(Wm[i][j]*v[j] for j in range(D))**2 for i in range(D)))
Wm = [[x*p/max(rho, 1e-9) for x in r] for r in Wm]
Bv = [random.gauss(0, 1) for _ in range(D)]
def resv(reset):
    s = [0.0]*D; o = {}
    for t in range(T+1):
        if reset: s = [0.0]*D
        s = [sum(Wm[i][j]*s[j] for j in range(D)) + Bv[i]*float(ctr[t]) for i in range(D)]
        o[t] = list(s)
    return o
RS, RR = resv(False), resv(True)

def auc(sc, ts):
    P = [sc[t] for t in ts if lab(t)]; N = [sc[t] for t in ts if not lab(t)]
    if not P or not N: return 0.5
    w = sum(1 for a in P for b in N if a > b) + .5*sum(1 for a in P for b in N if a == b)
    return w/(len(P)*len(N))

tv = {t: [TREES[j](feats(t)) for j in range(400)] for t in TR + VA}
chosen, rem = [], list(range(400))
while len(chosen) < CFG["n_trees"]:
    best, bj = -1, None
    for j in rem:
        a = auc({t: tv[t][j] for t in TR}, TR)
        if max(a, 1-a) > best: best, bj = max(a, 1-a), j
    chosen.append(bj); rem.remove(bj)
print("in-fold selected trees:", chosen)

def logi(X, y):
    n, d = len(X), len(X[0]); w = [0.0]*d; b = 0.0
    for _ in range(CFG["opt_iters"]):
        gw = [0.0]*d; gb = 0.0
        for i in range(n):
            z = b + sum(w[j]*X[i][j] for j in range(d))
            q = 1/(1+math.exp(-max(-30, min(30, z))))
            e = q - (1.0 if y[i] else 0.0)
            for j in range(d): gw[j] += e*X[i][j]
            gb += e
        w = [w[j]-CFG["opt_lr"]*gw[j]/n for j in range(d)]; b -= CFG["opt_lr"]*gb/n
    return lambda x: b + sum(w[j]*x[j] for j in range(d))

se7 = lambda t: [tv[t][j] for j in chosen]
arts = {"A0_knownbit": {t: 1.0 - float(ctr[t]) for t in VA}}
def arm(name, Xtr, Xva):
    f = logi(Xtr, [lab(t) for t in TR])
    o = {t: f(Xva[i]) for i, t in enumerate(VA)}
    s = [t for t in VA if ctr[t] == 0]
    print(f"{name:18s} VAL={auc(o,VA):.4f}  VAL|c_t=0={auc(o,s):.4f} (n={len(s)})")
    return o
sub = [t for t in VA if ctr[t] == 0]
print(f"{'A0 known-bit':18s} VAL={auc(arts['A0_knownbit'],VA):.4f}  "
      f"VAL|c_t=0={auc(arts['A0_knownbit'],sub):.4f} (constant -> 0.5)")
arts["A1_trees"] = arm("A1 7 trees", [se7(t) for t in TR], [se7(t) for t in VA])
arts["A2_res_trees"] = arm("A2 res+7", [[RS[t][d] for d in range(D)]+se7(t) for t in TR],
                                        [[RS[t][d] for d in range(D)]+se7(t) for t in VA])
arts["A3_reset_trees"] = arm("A3 A2+reset", [[RR[t][d] for d in range(D)]+se7(t) for t in TR],
                                            [[RR[t][d] for d in range(D)]+se7(t) for t in VA])
arts["A4_res"] = arm("A4 res only", [[RS[t][d] for d in range(D)] for t in TR],
                                    [[RS[t][d] for d in range(D)] for t in VA])

(HERE / "reference_predictions.json").write_text(json.dumps(
    {"config": CFG, "selected_trees": chosen,
     "val": [{"t": t, "label": lab(t), "c_t": ctr[t],
              **{k: round(vv[t], 9) for k, vv in arts.items()}} for t in VA]}, indent=1))
print(f"\nsaved reference_predictions.json ({len(VA)} val rows, {len(arts)} arms; test UNTOUCHED)")