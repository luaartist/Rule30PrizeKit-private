#!/usr/bin/env python3
"""a4_coeffs.py -- what does A4 actually use? Extract the effective history-filter coefficients.

s_t = W s_{t-1} + B c_t   =>   z_t = b + w^T s_t = b + (w^T B) c_t + w^T W s_{t-1}
and unrolled:  z_t = b + sum_{j=0..t} alpha_j c_{t-j},   alpha_j = w^T W^j B

So A4 is a LEARNED LINEAR COMBINATION OF FIXED HISTORY FILTERS -- not 64 unexplained coordinates,
and not "only c_t". This prints alpha and the current-vs-history split.
Also saves fitted weights so the JSON exposes the mechanism (review item: predictions alone cannot).
"""
import importlib.util, json, math, random
from pathlib import Path

CFG = dict(seed=30, T=802, radius=50, W=862, off=-50, opt_iters=1200, opt_lr=0.08,
           train=[0, 200], val=[300, 500], dim=64)
HERE = Path(__file__).resolve().parent
MODEL = HERE.parent / "throw_the_forest_20261105_v1" / "grok_400_trees.py"
spec = importlib.util.spec_from_file_location("g", str(MODEL))
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)

T, Wd, R, D = CFG["T"], CFG["W"], CFG["radius"], CFG["dim"]
rows, cur = [], [0]*(2*Wd+1); cur[Wd] = 1
for _ in range(T+1):
    rows.append(list(cur)); nxt = [0]*(2*Wd+1)
    for x in range(2*Wd+1):
        l = cur[x-1] if x else 0; c = cur[x]; r = cur[x+1] if x+1 < 2*Wd+1 else 0
        nxt[x] = l ^ (1 if (c or r) else 0)
    cur = nxt
ctr = [rows[t][Wd] for t in range(T+1)]
lab = lambda t: bool(ctr[t] == 0 and ctr[t+1] == 1 and ctr[t+2] == 0)

random.seed(CFG["seed"]); p = 33/40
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

s = [0.0]*D; RS = {}
for t in range(T+1):
    s = [sum(Wm[i][j]*s[j] for j in range(D)) + Bv[i]*float(ctr[t]) for i in range(D)]
    RS[t] = list(s)

TR = list(range(CFG["train"][0], CFG["train"][1]+1))
Xtr = [[RS[t][d] for d in range(D)] for t in TR]; ytr = [lab(t) for t in TR]
wt = [0.0]*D; b = 0.0
for _ in range(CFG["opt_iters"]):
    gw = [0.0]*D; gb = 0.0
    for i, t in enumerate(TR):
        z = b + sum(wt[j]*Xtr[i][j] for j in range(D))
        q = 1/(1+math.exp(-max(-30, min(30, z))))
        e = q - (1.0 if ytr[i] else 0.0)
        for j in range(D): gw[j] += e*Xtr[i][j]
        gb += e
    wt = [wt[j]-CFG["opt_lr"]*gw[j]/len(TR) for j in range(D)]; b -= CFG["opt_lr"]*gb/len(TR)

# alpha_j = w^T W^j B
def matvec(M, x): return [sum(M[i][j]*x[j] for j in range(D)) for i in range(D)]
alphas, vec = [], list(Bv)
for j in range(16):
    alphas.append(sum(wt[i]*vec[i] for i in range(D)))
    vec = matvec(Wm, vec)
print("A4 effective history-filter coefficients  alpha_j = w^T W^j B")
for j, a in enumerate(alphas):
    print(f"  j={j:2d}  alpha={a:+.6f}")
cur_c = abs(alphas[0]); hist = sum(abs(a) for a in alphas[1:])
print(f"\n|alpha_0| (current bit c_t)     = {cur_c:.6f}")
print(f"sum_{j>=1} |alpha_j| (history)  = {hist:.6f}")
print(f"history / current ratio         = {hist/cur_c if cur_c else float('inf'):.4f}")
print(f"=> A4 is {'history-dominated' if hist > cur_c else 'current-bit-dominated'}")

(HERE / "a4_weights.json").write_text(json.dumps(
    {"config": CFG, "w": [round(x, 9) for x in wt], "b": round(b, 9),
     "B": [round(x, 9) for x in Bv],
     "Wm": [[round(x, 9) for x in r] for r in Wm],
     "alpha": [round(a, 9) for a in alphas]}, indent=1))
print("\nsaved a4_weights.json (w, b, B, Wm, alpha)")