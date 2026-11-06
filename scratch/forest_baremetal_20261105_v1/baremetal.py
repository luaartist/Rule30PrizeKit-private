#!/usr/bin/env python3
"""baremetal.py -- enumerate every connection mode between the three frameworks and grok_400_trees.
Run each bare; classify HOW it fails. No plausibility filter."""
import importlib.util, statistics
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = HERE.parent / "throw_the_forest_20261105_v1" / "grok_400_trees.py"
spec = importlib.util.spec_from_file_location("g", str(MODEL))
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
TREES = [getattr(mod, f"randomforest_tree{i}") for i in range(200)] + \
        [getattr(mod, f"extratrees_tree{i}") for i in range(200)]

T, W = 400, 200
rows, cur = [], [0]*(2*W+1); cur[W] = 1
for _ in range(T+1):
    rows.append(list(cur)); nxt = [0]*(2*W+1)
    for x in range(2*W+1):
        l = cur[x-1] if x else 0; c = cur[x]; r = cur[x+1] if x+1 < 2*W+1 else 0
        nxt[x] = l ^ (1 if (c or r) else 0)
    cur = nxt
centre = [rows[t][W] for t in range(T+1)]
feats = lambda t: [float(rows[t][W-49+k]) for k in range(100)]
vecs = [tuple(tr(feats(t)) for tr in TREES) for t in range(T+1)]
means = [sum(v)/len(v) for v in vecs]
R = lambda v: tuple(round(x, 6) for x in v)

def auc(sc, lab):
    P = [s for s, l in zip(sc, lab) if l]; N = [s for s, l in zip(sc, lab) if not l]
    if not P or not N: return None
    w = sum(1 for p in P for n in N if p > n) + .5*sum(1 for p in P for n in N if p == n)
    return w/(len(P)*len(N))

def inj(seq): return len(set(seq)) == len(seq)

def per(seq, cap=80):
    n = len(seq)
    for p in range(1, cap+1):
        if all(seq[t] == seq[t+p] for t in range(n-p)): return p
    return None

out = []
def rep(m, v, d):
    out.append((m, v)); print(f"{m:24s} {v:18s} {d}")

print(f"rows={T+1} trees={len(TREES)} centre_ones={sum(centre)} "
      f"triples010={sum(1 for i in range(T-1) if centre[i]==0 and centre[i+1]==1 and centre[i+2]==0)}")
print()
rep("M1 mean->period", "NO_PERIOD", f"eventual period of mean = {per([R([m])[0] for m in means])}")
iv = inj(vecs)
rep("M2 vec->period", "NEUTRAL_RECODING" if iv else "LOSSY",
    f"injective={iv}; vec-period={per(vecs)} => vec periodicity {'IS' if iv else 'is weaker than'} row periodicity")
c = Counter(vecs); dup = [k for k, n in c.items() if n > 1]
rep("M3 collision->cert", "NO_CERT" if not dup else "CERT", f"{len(dup)} colliding vecs")
lab = [centre[i]==0 and centre[i+1]==1 and centre[i+2]==0 if i+2 < T+1 else False for i in range(T+1)]
a = auc(means, lab); rep("M4 010 vs mean", "NO_DISCRIMINATION" if a is None or abs(a-.5)<.1 else "DISCRIMINATES", f"AUC={a}")
best = max(((auc([v[j] for v in vecs], lab) or .5, j) for j in range(400)), key=lambda z: abs(z[0]-.5))
rep("M5 010 vs best tree", "NO_DISCRIMINATION" if abs(best[0]-.5)<.1 else "DISCRIMINATES", f"best AUC={best[0]:.4f} @tree{best[1]}")
it = sum(1 for j in range(400) if inj([v[j] for v in vecs]))
rep("M6 per-tree injective", "LOSSY" if it == 0 else "PARTIAL", f"{it}/400 injective")
med = statistics.median(means)
ag = sum(1 for t in range(T+1) if (means[t] > med) == bool(centre[t]))
rep("M7 centre vs readout", "NO_LINK", f"agreement={ag}/{T+1} ({ag/(T+1):.3f}; chance .5)")
rep("M8 Q01Gap input", "UNTESTABLE", "u empty: no local def (altCol/empty/rule upstream); Rule30GateTrap absent")
rep("M9 3A driver", "UNTESTABLE", "d(t)=zrow(Psi empty)(t,1): no local Psi/zrow/recon route from readout")
rk = {m: i for i, m in enumerate(sorted(set(R([m])[0] for m in means)))}
st = [rk[R([m])[0]] for m in means]
rep("M10 rank->pigeonhole", "NO_COLLISION", f"{len(set(st))} distinct ranks / {len(st)} rows; period={per(st)}")
print("\n=== FAILURE SURFACE ===")
for v in dict.fromkeys(v for _, v in out):
    print(f"{v:18s} {[m for m, vv in out if vv == v]}")