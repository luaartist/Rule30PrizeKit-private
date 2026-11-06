#!/usr/bin/env python3
"""holdout.py -- Test 6: freeze the candidate, then evaluate a block no script here has ever read.

Why this file exists.  Every earlier runner stops at t = 800 (knownbit/reference/oracle/a4 use
T=802 and evaluate <= 800; toolbox evaluates <= 800; baremetal/res_forest use T=400).  [650,800]
therefore is NOT historically untouched -- knownbit.py evaluated [500,800], which contains it.
The only honest confirmation block lies beyond 800, with the cone certificate extended to match:
features read a radius-50 window, so W >= T + r grows with T.

Blocks (declared, not chosen after seeing results):
  TRAIN [0,200]    the only rows any readout parameter is fitted on
  VAL   [300,500]  used during development
  DEV   [650,800]  previously exposed (inside knownbit's [500,800])
  FRESH [900,1200] never evaluated by any script in this directory -> the confirmation block

Frozen decisions (nothing is re-selected here):
  reservoir seed 30, dim 64, sparse W rescaled to spectral radius 33/40, B ~ N(0,1)
  tree subset [122,303,289,352,48,73,157] = reference.py's IN-FOLD selection on TRAIN only
  alternate frozen subset [194,138,0,12,55,201,300] = the older hard-coded one, kept for contrast
  one optimizer for every arm: 1200 full-batch GD iterations, lr 0.08

Also answers the alpha_j probe properly.  The literal request -- "refit with alpha_j = 0 for j >= 1" --
is DEGENERATE: the constraint forces z_t = b + alpha_0*c_t, so every c_t = 0 row gets the identical
score and the conditional AUC is identically 0.5, not empirically.  That is derived, then shown.
The informative versions are the ones actually run below:
  P0 current only            logistic on c_t                       (subsumes the constrained refit)
  P1 history only            logistic on s_{t-1}                   (free history coefficients, no c_t)
  P2 both (= A4)             logistic on s_t
  P3 free taps               logistic on c_t, c_{t-1}, ..., c_{t-15}
  P4 free history taps only  logistic on c_{t-1}, ..., c_{t-15}
P1 and P4 are the honest test of "history earns weight but carries no future-pair information".

Conventions: pure Python, no numpy, like every other file here.  AUC is the Mann-Whitney form with
average ranks (same value as the pairwise tie-count sum, fast enough for permutation tests).
"""
import importlib.util, json, math, random
from operator import mul
from pathlib import Path

CFG = dict(seed=30, T=1300, radius=50, W=1360, off=-50, dim=64, pole="33/40",
           opt_iters=1200, opt_lr=0.08,
           train=[0, 200], val=[300, 500], dev=[650, 800], fresh=[900, 1200],
           trees_frozen=[122, 303, 289, 352, 48, 73, 157],
           trees_legacy=[194, 138, 0, 12, 55, 201, 300],
           n_perm=2000, perm_seed=20261106)
HERE = Path(__file__).resolve().parent
MODEL = HERE.parent / "throw_the_forest_20261105_v1" / "grok_400_trees.py"
spec = importlib.util.spec_from_file_location("g", str(MODEL))
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
TREES = [getattr(mod, f"randomforest_tree{i}") for i in range(200)] + \
        [getattr(mod, f"extratrees_tree{i}") for i in range(200)]

T, R, W, D = CFG["T"], CFG["radius"], CFG["W"], CFG["dim"]
assert W >= T + R, "cone guard: the read window must not reach the boundary"

# ---- Rule 30 lattice ---------------------------------------------------------------------
# zip-based row update: same recurrence, C-level loop body. W >= T + r keeps the radius-50
# read window strictly inside the dependency cone for every row evaluated.
rows, cur = [], [0]*(2*W+1); cur[W] = 1
for _ in range(T+1):
    rows.append(cur)
    left = [0] + cur[:-1]
    right = cur[1:] + [0]
    cur = [l ^ (1 if (c or r) else 0) for l, c, r in zip(left, cur, right)]
ctr = [rows[t][W] for t in range(T+1)]
_F = {}
def feats(t):
    if t not in _F:
        _F[t] = [float(v) for v in rows[t][W - R:W - R + 100]]
    return _F[t]
lab = lambda t: bool(ctr[t] == 0 and ctr[t+1] == 1 and ctr[t+2] == 0)
bits_of = lambda t: tuple(int(v) for v in feats(t)[48:52])       # x_t(-2), x_t(-1), x_t(0), x_t(1)
oracle = lambda t: int(bits_of(t)[2] == 0 and bits_of(t)[0] == bits_of(t)[3]
                       and bits_of(t)[1] == 1 - bits_of(t)[0])

TR = list(range(CFG["train"][0], CFG["train"][1]+1))
BLOCKS = [("VAL  [300,500]", "VAL", list(range(CFG["val"][0], CFG["val"][1]+1)), "used in development"),
          ("DEV  [650,800]", "DEV", list(range(CFG["dev"][0], CFG["dev"][1]+1)), "previously exposed"),
          ("FRESH[900,1200]", "FRESH", list(range(CFG["fresh"][0], CFG["fresh"][1]+1)), "NEVER READ before")]

# ---- frozen reservoir --------------------------------------------------------------------
random.seed(CFG["seed"]); p = 33/40
Wm = [[0.0]*D for _ in range(D)]
for i in range(D):
    for _ in range(3): Wm[i][random.randrange(D)] = random.gauss(0, 1)
v = [1.0]*D
for _ in range(200):
    wv = [sum(Wm[i][j]*v[j] for j in range(D)) for i in range(D)]
    n = math.sqrt(sum(x*x for x in wv)) or 1.0; v = [x/n for x in wv]
rho = math.sqrt(sum(sum(Wm[i][j]*v[j] for j in range(D))**2 for i in range(D)))
Wm = [[x*p/max(rho, 1e-9) for x in r] for r in Wm]
Bv = [random.gauss(0, 1) for _ in range(D)]

# ---- reservoir (zip/sum idioms; the arithmetic is unchanged) -----------------------------
def matvec(M, x): return [sum(map(mul, row, x)) for row in M]

def reservoir(reset):
    s = [0.0]*D; out = {}
    for t in range(T+1):
        if reset: s = [0.0]*D
        u = float(ctr[t])
        s = [a + b*u for a, b in zip(matvec(Wm, s), Bv)]
        out[t] = s
    return out
RS, RR = reservoir(False), reservoir(True)
PREV = {0: [0.0]*D}
for t in range(1, T+1): PREV[t] = RS[t-1]        # state BEFORE c_t is ingested

# ---- AUC, decomposition, permutation test ------------------------------------------------
def auc_lists(sv, lv):
    """Mann-Whitney AUC with average ranks. None when a class is absent: an invalid
    evaluation must not silently look like 0.5. Constant score with both classes present
    is legitimately 0.5."""
    P = [s for s, l in zip(sv, lv) if l]; N = [s for s, l in zip(sv, lv) if not l]
    if not P or not N: return None
    allv = sorted(P + N); rank = {}; i = 0
    while i < len(allv):
        j = i
        while j+1 < len(allv) and allv[j+1] == allv[i]: j += 1
        rank[allv[i]] = (i + j)/2.0 + 1.0; i = j+1
    n1, n2 = len(P), len(N)
    return (sum(rank[x] for x in P) - n1*(n1+1)/2.0)/(n1*n2)

def auc(sc, ts): return auc_lists([sc[t] for t in ts], [lab(t) for t in ts])

def perm_p(sc, ts, reps=None, rng=None):
    """Two-sided permutation p for AUC. Rows are not independent (a positive forbids its
    immediate neighbours), so read this as a heuristic screen, not exact inference."""
    base = auc(sc, ts)
    if base is None: return None
    reps = reps or CFG["n_perm"]; rng = rng or random.Random(CFG["perm_seed"])
    sv = [sc[t] for t in ts]; lv = [lab(t) for t in ts]
    hit = 0
    for _ in range(reps):
        rng.shuffle(lv)
        a = auc_lists(sv, lv)
        if a is not None and abs(a-0.5) >= abs(base-0.5) - 1e-12: hit += 1
    return (hit+1)/(reps+1)

def report(name, sc, ts):
    sub = [t for t in ts if ctr[t] == 0]
    s0 = [sc[t] for t in ts if ctr[t] == 0]; s1 = [sc[t] for t in ts if ctr[t] == 1]
    sep = (min(s0) > max(s1)) if s0 and s1 else None
    neg = [t for t in ts if not lab(t)]
    q = sum(1 for t in neg if ctr[t] == 1)/len(neg) if neg else None
    a_all, a_c = auc(sc, ts), auc(sc, sub)
    pred = (q + (1-q)*a_c) if (q is not None and a_c is not None) else None
    pp = perm_p(sc, sub) if a_c is not None else None
    return dict(name=name, n=len(ts), pos=sum(lab(t) for t in ts), q=q, auc=a_all,
                auc_c0=a_c, pred=pred, sep=sep, p=pp, n_c0=len(sub),
                pos_c0=sum(lab(t) for t in sub))

def show(r):
    f = lambda x: "  n/a " if x is None else f"{x:.4f}"
    print(f"  {r['name']:22s} AUC={f(r['auc'])}  AUC|c=0={f(r['auc_c0'])}  "
          f"q+(1-q)cond={f(r['pred'])}  sep={str(r['sep']):5s}  p={f(r['p'])}")

# ---- frozen tree outputs (two frozen subsets only; nothing is re-selected) ---------------
tv = {}
for j in set(CFG["trees_frozen"]) | set(CFG["trees_legacy"]):
    for t in TR + [t for _, _c, b, _ in BLOCKS for t in b]:
        tv.setdefault(t, {})[j] = TREES[j](feats(t))
se7 = lambda t: [tv[t][j] for j in CFG["trees_frozen"]]
se7L = lambda t: [tv[t][j] for j in CFG["trees_legacy"]]

# ---- one optimizer for everything --------------------------------------------------------
def logi(X, y):
    """Full-batch logistic regression, identical settings for every arm. C-level inner products;
    the update rule is exactly the indexed version used in knownbit.py/reference.py."""
    n, d = len(X), len(X[0]); w = [0.0]*d; b = 0.0; lr = CFG["opt_lr"]
    for _ in range(CFG["opt_iters"]):
        gw = [0.0]*d; gb = 0.0
        for i in range(n):
            xi = X[i]
            z = b + sum(map(mul, w, xi))
            pp = 1.0/(1.0 + math.exp(-max(-30.0, min(30.0, z))))
            e = pp - (1.0 if y[i] else 0.0)
            gw = [g + e*x for g, x in zip(gw, xi)]
            gb += e
        w = [wj - lr*g/n for wj, g in zip(w, gw)]; b -= lr*gb/n
    return lambda x: b + sum(map(mul, w, x))

ytr = [lab(t) for t in TR]
def fit(rowsfn):
    f = logi([rowsfn(t) for t in TR], ytr)
    return {t: f(rowsfn(t)) for _, _c, b, _ in BLOCKS for t in b}

def lift2(bits):
    return [1.0] + [float(bits[i]) for i in range(4)] + \
           [float(bits[i]*bits[j]) for i in range(4) for j in range(i+1, 4)]
ANF = [(1,), (0, 1), (0, 3), (1, 2), (1, 3), (0, 1, 2), (0, 2, 3), (1, 2, 3)]  # b+ab+ad+bc+bd+abc+acd+bcd
anf_score = lambda t: float(sum(all(bits_of(t)[i] == 1 for i in m) for m in ANF) & 1)

print(f"LEDGER  T={T}  W={W} (cone guard W >= T+r = {T+R})  reservoir D={D} pole={CFG['pole']}")
print(f"        train={len(TR)} rows ({sum(ytr)} pos)   optimizer: {CFG['opt_iters']} iters, "
      f"lr {CFG['opt_lr']}, identical for every arm")
print()
for nm, _c, b, note in BLOCKS:
    print(f"  {nm:16s} n={len(b):3d}  pos={sum(lab(t) for t in b):3d}  "
          f"c_t=0:{sum(1 for t in b if ctr[t] == 0):3d}  ({note})")
print()

print("=== arms (A0-A4 exactly as in knownbit.py/reference.py, refitted only on TRAIN) ===")
arts = {}
arts["A0 known bit       "] = {t: 1.0 - float(ctr[t]) for _, _c, b, _ in BLOCKS for t in b}
arts["A1 7 trees frozen  "] = fit(se7)
arts["A1L 7 trees legacy "] = fit(se7L)
arts["A2 res + 7 trees   "] = fit(lambda t: [RS[t][d] for d in range(D)] + se7(t))
arts["A3 A2 + reset      "] = fit(lambda t: [RR[t][d] for d in range(D)] + se7(t))
arts["A4 res only        "] = fit(lambda t: [RS[t][d] for d in range(D)])
for k, v in arts.items():
    print(f" {k}")
    for nm, _c, b, _ in BLOCKS: show(report(nm, v, b))
print()

print("=== positive controls: is the FRESH block valid, and is the information still there? ===")
ctl = {}
ctl["C1 4-cell oracle   "] = {t: float(oracle(t)) for _, _c, b, _ in BLOCKS for t in b}
ctl["C2 exact cubic ANF "] = {t: anf_score(t) for _, _c, b, _ in BLOCKS for t in b}
ctl["C3 quadratic lift  "] = fit(lambda t: lift2(bits_of(t)))
ctl["C4 linear 100 cells"] = fit(lambda t: feats(t))
for k, v in ctl.items():
    print(f" {k}")
    for nm, _c, b, _ in BLOCKS: show(report(nm, v, b))
print()

print("=== the alpha probe, done two ways ===")
print("  DERIVATION: the literal constraint alpha_j = 0 for j >= 1 leaves z_t = b + alpha_0*c_t,")
print("  which is CONSTANT on every c_t = 0 row.  So its conditional AUC is identically 0.5 --")
print("  the probe cannot move, empirically or otherwise.  What carries information is a")
print("  history-only readout with FREE coefficients, which is what P1/P4 measure.")
print()
probes = {}
probes["P0 current c_t only  "] = fit(lambda t: [float(ctr[t])])
probes["P1 history s_{t-1}   "] = fit(lambda t: [PREV[t][d] for d in range(D)])
probes["P3 taps c_t..c_t-15  "] = fit(lambda t: [float(ctr[t-j]) if t-j >= 0 else 0.0 for j in range(16)])
probes["P4 taps c_t-1..c_t-15"] = fit(lambda t: [float(ctr[t-j]) if t-j >= 0 else 0.0 for j in range(1, 16)])
for k, v in probes.items():
    print(f" {k}")
    for nm, _c, b, _ in BLOCKS: show(report(nm, v, b))
print(" P2 both s_t          = A4, see the arm table above")

# ---- witness for the constrained refit: build a pure-current w and verify alpha_j = 0 -----
# Constrain w against every Krylov vector up to lag NLAG, not just the 15 lags the fitted model
# reports, so the remaining tail is below numerical visibility.
NLAG = 63
vec, kry = list(Bv), []
for j in range(NLAG+1):
    kry.append(list(vec)); vec = matvec(Wm, vec)
basis = []
for vv in kry[1:]:                                # orthonormal basis of span{W^j B, 1 <= j <= NLAG}
    u = list(vv)
    for bv in basis:
        dot = sum(map(mul, u, bv)); u = [x-dot*y for x, y in zip(u, bv)]
    nn = math.sqrt(sum(x*x for x in u))
    if nn > 1e-9: basis.append([x/nn for x in u])
wp = list(Bv)
for bv in basis:
    dot = sum(map(mul, wp, bv)); wp = [x-dot*y for x, y in zip(wp, bv)]
nrm = math.sqrt(sum(x*x for x in wp)); wp = [x/nrm for x in wp]
al = [sum(map(mul, wp, kry[j])) for j in range(NLAG+1)]
print()
print(f" constrained witness w*: ||w*||=1, alpha_0={al[0]:+.6f}, "
      f"max|alpha_j| for 1 <= j <= {NLAG} = {max(abs(x) for x in al[1:]):.2e}, "
      f"rank{{W^j B, 1<=j<={NLAG}}} = {len(basis)} of {D}")
wsc = {t: sum(map(mul, wp, RS[t])) for _, _c, b, _ in BLOCKS for t in b}
print(f" max |w*^T s_t - alpha_0 c_t| over all blocks = "
      f"{max(abs(wsc[t] - al[0]*float(ctr[t])) for _, _c, b, _ in BLOCKS for t in b):.2e}")
print(f" => w*^T s_t IS the known bit up to {abs(max(abs(x) for x in al[1:])):.1e}: the literal")
print("    constraint alpha_j = 0 is satisfiable, and any score that obeys it is constant on")
print("    c_t = 0, so its conditional AUC is identically 0.5.  P0/P1/P4 replace that probe.")

# ---- artifact ----------------------------------------------------------------------------
recs = []
for nm, code, b, _ in BLOCKS:
    for t in b:
        rec = {"t": t, "block": code, "label": lab(t), "c_t": ctr[t],
               "oracle": oracle(t), "anf": anf_score(t)}
        for k, v in list(arts.items()) + list(ctl.items()) + list(probes.items()):
            rec[k.strip().split()[0]] = round(v[t], 9)
        recs.append(rec)
(HERE / "holdout_predictions.json").write_text(json.dumps(
    {"config": CFG,
     "note": "scores for every arm/probe/control on VAL, DEV and FRESH; readouts fitted on TRAIN only",
     "rows": recs}, indent=1))
print(f"\nsaved holdout_predictions.json ({len(recs)} rows, blocks "
      f"{[b[1] for b in BLOCKS]})")



