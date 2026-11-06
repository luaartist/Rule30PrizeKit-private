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
       4 do the selected 7 tree outputs merge opposite labels | 5 EXACT Boolean degree of the label,
       and the least interaction order a readout needs to express it
"""
import importlib.util, itertools, math, random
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

# ---- TEST 5: the exact Boolean degree, and the least lift that can express it --------------
# Test 3's separability failure is necessary but it does not say HOW MUCH nonlinearity is needed.
# The algebraic normal form answers that exactly, because the ANF of a Boolean function is unique.
print()
mono = [m for k in range(5) for m in itertools.combinations(range(4), k)]      # (a,b,c,d) = 0..3
tab = {bits: int(bits[2] == 0 and bits[1] == 1 - bits[0] and bits[3] == bits[0])
       for bits in itertools.product((0, 1), repeat=4)}
anf = {}
for m in mono:                                     # Moebius inversion: a_m = XOR_{x subset m} f(x)
    s = 0
    for bits, v in tab.items():
        if all(bits[i] == 0 for i in range(4) if i not in m): s ^= v
    if s: anf[m] = 1
nm = {0: "a", 1: "b", 2: "c", 3: "d"}
form = " + ".join("".join(nm[i] for i in m) or "1" for m in anf)
deg = max(len(m) for m in anf)
print(f"TEST 5  ANF over (a,b,c,d) = x_t(-2),x_t(-1),x_t(0),x_t(+1):")
print(f"          {form}")
print(f"        degree = {deg}   (so no polynomial of degree <= {deg-1} represents the label exactly)")
rerun = {bits: (sum(anf[m] for m in anf if all(bits[i] == 1 for i in m)) & 1) for bits in tab}
print(f"        ANF re-evaluated on all 16 (a,b,c,d) patterns: "
      f"{sum(rerun[b] != tab[b] for b in tab)} disagreements")

# the same function as one product of three parities, and as an AFFINE separator on those parities
bad_par = bad_aff = 0
for a, b, c, d, e in itertools.product((0, 1), repeat=5):
    nl = a ^ (b or c); n0 = b ^ (c or d); nr = c ^ (d or e)
    lab5 = int(c == 0 and n0 == 1 and (nl ^ (n0 or nr)) == 0)
    par = int((b ^ d) and (a ^ b) and c == 0)
    aff = int(((b ^ d) + (a ^ b) - c) > 1.5)      # x1 + x2 - x3 > 3/2
    bad_par += (par != lab5); bad_aff += (aff != lab5)
print(f"        parity form (b^d)&(a^b)&~c over all 32 five-cell neighbourhoods: {bad_par} errors")
print(f"        affine on 3 parities  (b^d)+(a^b)-c > 3/2        : {bad_aff} errors")
print(f"        => the label IS affine in 3 PARITY features; the parities are the nonlinearity")

# degree ladder: a logistic readout on the monomial lift of order k
def lift(bits, k):
    f = []
    for o in range(k+1):
        for m in itertools.combinations(range(4), o):
            p = 1
            for i in m: p *= bits[i]
            f.append(float(p))
    return f
bits_of = lambda t: tuple(int(v) for v in four(t))
print()
for k in (1, 2, 3):
    fk = logi([lift(bits_of(t), k) for t in TR], [lab(t) for t in TR])
    sk = {t: fk(lift(bits_of(t), k)) for t in VA}
    # AUC 1.0 is a RANKING statement on 201 observed rows. Exact representation is stronger:
    # check the sign on all 16 (a,b,c,d) patterns, which is what "the rule was learned" means.
    wrong = sum(1 for bits in tab if (fk(lift(bits, k)) > 0) != bool(tab[bits]))
    print(f"        logistic on monomial lift, order {k} ({len(lift(bits_of(TR[0]), k)):2d} features): "
          f"val={auc(sk,VA):.4f}  val|c_t=0={auc(sk,sub):.4f}   "
          f"exact on 16 patterns: {16-wrong}/16")
exact = {t: float(sum(anf[m] for m in anf if all(bits_of(t)[i] == 1 for i in m)) & 1) for t in VA}
ex_wrong = sum(1 for bits in tab
               if ((sum(anf[m] for m in anf if all(bits[i] == 1 for i in m)) & 1) != tab[bits]))
print(f"        exact ANF score (no learning at all)                 : "
      f"val={auc(exact,VA):.4f}  val|c_t=0={auc(exact,sub):.4f}   exact on 16 patterns: {16-ex_wrong}/16")
print(f"        => AUC 1.0 on 201 rows is NOT the same as representing the rule: an order-2 lift can")
print(f"           rank this sample perfectly while still being wrong on patterns it never saw.")