#!/usr/bin/env python3
"""Step 3: killer-invariant extraction.
 (a) deepest survivors per (P, Delta) from sweep_P_results.json (+ P=2 odd reference),
 (b) UNSAT core over the stage constraints at S*+1 (CaDiCaL assumptions),
 (c) triadic pattern (p, q, r) of the cell that dies at stage S*  [cell = p ^ (q|r)],
 (d) algebraic front identity check, (e) decision-tree/forest on local windows with
     leave-one-P-out / leave-one-Delta-out evaluation.
Writes killer_report.json and prints a summary."""
import json, sys, random, collections, threading
import numpy as np
import generalp as G
import breeder as B
from pysat.solvers import Cadical153

sys.setrecursionlimit(1000000)


def core_at(col0, n, delta, S, mode):
    """returns list of (s,j) in an UNSAT core for S stages (None if SAT)."""
    e, lits = G.build(col0, n, delta, S, mode, assume_lits=True)
    sol = Cadical153(bootstrap_with=e.clauses)
    ok = sol.solve(assumptions=[a for _, a in lits])
    if ok:
        sol.delete()
        return None
    core = set(sol.get_core())
    sol.delete()
    return [k for k, a in lits if a in core]


def best_carrier(col0, n, delta, S, mode):
    ok, model, e = G.solve(col0, n, delta, S, mode, want_model=True)
    if not ok:
        return None
    M = 2 * n + delta
    L = M + 2 * (S + 3) + 4
    return G.model_to_b(model, n, L, mode)


def triad(C, d, r):
    """(p,q,rr,out) for cell C[d](r):  p=C[d-1](r+1), q=C[d-1](r), rr=C[d-2](r)"""
    bit = lambda dd, t: (C[dd] >> t) & 1
    if d >= 2:
        return (bit(d - 1, r + 1), bit(d - 1, r), bit(d - 2, r), bit(d, r))
    return None


def analyse_config(col0, n, delta, mode, S):
    """S = max survival (SAT). Build the deepest carrier and examine the death at stage S."""
    M = 2 * n + delta
    out = dict(P=len(col0), col0="".join(map(str, col0)), n=n, delta=delta, mode=mode, S=S)
    if S == 0:
        b = 1 << (2 * n + 1)
    else:
        b = best_carrier(col0, n, delta, S, mode)
    # extend the carrier with the all-zero tail only to *evaluate death*; SAT says every extension dies at S
    L = M + 2 * (S + 3) + 4
    C = G.columns(col0, b, L, M + S + 2)
    d = M + S
    cells = {}
    for j in (0, 1):
        r = S + j
        cells[j] = (triad(C, d, r), (C[d] >> r) & 1)
    out["death_cells"] = {str(j): dict(triad=cells[j][0], val=cells[j][1]) for j in cells}
    core = core_at(col0, n, delta, S + 1, mode)
    out["core"] = core
    out["core_size"] = None if core is None else len(core)
    return out


# ---------------- window dataset for the tree
KW, MW = 4, 6   # window: columns d-0..d-3, times s .. s+5


def window_feats(C, M, s):
    f = []
    for k in range(KW):
        for m in range(MW):
            f.append((C[M + s - k] >> (s + m)) & 1)
    return f


def build_dataset(configs, rnd, per_cfg=400):
    X, Y1, Y2, Y3, GP, GD = [], [], [], [], [], []
    for col0, mode, delta, n in configs:
        M = 2 * n + delta
        samples = []
        B.breed(col0, n, delta, mode, Smax=14, pop=200, gens=8, seed=rnd.randrange(10**6), log_samples=samples)
        Smax = 14
        K = (delta + 2 * Smax + 8) if mode == "dense" else (delta + 2 * Smax + 8) // 2 + 4
        gens = [g for _, g in samples]
        gens += [B.grammar_random(K, rnd) for _ in range(100)]
        rnd.shuffle(gens)
        for g in gens[:per_cfg]:
            L = M + 2 * Smax + 12
            b = G.carrier_to_b(g, n, mode, L)
            C = G.columns(col0, b, L, M + Smax + 4)
            # survival stage
            st = 0
            while st < Smax and (C[M + st] >> st) & 1 and (C[M + st] >> (st + 1)) & 1:
                st += 1
            for s in range(0, min(st, Smax - 4)):   # stage s holds
                X.append(window_feats(C, M, s))
                Y1.append(int(st >= s + 2))
                Y2.append(int(st >= s + 3))
                Y3.append(int(st >= s + 4))
                GP.append(len(col0) if mode == "dense" else 2)
                GD.append(delta)
    return np.array(X), np.array(Y1), np.array(Y2), np.array(Y3), np.array(GP), np.array(GD)


def front_identity_check(configs, rnd, trials=300):
    """If stage s holds then C[M+s+1](s+1) == 1 - C[M+s](s+2)  (q=1 forced), and, when that cell is 1
       (so q=C[M+s](s+2)=0), C[M+s+1](s+2) == C[M+s](s+3) ^ C[M+s-1](s+2). Exact algebra: 0 violations expected."""
    bad = tot = 0
    for col0, mode, delta, n in configs:
        M = 2 * n + delta
        K = (delta + 40) if mode == "dense" else (delta + 40) // 2 + 4
        for _ in range(trials // len(configs) + 1):
            g = B.grammar_random(K, rnd)
            L = M + 60
            b = G.carrier_to_b(g, n, mode, L)
            C = G.columns(col0, b, L, M + 20)
            for s in range(1, 15):
                if (C[M + s] >> s) & 1 and (C[M + s] >> (s + 1)) & 1:
                    tot += 1
                    a1 = (C[M + s + 1] >> (s + 1)) & 1
                    a2 = (C[M + s + 1] >> (s + 2)) & 1
                    x1 = 1 - ((C[M + s] >> (s + 2)) & 1)
                    x2 = ((C[M + s] >> (s + 3)) & 1) ^ ((C[M + s - 1] >> (s + 2)) & 1)
                    if a1 != x1 or (a1 == 1 and a2 != x2):
                        bad += 1
    return bad, tot


def main():
    res = json.load(open("sweep_P_results.json"))
    best = {}
    for col0, mode, delta, n, s in res:
        key = (len(col0) if mode == "dense" else "2odd", delta)
        if key not in best or s > best[key][0]:
            best[key] = (s, col0, mode, n)
    report = dict(best_by_P_delta=[], analyses=[])
    print("P  delta  maxS  col0  n")
    for key in sorted(best, key=lambda k: (str(k[0]).zfill(5), k[1])):
        s, col0, mode, n = best[key]
        print(key[0], key[1], s, "".join(map(str, col0)), n)
        report["best_by_P_delta"].append(dict(P=key[0], delta=key[1], S=s, col0="".join(map(str, col0)), n=n))
    # (b,c) deepest-per-key analysis
    tri = collections.defaultdict(collections.Counter)
    for key, (s, col0, mode, n) in best.items():
        a = analyse_config(col0, n, key[1], mode, s)
        report["analyses"].append(a)
        for j, dc in a["death_cells"].items():
            if dc["triad"] and dc["val"] == 0:
                tri[(key[0])][(j, tuple(dc["triad"][:3]))] += 1
    report["death_triads_by_P"] = {str(k): {f"j{j}:{t}": c for (j, t), c in v.items()} for k, v in tri.items()}
    allc = collections.Counter()
    for v in tri.values():
        allc.update(v)
    print("death triads (j, (p,q,r)) pooled over P,Delta:", dict(allc))
    cs = [a["core_size"] for a in report["analyses"] if a["core_size"] is not None]
    print("UNSAT core sizes (stage constraints) among S*+1 cores: min/median/max", min(cs), int(np.median(cs)), max(cs), "of", "S*+1 stages x2")
    json.dump(report, open("killer_report.json", "w"), indent=1)

    # (d) algebra check
    rnd = random.Random(11)
    cfgs = [([1, 0], "odd", 5, 7), ([1, 0, 0], "dense", 8, 4), ([1, 1, 0, 1], "dense", 10, 5),
            ([1, 0, 1, 1, 0, 0, 1], "dense", 5, 3)]
    print("front identity violations/total:", front_identity_check(cfgs, rnd))

    # (e) tree/forest across P and Delta
    from sklearn.tree import DecisionTreeClassifier
    from sklearn.ensemble import RandomForestClassifier
    from sklearn.metrics import balanced_accuracy_score
    tcfgs = []
    Ps = [2, 3, 4, 5, 6, 8, 12, 16]
    for P in Ps:
        for dl in (5, 8, 10):
            for nn in (2, 3, 4):
                if P == 2:
                    tcfgs.append(([1, 0], "odd", dl, nn))
                else:
                    for _ in range(2):
                        while True:
                            v = rnd.randrange(1, 2 ** P)
                            c = [(v >> i) & 1 for i in range(P)]
                            if any(c) and not all(c):
                                break
                        tcfgs.append((c, "dense", dl, nn))
    X, Y1, Y2, Y3, GP, GD = build_dataset(tcfgs, rnd)
    print("dataset", X.shape, "pos rates h1/h2/h3:", Y1.mean().round(3), Y2.mean().round(3), Y3.mean().round(3))
    out = {}
    for name, Y in (("survive>=+1more stage", Y1), ("survive>=+2more", Y2), ("survive>=+3more", Y3)):
        rows = []
        for grp_name, grp in (("P", GP), ("Delta", GD)):
            for g in sorted(set(grp)):
                te = grp == g
                tr = ~te
                if te.sum() < 30 or len(set(Y[tr])) < 2 or len(set(Y[te])) < 2:
                    continue
                dt = DecisionTreeClassifier(max_depth=6, class_weight="balanced", random_state=0).fit(X[tr], Y[tr])
                rf = RandomForestClassifier(n_estimators=100, max_depth=8, class_weight="balanced", random_state=0, n_jobs=-1).fit(X[tr], Y[tr])
                rows.append((grp_name, int(g), int(te.sum()),
                             round(balanced_accuracy_score(Y[te], dt.predict(X[te])), 3),
                             round(balanced_accuracy_score(Y[te], rf.predict(X[te])), 3)))
        print("\n==", name, "(held-out group; balanced acc: tree, forest; chance=0.5)")
        for r in rows:
            print("  heldout", r[0], r[1], "n=", r[2], "tree", r[3], "forest", r[4])
        out[name] = rows
    # in-distribution tree rules for h=1
    dt = DecisionTreeClassifier(max_depth=4, class_weight="balanced", random_state=0).fit(X, Y1)
    from sklearn.tree import export_text
    names = [f"C[M+s-{k}](s+{m})" for k in range(KW) for m in range(MW)]
    print("\nTop rules (h=+1, all data):\n", export_text(dt, feature_names=names))
    imp = sorted(zip(names, dt.feature_importances_), key=lambda x: -x[1])[:6]
    print("top features:", [(a, round(b, 3)) for a, b in imp])
    report["tree_eval"] = out
    json.dump(report, open("killer_report.json", "w"), indent=1)


if __name__ == "__main__":
    main()
