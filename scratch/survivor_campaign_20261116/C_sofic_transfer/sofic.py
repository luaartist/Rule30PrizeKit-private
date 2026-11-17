"""Approach C: symbolic-dynamics transfer.

Local map (from zrow_succ, Rule30ZeroBoundary.lean:78):
  zrow L (t+1) (k+1) = xor (zrow L t (k+2)) (zrow L t (k+1) || zrow L t k),   zrow L t 0 = false.
So with x = row t (x(0) = false):  F(x)(j) = x(j+1) xor (x(j) or x(j-1))   for j >= 1.
Reading x in increasing depth with (a,b,c) = (x(j-1), x(j), x(j+1)):  out = c xor (a or b).

Task 1: Y = F^{-1}(010-free) is an SFT with forbidden 5-blocks of x:
  row1 has 010 at depths K+1..K+3  <=>  row0 window x(K..K+4) in BAD5.
Task 2: Z_M = { x : F^m x is 010-free for m = 0..M }, iterate Z_{M} = A ∩ F^{-1}(Z_{M-1})
  as right-resolving labelled graphs, trim (bi-infinite) + minimise; detect stabilisation.
"""
from __future__ import annotations
import json, sys, time
from itertools import product
from pathlib import Path

OUT = Path(__file__).parent

def Fout(a, b, c):
    return c ^ (a | b)

# ---------------- Task 1 -----------------
BAD5 = []
for w in product((0, 1), repeat=5):
    o = [Fout(w[i], w[i + 1], w[i + 2]) for i in range(3)]
    if o == [0, 1, 0]:
        BAD5.append("".join(map(str, w)))

def ground_truth(S_MAX):
    row = 1; u = []
    for t in range(2 * S_MAX):
        nxt = (row << 1) ^ (row | (row >> 1)); nxt &= ~1
        if (t + 1) % 2 == 0: nxt |= 1
        row = nxt
        if (t + 1) % 2 == 1: u.append((row >> 1) & 1)
    T = 2 * S_MAX
    a_bits = 0
    for t in range(T):
        a_bits |= (1 if t % 2 == 0 else 1 - u[t // 2]) << t
    K_MAX = T - 2
    Wp, Wc = 0, a_bits
    psi = [0, a_bits & 1]; row1 = [0, (a_bits >> 1) & 1]
    for k in range(2, K_MAX + 1):
        Wn = (Wc >> 1) ^ (Wc | Wp); Wp, Wc = Wc, Wn
        psi.append(Wc & 1); row1.append((Wc >> 1) & 1)
    return u, psi, row1

def task1(S_MAX=20000):
    u, psi, row1 = ground_truth(S_MAX)
    K = len(psi) - 1
    # F(row0) vs recon row1
    mism_F = 0
    for j in range(1, K):
        xm1 = psi[j - 1] if j >= 1 else 0
        if Fout(xm1, psi[j], psi[j + 1]) != row1[j]: mism_F += 1
    bad = set(BAD5)
    occ_row1 = [k for k in range(0, K - 4) if (row1[k + 1], row1[k + 2], row1[k + 3]) == (0, 1, 0)]
    occ_row0 = [k for k in range(0, K - 4) if "".join(map(str, psi[k:k + 5])) in bad]
    return {"depth": K, "F_vs_recon_row1_mismatches": mism_F, "checked_depths": K - 1,
            "row1_010_count": len(occ_row1), "row0_BAD5_count": len(occ_row0),
            "occurrence_sets_equal": occ_row1 == occ_row0,
            "first_occ": occ_row1[:10]}, psi, row1

# ---------------- automata -----------------
# graph: dict state -> {label: state}; right-resolving.
def trim(G):
    """keep states lying on bi-infinite paths."""
    alive = set(G)
    changed = True
    while changed:
        changed = False
        # need an out-edge to alive and an in-edge from alive
        has_in = set()
        for s in alive:
            for l, t in G[s].items():
                if t in alive: has_in.add(t)
        new = set()
        for s in alive:
            if s in has_in and any(t in alive for t in G[s].values()):
                new.add(s)
        if new != alive:
            alive = new; changed = True
    return {s: {l: t for l, t in G[s].items() if t in alive} for s in alive}

def minimize(G):
    """Merge states with equal follower sets (Moore refinement; missing edge = dead)."""
    states = list(G)
    part = {s: 0 for s in states}
    nparts = 1
    while True:
        sig = {}
        newpart = {}
        for s in states:
            key = (part[s], tuple(part[G[s][l]] if l in G[s] else -1 for l in (0, 1)))
            if key not in sig: sig[key] = len(sig)
            newpart[s] = sig[key]
        if len(sig) == nparts:
            part = newpart; break
        part, nparts = newpart, len(sig)
    H = {}
    for s in states:
        p = part[s]
        if p not in H:
            H[p] = {l: part[t] for l, t in G[s].items()}
    return H

def relabel(G):
    idx = {s: i for i, s in enumerate(sorted(G, key=repr))}
    return {idx[s]: {l: idx[t] for l, t in G[s].items()} for s in G}

def preimage_and_A(G):
    """Graph for A ∩ F^{-1}(L(G)), A = 010-free. States (g, a, b)."""
    H = {}
    for g in G:
        for a in (0, 1):
            for b in (0, 1):
                H[(g, a, b)] = {}
    for (g, a, b) in H:
        for c in (0, 1):
            if (a, b, c) == (0, 1, 0): continue
            o = Fout(a, b, c)
            if o in G[g]:
                H[(g, a, b)][c] = (G[g][o], b, c)
    return H

def factor_dfa(G):
    """Subset construction from all states: DFA of the factor language (all states accepting)."""
    start = frozenset(G)
    D = {}; stack = [start]
    while stack:
        S = stack.pop()
        if S in D: continue
        D[S] = {}
        for l in (0, 1):
            T = frozenset(G[s][l] for s in S if l in G[s])
            if T:
                D[S][l] = T; stack.append(T)
    return D, start

def min_dfa(D, start):
    states = list(D)
    part = {s: 0 for s in states}; n = 1
    while True:
        sig = {}; newpart = {}
        for s in states:
            key = (part[s], tuple(part[D[s][l]] if l in D[s] else -1 for l in (0, 1)))
            if key not in sig: sig[key] = len(sig)
            newpart[s] = sig[key]
        if len(sig) == n: part = newpart; break
        part, n = newpart, len(sig)
    H = {}
    for s in states:
        H.setdefault(part[s], {l: part[t] for l, t in D[s].items()})
    return H, part[start]

def canon(H, start):
    """canonical form of a DFA by BFS numbering from start."""
    order = {start: 0}; q = [start]; i = 0
    while i < len(q):
        s = q[i]; i += 1
        for l in (0, 1):
            if l in H[s] and H[s][l] not in order:
                order[H[s][l]] = len(order); q.append(H[s][l])
    return tuple(tuple(order[H[s][l]] if l in H[s] else -1 for l in (0, 1)) for s in q)

def count_words(G, n):
    """number of factors of length n via factor DFA counts (paths from start)."""
    D, st = factor_dfa(G)
    cnt = {st: 1}; res = [1]
    for _ in range(n):
        nc = {}
        for s, c in cnt.items():
            for l, t in D[s].items(): nc[t] = nc.get(t, 0) + c
        cnt = nc; res.append(sum(nc.values()))
    return res

def cycles(G, maxlen=12):
    """all periodic words (primitive, up to rotation) of length <= maxlen realised in G."""
    found = set()
    for p in range(1, maxlen + 1):
        for w in product((0, 1), repeat=p):
            # primitive & lexicographically minimal rotation
            rots = [w[i:] + w[:i] for i in range(p)]
            if w != min(rots): continue
            if any(p % d == 0 and w == w[:d] * (p // d) for d in range(1, p)): continue
            # exists state s with closed walk labelled w
            for s in G:
                t = s; ok = True
                for l in w:
                    if l not in G[t]: ok = False; break
                    t = G[t][l]
                if ok and t == s:
                    found.add("".join(map(str, w))); break
    return sorted(found, key=lambda x: (len(x), x))

def task2(MMAX=40):
    # Z_0 = A (010-free): states = last two symbols
    A = {}
    for a in (0, 1):
        for b in (0, 1):
            A[(a, b)] = {c: (b, c) for c in (0, 1) if (a, b, c) != (0, 1, 0)}
    G = relabel(minimize(trim(A)))
    hist = []
    prev_canon = None
    for M in range(0, MMAX + 1):
        D, st = factor_dfa(G)
        Hm, s0 = min_dfa(D, st)
        cf = canon(Hm, s0)
        rec = {"M": M, "rr_states": len(G), "factor_min_dfa_states": len(Hm),
               "words_len_1_12": count_words(G, 12)[1:]}
        hist.append(rec)
        print(json.dumps(rec), flush=True)
        if prev_canon is not None and cf == prev_canon:
            rec["stabilized"] = True
            return hist, G, M
        prev_canon = cf
        G = relabel(minimize(trim(preimage_and_A(G))))
        if len(G) == 0:
            hist.append({"M": M + 1, "rr_states": 0, "empty": True})
            return hist, G, M + 1
    return hist, G, None

if __name__ == "__main__":
    S = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    t0 = time.time()
    print("BAD5 =", BAD5, flush=True)
    r1, psi, row1 = task1(S)
    print(json.dumps(r1), flush=True)
    hist, G, Mst = task2(int(sys.argv[2]) if len(sys.argv) > 2 else 30)
    cyc = cycles(G, 12) if G else []
    out = {"F": "F(x)(j) = x(j+1) xor (x(j) or x(j-1)), x(0)=0 (zrow_succ)",
           "BAD5_row0_windows_forcing_row1_010": BAD5, "task1": r1,
           "task2_history": hist, "stabilized_at_M": Mst,
           "Z_graph": {str(k): {str(l): t for l, t in v.items()} for k, v in G.items()},
           "Z_periodic_words_len_le_12": cyc, "seconds": round(time.time() - t0, 1)}
    (OUT / "sofic_results.json").write_text(json.dumps(out, indent=1))
    print("stabilized_at", Mst, "Z states", len(G), "cycles", cyc)
