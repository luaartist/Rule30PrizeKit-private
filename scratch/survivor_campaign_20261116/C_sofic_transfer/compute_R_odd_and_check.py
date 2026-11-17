"""Compute exact finite-window forcing radius R0 for Z_ge1 and Z_odd using right-only-trimmed
untrimmed-left automata, and verify the periodic tiling of f0 = (1000)^inf for Lean formalization.
"""
import json, time
from pathlib import Path
from sofic import Fout, minimize, relabel, trim
from variants import R

OUT = Path(__file__).parent

def trim_right_only(G):
    alive = set(G)
    changed = True
    while changed:
        changed = False
        new = {s for s in alive if any(t in alive for t in G[s].values())}
        if new != alive:
            alive = new
            changed = True
    return {s: {l: t for l, t in G[s].items() if t in alive} for s in alive}

def pre_finite(G, inter_A):
    """Preimage graph for FINITE words (do not trim left, do not even trim dead-end right yet
    Wait: for finite words of fixed length, we shouldn't trim right until checking!).
    Instead, add a sink/start? Wait: in A, ANY 2-bit prefix (a,b) is allowed!"""
    H = {}
    for g in G:
        for a in (0, 1):
            for b in (0, 1):
                d = {}
                for c in (0, 1):
                    if inter_A and (a, b, c) == (0, 1, 0):
                        continue
                    o = Fout(a, b, c)
                    if o in G[g]:
                        d[c] = (G[g][o], b, c)
                H[(g, a, b)] = d
    return H

#Wait: how does A accept ALL 010-free finite words?
# States of A_fin = { (), (0,), (1,), (0,0), (0,1), (1,0), (1,1) }!
# Wait: better! Represent finite-word checking directly via NFA/DFA!
# For finite word w[0..N-1] of length >= 2*m + 3:
# At step m -> m+1: F(w) has length len(w) - 2!
# Specifically, if G_fin accepts words v of length L >= 2 iff v avoids 010 for all S' rows:
# Wait: for S_rows = [1, 3, ..., 15]:
# Let's define DFA D_m accepting finite words w (of length >= 2*m) such that for all s in S_rows with s <= m,
# F^s(w) has no 010!
#Wait: we can't build D_{15} naively if it blows up, EXCEPT if we minimize D_m at each step?
# No, for a FIXED length N = L0 + 2*R0, let's check how big the minimized DFA for "all words w where F^s(w) has no 010 for s in S" is!
# Start at the TOP row m = max(S):
# Language L_top = { u in {0,1}^* : u has no 010 }!
# Its minimal DFA has 4 states: start/safe (''), saw0 ('0'), saw01 ('01'), DEAD! (Wait: without DEAD, 3 states: '', '0', '01', wait: '' on 0->'0', on 1->''; '0' on 0->'0', on 1->'01'; '01' on 1->'', on 0->DEAD!)
# Now, given a DFA D (with initial state q0, all non-dead states accepting) for a language L of words:
# What is the DFA for F^{-1}(L)?
# Reading w[0], w[1], w[2], ...:
# - after 0 bits: state (q0, None, None)
# - after 1 bit w[0]: state (q0, None, w[0])
# - after 2 bits w[0], w[1]: state (q0, w[0], w[1])
# - after >= 3 bits, on bit c: output o = Fout(a, b, c), advance q -> D[q][o]!
# Wait: AND if we ALSO want w in A (010-free), reject if (a,b,c) == (0,1,0)!
# THIS GIVES THE **EXACT** DFA FOR FINITE WORDS { w : ∀ s in S, F^s(w) has no 010 }!!
# And we can MINIMIZE this DFA at every step (merging unreachable/dead states and Hopcroft/Moore)!
# Let's see how large this minimized DFA is for S = [1,3,...,15]!!

def build_finite_dfa_and_min(S_rows):
    S_set = set(S_rows)
    max_m = max(S_rows)
    # Start with m = max_m: DFA for 010-free (since max_m in S_set)
    # States: 0=init/after1, 1=after0, 2=after01. Missing edge = dead!
    D = {0: {0: 1, 1: 0}, 1: {0: 1, 1: 2}, 2: {1: 0}}
    q0 = 0
    for m in range(max_m - 1, -1, -1):
        inter_A = (m in S_set)
        # Build NFA/DFA for preimage (possibly intersecting with A)
        # States: (q, a, b) where a, b in {None, 0, 1}, only reachable from (q0, None, None)
        start = (q0, None, None)
        H = {}
        stack = [start]
        while stack:
            st = stack.pop()
            if st in H:
                continue
            q, a, b = st
            d = {}
            for c in (0, 1):
                if a is None:
                    # reading 1st bit (b was None) or 2nd bit (a is None, b is bit)
                    nst = (q, b, c)
                    d[c] = nst
                    if nst not in H:
                        stack.append(nst)
                else:
                    if inter_A and (a, b, c) == (0, 1, 0):
                        continue
                    o = Fout(a, b, c)
                    if o in D[q]:
                        nst = (D[q][o], b, c)
                        d[c] = nst
                        if nst not in H:
                            stack.append(nst)
            H[st] = d
        # Minimize DFA H (all states in H are accepting!)
        states = list(H)
        part = {s: 0 for s in states}
        nparts = 1
        while True:
            sig = {}
            newpart = {}
            for s in states:
                key = (part[s], tuple(part[H[s][l]] if l in H[s] else -1 for l in (0, 1)))
                if key not in sig:
                    sig[key] = len(sig)
                newpart[s] = sig[key]
            if len(sig) == nparts:
                part = newpart
                break
            part, nparts = newpart, len(sig)
        D_new = {}
        for s in states:
            p = part[s]
            if p not in D_new:
                D_new[p] = {l: part[t] for l, t in H[s].items()}
        D = D_new
        q0 = part[start]
        print(f"  after m={m:2d} (inter_A={str(inter_A):5s}): minimized finite-word DFA has {len(D)} states")
    return D, q0

def find_R0_from_finite_dfa(D, q0, G_bi, L0, max_R=35):
    """Find smallest R0 such that for every word w of length L0 + 2*R0 accepted by (D, q0),
    its center L0-subword w[R0 : R0 + L0] is in L_{L0}(G_bi)."""
    allowed = set()
    for s in G_bi:
        cur = [(s, "")]
        for _ in range(L0):
            cur = [(v, w + str(l)) for u, w in cur for l, v in G_bi[u].items()]
        for _, w in cur:
            allowed.add(w)
    # Run BFS along length i = 0 .. L0 + 2*max_R - 1?
    # Better: compute for each R0 = 1 .. max_R, reachable states after R0 steps from q0,
    # then read L0 bits tracking (state, L0_word), then check if state can survive R0 more steps!
    # Wait: even simpler! Precompute set of states `can_survive[r]` = states q from which SOME word of length r is accepted!
    can_survive = {0: set(D)}
    for r in range(1, max_R + 1):
        prev = can_survive[r - 1]
        can_survive[r] = {q for q in D if any(t in prev for t in D[q].values())}
    # Compute reachable states `reach[r]` at distance r from q0:
    reach = {0: {q0}}
    for r in range(1, max_R + 1):
        reach[r] = {D[q][l] for q in reach[r - 1] for l in D[q]}
    # Now for each R0, from reach[R0], collect all L0-words leading into can_survive[R0]!
    for R0 in range(1, max_R + 1):
        cur = {(q, "") for q in reach[R0]}
        for _ in range(L0):
            nxt = set()
            for q, w in cur:
                for l, nq in D[q].items():
                    nxt.add((nq, w + str(l)))
            cur = nxt
        bad = sorted({w for nq, w in cur if nq in can_survive[R0]} - allowed)
        print(f"  R0={R0:2d}: bad_center_words={len(bad)}")
        if not bad:
            return R0
    return None

if __name__ == "__main__":
    t0 = time.time()
    print("=== Exact finite-word DFA & R0 for Z_ge1 [1,2,3,4,5] ===")
    D_ge1, q0_ge1 = build_finite_dfa_and_min([1, 2, 3, 4, 5])
    G_ge1 = R([1, 2, 3, 4, 5])
    R_ge1 = find_R0_from_finite_dfa(D_ge1, q0_ge1, G_ge1, L0=7, max_R=25)
    print("R_ge1 =", R_ge1)

    print("\n=== Exact finite-word DFA & R0 for Z_odd [1,3,5,7,9,11,13,15] ===")
    D_odd, q0_odd = build_finite_dfa_and_min([1, 3, 5, 7, 9, 11, 13, 15])
    G_odd = R([1, 3, 5, 7, 9, 11, 13, 15])
    R_odd = find_R0_from_finite_dfa(D_odd, q0_odd, G_odd, L0=12, max_R=35)
    print("R_odd =", R_odd)

    # Also verify f0 = (1000)^inf tiling details
    print("\n=== Verify f0=(1000)^inf 8x7 periodic table ===")
    pat = [1, 0, 0, 0]
    a = [1 if t % 2 == 0 else pat[(t // 2) % 4] for t in range(80)]
    recon = [[False] * 80 for _ in range(40)]
    for t in range(80): recon[1][t] = bool(a[t])
    for k in range(2, 40):
        for t in range(80 - k):
            recon[k][t] = recon[k-1][t+1] ^ (recon[k-1][t] or recon[k-2][t])
    for t in range(16):
        s = "".join("1" if recon[k][t] else "0" for k in range(32))
        print(f"  t={t:2d}: {s}")

    out = {"R_ge1": R_ge1, "D_ge1_states": len(D_ge1), "R_odd": R_odd, "D_odd_states": len(D_odd), "seconds": round(time.time() - t0, 2)}
    (OUT / "R_odd_results.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
