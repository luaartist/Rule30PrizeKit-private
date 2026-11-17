"""Variants of the rigidity computation: which sets of rows S, all eventually 010-free, force rigidity?

R(S) = { x : F^m x is 010-free for all m in S }.  Computed by backward composition:
  G := A (010-free) for the largest m in S; then for m going down: G := F^{-1}(G), and ∩ A if m in S.
Reports factor-language counts of R(S) and periodic words; entropy estimate.
"""
import json, sys, math
from sofic import (Fout, trim, minimize, relabel, factor_dfa, min_dfa, canon, count_words, cycles)

def pre(G, inter_A):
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
    return relabel(minimize(trim(H)))

A = {}
for a in (0, 1):
    for b in (0, 1):
        A[(a, b)] = {c: (b, c) for c in (0, 1) if (a, b, c) != (0, 1, 0)}
A = relabel(minimize(trim(A)))

def R(S):
    S = sorted(set(S))
    G = A
    for m in range(S[-1] - 1, -1, -1):
        G = pre(G, m in S)
        if not G:
            break
    return G

def entropy(G, n=40):
    c = count_words(G, n)
    return round(math.log2(c[n] / c[n - 1]), 5) if c[n - 1] else 0.0

def info(name, S):
    G = R(S)
    D, st = factor_dfa(G)
    Hm, s0 = min_dfa(D, st)
    rec = {"name": name, "S": sorted(S), "rr_states": len(G), "factor_min_dfa_states": len(Hm),
           "words_len_1_16": count_words(G, 16)[1:] if G else [], "entropy_bits_est": entropy(G) if G else 0,
           "periodic_words_le_10": cycles(G, 10) if G else []}
    print(json.dumps(rec), flush=True)
    return rec

if __name__ == "__main__":
    out = []
    out.append(info("row1_only (Y)", [1]))
    out.append(info("row0_and_row1", [0, 1]))
    for M in range(1, 9):
        out.append(info(f"odd_rows_1..{2*M+1}", list(range(1, 2 * M + 2, 2))))
    for M in range(1, 9):
        out.append(info(f"even_rows_0..{2*M}", list(range(0, 2 * M + 1, 2))))
    for M in range(1, 7):
        out.append(info(f"rows_1..{M+1}", list(range(1, M + 2))))
    json.dump(out, open("variants_results.json", "w"), indent=1)
