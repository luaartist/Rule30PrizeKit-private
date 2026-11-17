"""Check:
1. Reversed (right-to-left) D_inter_1..m DFA sizes and collar table for m=13, 15.
2. Whether R({1..13}) == Z_odd already (bi-infinite stabilization at m=13 vs m=15).
3. Perturbations of f = (1000)^inf: can finite local defects in (1000)^inf preserve 010-freeness in row 1
   and heal back to the (1000)^inf / (0000001)^inf ether, allowing arbitrary sparse non-periodic placement?
"""
from __future__ import annotations
import json
import time
from collections import deque
from pathlib import Path

from sofic import BAD5, min_dfa
from variants import R
from analyze_zodd import build_finite_word_pre_dfa, intersect_dfa, analyze_graph

OUT = Path(__file__).parent
BAD5_INT = {int(w, 2) for w in BAD5}


def reverse_dfa(dfa: dict[int, dict[int, int]], start: int) -> tuple[dict[int, dict[int, int]], int]:
    """Reverse a prefix-closed (all states accepting) DFA and determinize + minimize."""
    # Reverse transitions: every state is accepting, so initial set in reversed NFA is ALL states!
    # Wait: in D_inter, ALL reachable states are accepting (language is prefix-closed / factor-closed? Wait: check!)
    # Actually D_inter is NOT necessarily suffix-closed, wait: any subword of a locally admissible word IS locally admissible!
    # Yes! Because constraints are just "all 5-windows inside the word avoid BAD5 on odd rows".
    # So EVERY state is initial in NFA_rev, and `start` is the unique accepting state... wait:
    # if we just determinize subsets from `frozenset(dfa.keys())` and merge all accepting states, or track subset containing `start`!
    rev_edges = {s: {0: set(), 1: set()} for s in dfa}
    for u, mp in dfa.items():
        for b, v in mp.items():
            rev_edges[v][b].add(u)
    init = frozenset(dfa.keys())
    # Note: we want exact reversed language (accepting iff start in subset).
    # Determinize keeping exact subset -> accepting flag `start in S`
    seen = {init: 0}
    queue = deque([init])
    ndfa = {}
    acc = set()
    while queue:
        S = queue.popleft()
        sid = seen[S]
        if start in S:
            acc.add(sid)
        ndfa[sid] = {}
        for b in (0, 1):
            T = frozenset(u for v in S for u in rev_edges[v][b])
            if T:
                if T not in seen:
                    seen[T] = len(seen)
                    queue.append(T)
                ndfa[sid][b] = seen[T]
    # Note: because every state in original DFA is accepting, every prefix of rev word has `start`? Wait: NO!
    # Original DFA accepts w iff path from `start` on w exists.
    # Reversed DFA starts at `init = all states` and reads w^R; path ends at S containing `start` iff w^R reversed = w reaches some state from `start`!
    # Actually, since original is prefix-closed, if `start in S` at step k, is `start` in EVERY ancestor? Yes, `init` contains `start`, and backward from `T`... wait: just minimize with `acc`!
    # Let's Hopcroft-minimize (ndfa, 0, acc)
    P = [acc, set(ndfa.keys()) - acc]
    P = [p for p in P if p]
    while True:
        state_part = {s: i for i, part in enumerate(P) for s in part}
        new_P = []
        for part in P:
            groups = {}
            for s in part:
                sig = (s in acc, tuple(state_part.get(ndfa[s].get(b), -1) for b in (0, 1)))
                groups.setdefault(sig, set()).add(s)
            new_P.extend(groups.values())
        if len(new_P) == len(P):
            break
        P = new_P
    state_part = {s: i for i, part in enumerate(P) for s in part}
    m_dfa = {}
    m_acc = set()
    for i, part in enumerate(P):
        rep = next(iter(part))
        if rep in acc:
            m_acc.add(i)
        m_dfa[i] = {b: state_part[v] for b, v in ndfa[rep].items()}
    return m_dfa, state_part[0], m_acc


def step_ab(Dm2: int, Dm1: int, n: int, abit: int) -> int:
    mask = ((1 << (n + 1)) - 1) & ~1
    Y = ((Dm1 << 1) | (Dm2 << 2)) & (mask & ~3)
    Z = (abit << 1) ^ Y
    Dn = Z
    sh = 1
    while sh <= n:
        Dn ^= (Dn << sh)
        sh <<= 1
    return Dn & mask


def test_1000_defects():
    print("=== PART 3: Testing defects in f = (1000)^inf for non-periodic Y-survivors ===")
    # Base f_base(s) = 1 if s%4 == 0 else 0.
    # Let's run f_base up to s=40, see where Theta(f_base) has period 8 in D-state?
    # Note Dm2, Dm1 grow in width n, wait: in row 0, Theta(f_base) enters (0000001)^inf at k=10.
    # Try perturbing f_base around s=20..30 (change 1..4 bits in s=20..31, then resume 1000^inf)
    # and check if BAD5 EVER appears up to s=200!
    hits = []
    for base_s in [20, 21, 22, 23]:
        for width in range(1, 9):
            for pat in range(1, 1 << width):
                # XOR pat onto f_base[base_s .. base_s+width-1]
                Dm2, Dm1, last4 = 0, 0, 0
                ok = True
                for s in range(250):
                    b = 1 if s % 4 == 0 else 0
                    if base_s <= s < base_s + width:
                        b ^= (pat >> (s - base_s)) & 1
                    n1 = 2 * s + 1
                    D1 = step_ab(Dm2, Dm1, n1, 1)
                    b1 = (D1 >> n1) & 1
                    w5_1 = ((last4 << 1) | b1) & 31
                    if n1 >= 4 and w5_1 in BAD5_INT:
                        ok = False; break
                    last4 = w5_1 & 15
                    n2 = 2 * s + 2
                    D2 = step_ab(Dm1, D1, n2, b)
                    b2 = (D2 >> n2) & 1
                    w5_2 = ((last4 << 1) | b2) & 31
                    if n2 >= 4 and w5_2 in BAD5_INT:
                        ok = False; break
                    last4 = w5_2 & 15
                    Dm2, Dm1 = D1, D2
                if ok:
                    hits.append((base_s, width, bin(pat)))
                    if len(hits) <= 10:
                        print(f"  SURVIVED s<=250: base_s={base_s}, width={width}, xor={bin(pat)}")
    print(f"Total defect patterns surviving s<=250: {len(hits)}")

    # ALSO test greedy survival from s=0: pick f_1, f_2, ... check if a BOUNDED-WINDOW / SMALL DFA strategy works,
    # OR check if any `no_00_no_11111` or `unconstrained` greedy branch has periodic or recognizable structure!
    return hits


def main():
    t0 = time.time()
    print("=== PART 1: R({1..13}) vs R({1..15}) ===")
    G13 = R([1, 3, 5, 7, 9, 11, 13])
    G15 = R([1, 3, 5, 7, 9, 11, 13, 15])
    r13 = analyze_graph("R_1_13", G13)
    r15 = analyze_graph("R_1_15", G15)
    print(f"R({{1..13}}): rr={r13['rr_states']}, stab_len={r13['stabilized_word_length']}, stab_cnt={r13['stabilized_word_count']}, "
          f"sccs={r13['num_sccs']}, inter={len(r13['inter_scc_edges'])}, conn={r13['connecting_word_count']}")
    print(f"R({{1..15}}): rr={r15['rr_states']}, stab_len={r15['stabilized_word_length']}, stab_cnt={r15['stabilized_word_count']}, "
          f"sccs={r15['num_sccs']}, inter={len(r15['inter_scc_edges'])}, conn={r15['connecting_word_count']}")

    print("\n=== PART 2: Reversed D_inter_1..m sizes ===")
    D0 = {0: {0: 1, 1: 0}, 1: {0: 1, 1: 2}, 2: {1: 0}}
    D1, st1 = build_finite_word_pre_dfa(D0, 0)
    D_inter, st_inter = D1, st1
    for m in range(1, 16, 2):
        if m > 1:
            Dt, stt = build_finite_word_pre_dfa(D_inter, st_inter)
            Dt2, stt2 = build_finite_word_pre_dfa(Dt, stt)
            D_inter, st_inter = intersect_dfa(D1, st1, Dt2, stt2)
        rm, rst, racc = reverse_dfa(D_inter, st_inter)
        print(f"  m={m:2d}: fwd_min={len(D_inter):4d}, rev_min={len(rm):4d} (acc={len(racc)})", flush=True)

    hits = test_1000_defects()
    print(f"\nDone in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
