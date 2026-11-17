"""Complete analysis of Z_odd = R({1,3,5,7,9,11,13,15}), Z, and R({1,...,7}):
- SCC decomposition, all simple cycles (any length), transient/connecting words
- Reconciling exact word counts (76 for Z_odd, 7 for Z, 15 for R(1..7))
- Action of F and F^2 on Z_odd (which cycles/paths survive in even rows / infinite iterates)
- Exact SFT order and finite-collar property (when a finite window avoiding BAD5 on odd rows 1..15
  must land in Z_odd)
- Compatibility with InX (Theta f) and {3,5} gap-law constraints.
"""
from __future__ import annotations
import json
from collections import defaultdict, deque
from itertools import product
from pathlib import Path

from sofic import Fout, trim, minimize, relabel, factor_dfa, min_dfa, count_words
from variants import R, pre, A

OUT = Path(__file__).parent


def sccs(G):
    """Tarjan's SCC algorithm returning list of SCCs in reverse topological order."""
    index = 0
    indices = {}
    lowlink = {}
    stack = []
    on_stack = set()
    res = []

    # Iterative Tarjan to avoid recursion limit on 76+ nodes
    for start in sorted(G):
        if start in indices:
            continue
        call_stack = [(start, iter(sorted(G[start].items())), True)]
        while call_stack:
            v, it, first = call_stack[-1]
            if first:
                indices[v] = lowlink[v] = index
                index += 1
                stack.append(v)
                on_stack.add(v)
                call_stack[-1] = (v, it, False)
            try:
                _, w = next(it)
                if w not in indices:
                    call_stack.append((w, iter(sorted(G[w].items())), True))
                elif w in on_stack:
                    lowlink[v] = min(lowlink[v], indices[w])
            except StopIteration:
                if lowlink[v] == indices[v]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack.remove(w)
                        comp.append(w)
                        if w == v:
                            break
                    res.append(sorted(comp))
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    lowlink[parent] = min(lowlink[parent], lowlink[v])
    return res


def min_rotation(s: str) -> str:
    rots = [s[i:] + s[:i] for i in range(len(s))]
    return min(rots)


def is_primitive(s: str) -> bool:
    n = len(s)
    return not any(n % d == 0 and s == s[:d] * (n // d) for d in range(1, n))


def analyze_graph(name: str, G: dict):
    comps = sccs(G)
    # Classify SCCs: cyclic vs singleton without self-loop
    cyclic_sccs = []
    transient_nodes = []
    for c in comps:
        if len(c) > 1:
            cyclic_sccs.append(c)
        else:
            v = c[0]
            if any(t == v for t in G[v].values()):
                cyclic_sccs.append(c)
            else:
                transient_nodes.append(v)

    # Check if every cyclic SCC is a single simple directed cycle
    scc_details = []
    all_cycles = []
    for comp in cyclic_sccs:
        comp_set = set(comp)
        internal_edges = [(u, l, v) for u in comp for l, v in G[u].items() if v in comp_set]
        is_simple_cycle = (len(internal_edges) == len(comp)) and all(
            sum(1 for u2, _, _ in internal_edges if u2 == u) == 1 for u in comp
        )
        word = None
        prim = None
        if is_simple_cycle:
            # Trace the cycle
            u = comp[0]
            chars = []
            nxt_map = {u0: (l, v0) for u0, l, v0 in internal_edges}
            for _ in range(len(comp)):
                l, v = nxt_map[u]
                chars.append(str(l))
                u = v
            assert u == comp[0]
            word = "".join(chars)
            prim = is_primitive(word)
            all_cycles.append({
                "states": comp,
                "period": len(comp),
                "word": word,
                "min_rotation": min_rotation(word),
                "primitive": prim,
            })
        scc_details.append({
            "states": comp,
            "size": len(comp),
            "internal_edges": len(internal_edges),
            "is_simple_cycle": is_simple_cycle,
            "word": word,
            "min_rotation": min_rotation(word) if word else None,
            "primitive": prim,
        })

    # Enumerate ALL words of length L where word count stabilizes
    counts = count_words(G, 30)[1:]
    stab_len = None
    for idx in range(len(counts) - 5):
        if len(set(counts[idx:])) == 1:
            stab_len = idx + 1
            break

    # Extract all words of length stab_len (or 15) from factor DFA
    L_check = max(stab_len or 15, 15)
    D, st = factor_dfa(G)
    words = {""}
    for _ in range(L_check):
        nxt = set()
        # Better: track (dfa_state, word)
        break

    # Actually collect all words of length L_check from G directly (since G is small and zero-entropy!)
    words_set = set()
    if counts[L_check - 1] <= 500:
        cur = {(s, "") for s in G}
        for _ in range(L_check):
            nxt = set()
            for s, w in cur:
                for l, t in G[s].items():
                    nxt.add((t, w + str(l)))
            cur = nxt
        words_set = sorted({w for _, w in cur})

    # Classify each word of length L_check: pure periodic (from which cycle) or connecting/transient!
    periodic_words = {}
    for cyc in all_cycles:
        w = cyc["min_rotation"]
        rep = (w * ((L_check // len(w)) + 2))
        rots = {rep[i:i + L_check] for i in range(len(w))}
        for r in rots:
            periodic_words[r] = w

    pure_count = 0
    connecting = []
    for w in words_set:
        if w in periodic_words:
            pure_count += 1
        else:
            # Find which SCC it starts in and ends in
            paths = []
            for s0 in G:
                s = s0
                ok = True
                path = [s0]
                for ch in w:
                    b = int(ch)
                    if b not in G[s]:
                        ok = False
                        break
                    s = G[s][b]
                    path.append(s)
                if ok:
                    paths.append((s0, s))
            connecting.append({"word": w, "paths_start_end": paths})

    # Also find all inter-SCC transitions in G (edges leaving a cyclic SCC or entering/leaving transient nodes)
    state_to_scc = {}
    for idx, comp in enumerate(comps):
        for s in comp:
            state_to_scc[s] = idx
    inter_edges = []
    for u in sorted(G):
        for l, v in sorted(G[u].items()):
            if state_to_scc[u] != state_to_scc[v]:
                inter_edges.append((u, l, v, state_to_scc[u], state_to_scc[v]))

    return {
        "name": name,
        "rr_states": len(G),
        "num_sccs": len(comps),
        "cyclic_sccs": scc_details,
        "transient_nodes": transient_nodes,
        "inter_scc_edges": inter_edges,
        "counts_1_to_30": counts,
        "stabilized_word_length": stab_len,
        "stabilized_word_count": counts[L_check - 1] if stab_len else None,
        "pure_periodic_word_count": pure_count,
        "connecting_word_count": len(connecting),
        "connecting_words_sample": connecting,
        "all_words_len_L": words_set,
    }


def F_apply_word(w: str) -> str:
    """Apply F to finite word w of length n -> output of length n-2."""
    bits = [int(c) for c in w]
    return "".join(str(Fout(bits[i], bits[i + 1], bits[i + 2])) for i in range(len(bits) - 2))


def check_cycle_under_F(cycle_min_rot: str, max_m: int = 20):
    """Apply F^m to the periodic bi-infinite word (cycle_min_rot)^inf."""
    p = len(cycle_min_rot)
    cur = [int(c) for c in cycle_min_rot]
    seen = {}
    traj = []
    for m in range(max_m + 1):
        s = "".join(map(str, cur))
        has_010 = "010" in (s * 3) if p >= 1 else False
        # Actually check 010 in cyclic word:
        cyc2 = s * (max(1, (3 + p - 1) // p) + 1)
        has_010 = "010" in cyc2
        traj.append({"m": m, "word": s, "min_rot": min_rotation(s), "has_010": has_010})
        if s in seen and m > 0:
            break
        seen[s] = m
        cur = [Fout(cur[(i - 1) % p], cur[i], cur[(i + 1) % p]) for i in range(p)]
    return traj


def check_finite_collar(S: list[int], G_target: dict, target_len: int):
    """
    Check the exact SFT defining R(S) on finite windows!
    A window u of length L is locally S-admissible if for every m in S, F^m(u) has no 010.
    F^m(u) has length L - 2m (defined on indices m .. L - 1 - m).
    So L must be at least 2*max(S) + 3 to test a single 010 at row max(S).
    Actually let's compute the finite-horizon window sets directly:
    For width W, let Good(W) = { w of len W : for all m in S, F^m(w) avoids 010 }.
    Note: for small W < 2*m + 3, F^m(w) has length < 3 so vacuously avoids 010.
    We want: for a given central subword length L_c (say 11), what is the smallest left/right
    collar c_L, c_R such that for ANY w of length c_L + L_c + c_R in Good(c_L + L_c + c_R),
    its central subword w[c_L : c_L + L_c] is a factor of L(G_target)?!
    """
    # Actually we can test symmetry / collar directly using automata!
    # The set of ALL bi-infinite sequences satisfying locally S-admissible is R(S) = L(G_target)!
    # Wait: what about finite windows? Construct the right-resolving automaton A_loc of locally S-admissible
    # words (no trimming! Wait: to avoid trimming, start from the untrimmed preimages!).
    # Wait: an even simpler & exact way:
    # For a target length L_c (say 11), find the maximum length of a word w not containing any factor?
    # No: let Bad_S be the minimal forbidden words of R(S) of length <= 2*max(S)+3?
    # Wait: R(S) is defined as \bigcap_{m in S} F^{-m}(010-free).
    # Each F^{-m}(010-free) is an SFT whose forbidden blocks have length 2m+3!
    # Wait: let's compute for c = 0, 1, 2, ... whether every locally admissible word of length c + L_c + c
    # has central L_c-factor in L(G_target)!
    # Wait: how fast can we build the locally admissible language for S = {1,3,...,15}?
    # Length 33 is huge (2^33) if brute forced, BUT we can build the untrimmed DFA!
    # Let's check how: F^{-m}(010-free) as an untrimmed DFA accepting finite words w (all words w where F^m(w) avoids 010)!
    # Wait: for m=1, w of length L avoids F(w) having 010 iff w avoids BAD5 (length 5).
    # For general m, we can intersect the untrimmed DFAs for each m in S!
    pass


def untrimmed_pre_dfa(S: list[int]):
    """Build untrimmed DFA accepting ALL finite words w where F^m(w) avoids 010 for all m in S.
    Wait: F^m(w) avoids 010 on the valid indices [m .. |w|-1-m].
    For a single m: A_m accepts finite words v with no 010.
    Preimage under F: read x_0, x_1, ..., x_{n-1}; outputs F(x)_1, ..., F(x)_{n-2}.
    Notice F^1 drops 1 symbol on the left and 1 on the right!
    If we build the exact finite-word preimage:
    Suppose DFA D accepts { v : v has no 010 } (with start state s0, transitions for every symbol except dead).
    Wait: for finite word x = x_0 ... x_{n-1}, F(x) = y_1 ... y_{n-2}.
    If n < 2, F(x) is empty (length 0), which is accepted if s0 is accepting.
    If n >= 2, after reading x_0, x_1, we haven't fed anything to D yet (state = (s0, x_0, x_1)).
    Then on reading x_2, we compute o = Fout(x_0, x_1, x_2), advance s -> D[s][o], and move to (s', x_1, x_2)!
    Let's verify: after reading n >= 2 symbols x_0..x_{n-1}, D has consumed y_1..y_{n-2} (length n-2) from s0!
    Wait: THAT WORKS ITERATIVELY FOR ANY m!!
    Because F^m(x) has length max(0, |x| - 2m) and equals F(F^{m-1}(x))!
    Wait: if D_{m-1} is a DFA (with start state st_{m-1}, all states accepting, missing transition = rejected)
    accepting { v : F^{m-1}(v) has no 010 }, then D_m accepting { x : F^m(x) has no 010 } has:
    - Initial phase: read 0 symbols -> state INIT0; read 1 symbol a -> state INIT1(a); read 2nd symbol b -> state (st_{m-1}, a, b) (Wait: if st_{m-1} is accepting, INIT0, INIT1(a), and (st_{m-1}, a, b) are all accepting, and on reading c from (s, a, b), if o=Fout(a,b,c) is in D_{m-1}[s], go to (D_{m-1}[s][o], b, c)!).
    Let's check! After 0 symbols: F^m(empty) empty -> valid.
    After 1 symbol: len 1 -> F^1 empty -> valid.
    After 2 symbols (a, b): F^1(ab) has length 0 -> valid, state (st_{m-1}, a, b).
    After 3 symbols (a, b, c): F^1(abc) = o (len 1), fed into D_{m-1} from st_{m-1}. Wait: D_{m-1} accepts o iff F^{m-1}(o) avoids 010!
    By induction on m, D_m accepts x iff F^m(x) (of length max(0, |x|-2m)) avoids 010!
    """
    pass


def build_finite_word_pre_dfa(D_prev, st_prev):
    """Given DFA (D_prev, st_prev) for finite words (all states accepting, missing=reject),
    return minimized DFA (D_new, st_new) for { x : F(x) in L(D_prev) }."""
    INIT0 = ("INIT0",)
    states = [INIT0, ("INIT1", 0), ("INIT1", 1)]
    D = {INIT0: {0: ("INIT1", 0), 1: ("INIT1", 1)},
         ("INIT1", 0): {0: (st_prev, 0, 0), 1: (st_prev, 0, 1)},
         ("INIT1", 1): {0: (st_prev, 1, 0), 1: (st_prev, 1, 1)}}
    q = deque([(st_prev, a, b) for a in (0, 1) for b in (0, 1)])
    seen = set(states) | set(q)
    while q:
        st = q.popleft()
        s, a, b = st
        D[st] = {}
        for c in (0, 1):
            o = Fout(a, b, c)
            if o in D_prev[s]:
                nxt = (D_prev[s][o], b, c)
                D[st][c] = nxt
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
    return min_dfa(D, INIT0)


def intersect_dfa(D1, st1, D2, st2):
    start = (st1, st2)
    D = {}
    q = deque([start])
    seen = {start}
    while q:
        s1, s2 = q.popleft()
        D[(s1, s2)] = {}
        for l in (0, 1):
            if l in D1[s1] and l in D2[s2]:
                nxt = (D1[s1][l], D2[s2][l])
                D[(s1, s2)][l] = nxt
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
    return min_dfa(D, start)


def main():
    G_odd = R(list(range(1, 16, 2)))
    G_z = R([0, 1, 2, 3, 4, 5])
    G_1_7 = R(list(range(1, 8)))
    G_even = R(list(range(0, 15, 2)))

    res_odd = analyze_graph("Z_odd = R({1,3,...,15})", G_odd)
    res_z = analyze_graph("Z = R({0..5})", G_z)
    res_1_7 = analyze_graph("R({1..7})", G_1_7)
    res_even = analyze_graph("Z_even = R({0,2,...,14})", G_even)

    print("=== Z_odd SUMMARY ===")
    print("rr_states:", res_odd["rr_states"], "num_sccs:", res_odd["num_sccs"])
    print("stabilized_word_length:", res_odd["stabilized_word_length"],
          "stabilized_word_count:", res_odd["stabilized_word_count"])
    print("pure_periodic_word_count:", res_odd["pure_periodic_word_count"],
          "connecting_word_count:", res_odd["connecting_word_count"])
    print("Cycles in Z_odd:")
    for c in res_odd["cyclic_sccs"]:
        print(" ", c)
    print("Transient nodes:", res_odd["transient_nodes"])
    print("Inter-SCC edges:", res_odd["inter_scc_edges"])
    print("Connecting words (first 20):")
    for cw in res_odd["connecting_words_sample"][:20]:
        print(" ", cw)

    print("\n=== CYCLE TRAJECTORIES UNDER F ===")
    cyc_trajs = {}
    for c in res_odd["cyclic_sccs"]:
        if c["min_rotation"]:
            w = c["min_rotation"]
            if w not in cyc_trajs:
                traj = check_cycle_under_F(w, 20)
                cyc_trajs[w] = traj
                print(f"Cycle ({w})^\infty:")
                for step in traj[:8]:
                    print(f"  F^{step['m']}: {step['word']} (min {step['min_rot']}) has_010={step['has_010']}")

    print("\n=== Z SUMMARY ===")
    print("Cycles in Z:", [c["min_rotation"] for c in res_z["cyclic_sccs"]])
    print("Inter-SCC edges in Z:", res_z["inter_scc_edges"])

    print("\n=== R(1..7) SUMMARY ===")
    print("Cycles in R(1..7):", [(c["size"], c["min_rotation"]) for c in res_1_7["cyclic_sccs"]])
    print("connecting_word_count:", res_1_7["connecting_word_count"])

    # Now compute the exact finite-word locally-admissible DFA for S = {1,3,...,15}
    # Wait: let's check sizes step-by-step first!
    print("\n=== FINITE-WORD LOCALLY ADMISSIBLE DFA FOR ODD ROWS 1..15 ===")
    # Build D_inter_1..15 iteratively via D_inter(1..2k+1) = D_1 ∩ F^{-2}(D_inter(1..2k-1))
    D0 = {
        0: {0: 1, 1: 0},
        1: {0: 1, 1: 2},
        2: {1: 0},  # 01 followed by 0 is forbidden!
    }
    st0 = 0
    D1, st1 = build_finite_word_pre_dfa(D0, st0)
    D_inter, st_inter = D1, st1
    pre_sizes = [(1, len(D1), len(D_inter))]
    print(f"m=1: len(D_inter_1..1)={len(D_inter)}", flush=True)
    for m in range(3, 18, 2):
        Dt, stt = build_finite_word_pre_dfa(D_inter, st_inter)
        Dt2, stt2 = build_finite_word_pre_dfa(Dt, stt)
        D_inter, st_inter = intersect_dfa(D1, st1, Dt2, stt2)
        pre_sizes.append((m, len(Dt), len(Dt2), len(D_inter)))
        print(f"m={m}: len(F^-1)={len(Dt)}, len(F^-2)={len(Dt2)}, len(D_inter_1..{m})={len(D_inter)}", flush=True)
        if m == 15:
            D_inter_15, st_inter_15 = D_inter, st_inter
    D_inter, st_inter = D_inter_15, st_inter_15

    # Compare factor language of D_inter (locally admissible finite words) with L(G_odd) (factors of Z_odd)
    # Specifically: for a window of length W in D_inter, what is the max left/right collar needed
    # so that the middle factor of length 11 MUST be in L(G_odd)?
    # Better: find the EXACT longest word in L(D_inter) that is NOT in L(G_odd), or check prefix/suffix collars!
    # Wait: let's first check factor DFA of G_odd vs D_inter!
    D_zodd, st_zodd = factor_dfa(G_odd)
    D_zodd_min, st_zodd_min = min_dfa(D_zodd, st_zodd)
    print(f"L(Z_odd) min DFA states: {len(D_zodd_min)}, L(D_inter) states: {len(D_inter)}")

    # Compute product DFA of D_inter with D_zodd_min (with sink state for not-in-Z_odd) to find
    # if there are arbitrarily long words in L(D_inter) not in L(Z_odd) (that would mean Z_odd != closure of locally admissible,
    # wait: by compactness, bi-infinite locally admissible = Z_odd, so a word in L(D_inter) NOT in L(Z_odd)
    # can have infinitely long right OR left extensions, wait: can it have arbitrarily long BOTH-sided extensions? NO, by compactness!).
    # Let's measure: for c = 0, 1, 2, ..., how many words w of length c + 11 + c in L(D_inter) have middle w[c:c+11] NOT in L_11(Z_odd)?
    zodd_words_11 = set(res_odd["all_words_len_L"]) if res_odd["stabilized_word_length"] <= 11 else None
    # Actually get exact 11-factors of G_odd:
    cur = {(s, "") for s in G_odd}
    for _ in range(11):
        cur = {(t, w + str(l)) for s, w in cur for l, t in G_odd[s].items()}
    zodd_11 = {w for _, w in cur}
    print(f"Confirmed |L_11(Z_odd)| = {len(zodd_11)}")

    # Using D_inter, track for each length W:
    # We want to know for left collar cL and right collar cR, does w in L_{cL+11+cR}(D_inter) force w[cL:cL+11] in zodd_11?
    # Let's compute by BFS/DP on D_inter: reachable states at step cL, then 11 steps tracking word mod zodd_11, then cR steps!
    # Even simpler: forward reachability in D_inter x (indicator of whether 11-block is in zodd_11)!
    # Let R_k = set of states reachable in D_inter after k steps.
    reach = [{st_inter}]
    for k in range(1, 50):
        nxt = {D_inter[s][b] for s in reach[-1] for b in D_inter[s]}
        reach.append(nxt)
    # States in D_inter that have an outgoing path of length cR:
    can_extend_right = [set(D_inter)]
    for cR in range(1, 50):
        prev = can_extend_right[-1]
        can_extend_right.append({s for s in D_inter if any(t in prev for t in D_inter[s].values())})

    # Find for each cL in 0..35, the minimum cR such that every valid (cL, 11, cR) path has its 11-word in zodd_11!
    collar_table = []
    for cL in range(0, 35):
        # All (end_state, w11) reachable from reach[cL] in 11 steps where w11 NOT in zodd_11
        bad_after_11 = set()
        frontier = {(s, "") for s in reach[cL]}
        for _ in range(11):
            frontier = {(D_inter[s][b], w + str(b)) for s, w in frontier for b in D_inter[s]}
        bad_states = {s for s, w in frontier if w not in zodd_11}
        if not bad_states:
            collar_table.append((cL, 0, 0))
            print(f"cL={cL}: ZERO bad 11-factors even with cR=0!")
            break
        # Find minimum cR such that no state in bad_states is in can_extend_right[cR]
        min_cR = None
        for cR in range(len(can_extend_right)):
            if not (bad_states & can_extend_right[cR]):
                min_cR = cR
                break
        collar_table.append((cL, len(bad_states), min_cR))
        print(f"cL={cL}: bad_states={len(bad_states)}, min_cR={min_cR}")
        if min_cR == 0:
            break

    # Save full results
    out = {
        "Z_odd": {k: v for k, v in res_odd.items() if k != "all_words_len_L"},
        "Z_odd_words_len_15": res_odd["all_words_len_L"],
        "Z_odd_words_len_11": sorted(zodd_11),
        "Z": {k: v for k, v in res_z.items() if k != "all_words_len_L"},
        "R_1_7": {k: v for k, v in res_1_7.items() if k != "all_words_len_L"},
        "Z_even": {k: v for k, v in res_even.items() if k != "all_words_len_L"},
        "cycle_F_trajectories": cyc_trajs,
        "pre_dfa_sizes": pre_sizes,
        "collar_table_for_11_factor": collar_table,
    }
    (OUT / "zodd_analysis.json").write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
