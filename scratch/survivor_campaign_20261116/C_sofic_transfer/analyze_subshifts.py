"""Analyze Y, Z, Z_ge1, Z_odd, Z_even, periodic orbits, and one-sided vs bi-infinite."""
import json
from itertools import product
from pathlib import Path
from sofic import Fout, trim, minimize, relabel, factor_dfa, min_dfa, canon, count_words, cycles
from variants import pre, A, R

OUT = Path(__file__).parent

def trim_right_only(G):
    """Keep states with infinite forward paths (no out-degree 0), do NOT require in-edges."""
    alive = set(G)
    changed = True
    while changed:
        changed = False
        new = {s for s in alive if any(t in alive for t in G[s].values())}
        if new != alive:
            alive = new
            changed = True
    return {s: {l: t for l, t in G[s].items() if t in alive} for s in alive}

def check_stabilization(name, step_indices, max_step=25):
    """Iterate backward along step_indices (e.g. [0,1,2,...] or [1,3,5,...])."""
    hist = []
    prev_cf = None
    stab_at = None
    stab_G = None
    for idx in range(len(step_indices)):
        S = step_indices[:idx + 1]
        G = R(S)
        D, st = factor_dfa(G)
        Hm, s0 = min_dfa(D, st)
        cf = canon(Hm, s0)
        c = count_words(G, 20)[1:] if G else []
        rec = {
            "step": idx,
            "S": S,
            "rr_states": len(G),
            "factor_min_dfa_states": len(Hm),
            "words_len_1_20": c,
        }
        hist.append(rec)
        if prev_cf is not None and cf == prev_cf and stab_at is None:
            stab_at = S
            stab_G = G
            rec["stabilized"] = True
            # Verify one more step
            if idx + 1 < len(step_indices):
                S2 = step_indices[:idx + 2]
                G2 = R(S2)
                D2, st2 = factor_dfa(G2)
                Hm2, s02 = min_dfa(D2, st2)
                rec["next_step_equal"] = (canon(Hm2, s02) == cf)
            break
        prev_cf = cf
    return hist, stab_at, stab_G

def extract_all_cycles_and_components(G):
    """Analyze SCCs and all periodic words in an essential right-resolving graph G."""
    # Tarjan / simple reachability for SCCs
    nodes = list(G)
    reach = {}
    for s in nodes:
        vis = set()
        stack = [t for t in G[s].values()]
        while stack:
            u = stack.pop()
            if u not in vis:
                vis.add(u)
                stack.extend(G[u].values())
        reach[s] = vis
    # SCCs
    seen = set()
    sccs = []
    for s in nodes:
        if s in seen:
            continue
        comp = {u for u in nodes if u == s or (u in reach[s] and s in reach[u])}
        seen |= comp
        sccs.append(sorted(comp))
    edges_between = []
    for s in nodes:
        for l, t in G[s].items():
            edges_between.append((s, l, t))
    # Find all simple cycles or check if out-degree is 1 everywhere
    out_degs = {s: len(G[s]) for s in nodes}
    all_deg1 = all(d == 1 for d in out_degs.values())
    orbits = []
    if all_deg1:
        vis = set()
        for s in nodes:
            if s in vis:
                continue
            # walk until repeat
            path = []
            pos = {}
            cur = s
            while cur not in pos:
                pos[cur] = len(path)
                lbl, nxt = next(iter(G[cur].items()))
                path.append((cur, lbl, nxt))
                cur = nxt
            vis.update(x[0] for x in path)
            cyc_start = pos[cur]
            cyc_word = "".join(str(x[1]) for x in path[cyc_start:])
            # minimal rotation
            rots = [cyc_word[i:] + cyc_word[:i] for i in range(len(cyc_word))]
            orbits.append({
                "period": len(cyc_word),
                "word": min(rots),
                "raw_cycle_word": cyc_word,
                "states": [x[0] for x in path[cyc_start:]],
                "transient_prefix": [x[0] for x in path[:cyc_start]],
            })
    return {
        "num_states": len(nodes),
        "num_sccs": len(sccs),
        "sccs": sccs,
        "all_out_degree_1": all_deg1,
        "out_degrees": {str(k): v for k, v in out_degs.items()},
        "orbits": orbits,
    }

def check_F_action_on_periodic_word(word):
    """Apply F to bi-infinite periodic word w^inf: F(x)(j) = x(j+1) ^ (x(j) | x(j-1))."""
    p = len(word)
    bits = [int(c) for c in word]
    out = [Fout(bits[(j - 1) % p], bits[j % p], bits[(j + 1) % p]) for j in range(p)]
    s = "".join(map(str, out))
    # minimize period if degenerate
    for d in range(1, p + 1):
        if p % d == 0 and s == s[:d] * (p // d):
            s = s[:d]
            break
    rots = [s[i:] + s[:i] for i in range(len(s))]
    return min(rots), s

def main():
    results = {}

    # 1. Explicit minimized Y = F^{-1}(010-free)
    Y = R([1])
    Dy, sty = factor_dfa(Y)
    Hmy, s0y = min_dfa(Dy, sty)
    results["Y"] = {
        "rr_states": len(Y),
        "rr_graph": {str(k): {str(l): v for l, v in d.items()} for k, d in Y.items()},
        "factor_min_dfa_states": len(Hmy),
        "factor_min_dfa_start": s0y,
        "factor_min_dfa": {str(k): {str(l): v for l, v in d.items()} for k, d in Hmy.items()},
        "words_len_1_16": count_words(Y, 16)[1:],
    }

    # 2. Check stabilization of Z (all rows >= 0), Z_ge1 (rows >= 1), Z_odd (rows 1,3,5,...), Z_even (rows 0,2,4,...)
    families = {
        "Z_all_rows": list(range(0, 20)),
        "Z_ge1_rows": list(range(1, 20)),
        "Z_odd_rows": list(range(1, 35, 2)),
        "Z_even_rows": list(range(0, 34, 2)),
    }
    for fname, seq in families.items():
        hist, stab_at, stab_G = check_stabilization(fname, seq)
        comp = extract_all_cycles_and_components(stab_G) if stab_G else None
        orbit_actions = []
        if comp and comp["orbits"]:
            for orb in comp["orbits"]:
                w = orb["word"]
                fw, raw_fw = check_F_action_on_periodic_word(w)
                ffw, _ = check_F_action_on_periodic_word(fw)
                orbit_actions.append({
                    "word": w,
                    "period": orb["period"],
                    "has_010": "010" in (w * 3 if len(w) < 3 else w + w[:2]),
                    "F_image": fw,
                    "F2_image": ffw,
                })
        results[fname] = {
            "history": hist,
            "stabilized_at_S": stab_at,
            "structure": comp,
            "orbit_actions": orbit_actions,
            "graph": {str(k): {str(l): v for l, v in d.items()} for k, d in stab_G.items()} if stab_G else None,
        }

    (OUT / "subshift_analysis.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    for fname in families:
        r = results[fname]
        print(f"=== {fname} ===")
        print("stabilized_at_S:", r["stabilized_at_S"])
        print("structure:", {k: v for k, v in r["structure"].items() if k != "sccs"})
        print("num_sccs:", r["structure"]["num_sccs"])
        for oa in r["orbit_actions"]:
            print("  orbit:", oa)

if __name__ == "__main__":
    main()
