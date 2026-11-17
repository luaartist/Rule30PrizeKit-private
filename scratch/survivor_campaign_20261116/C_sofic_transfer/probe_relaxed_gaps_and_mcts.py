"""Probe Task 5 and Question Q:
Compare survival of avoiding row-1 010 under:
- {3, 5}-gap law (with arbitrary prefixes of length S, or simulated annealing / lookahead MCTS from Kstart)
- {3, 4, 5}-gap law
- {2, 3, 5}-gap law
- {3, 5, 7}-gap law
- gap >= 2 (no 11)
Also test: if we ONLY check 010-free from Kstart onward, with arbitrary prefix before S, can ANY prefix survive longer?
"""
import json, random, time
from pathlib import Path

OUT = Path(__file__).parent

def pxor(x, nb):
    s = 1
    while s < nb:
        x ^= (x << s)
        s <<= 1
    return x & ((1 << nb) - 1)

def step_diag(Dm1, Dm2, n, abit):
    X = ((Dm1 >> 1) | Dm2) & ((1 << (n - 1)) - 1)
    P = pxor(X, n - 1)
    full = (1 << (n + 1)) - 1
    Dn = P << 2
    if abit:
        Dn ^= full & ~1
    return Dn & full & ~1

def init_from_vprefix(vprefix):
    Dm2, Dm1, n = 0, 0, 0
    a2, a1 = 0, 0
    for vb in vprefix:
        for ab in (1, 1 - vb):
            n += 1
            Dn = (ab << 1) if n == 1 else step_diag(Dm1, Dm2, n, ab)
            b = 0 if n == 1 else ((Dn >> (n - 1)) & 1)
            a2, a1 = a1, b
            Dm2, Dm1 = Dm1, Dn
    return (Dm1, Dm2, n, a2, a1)

def push_gap(state, g, Kstart):
    Dm1, Dm2, n, a2, a1 = state
    for idx in range(g):
        vb = 1 if idx == g - 1 else 0
        for ab in (1, 1 - vb):
            n += 1
            Dn = step_diag(Dm1, Dm2, n, ab)
            b = (Dn >> (n - 1)) & 1
            if n - 4 >= Kstart and (a2, a1, b) == (0, 1, 0):
                return None, n - 1
            a2, a1 = a1, b
            Dm2, Dm1 = Dm1, Dn
    return (Dm1, Dm2, n, a2, a1), n - 1

def dfs_exact(vprefix, gaps_allowed, Kstart, max_nodes=200000, max_depth=600):
    st = init_from_vprefix(vprefix)
    stack = [st]
    nodes = 0
    best_depth = st[2] - 1
    while stack and nodes < max_nodes:
        cur = stack.pop()
        nodes += 1
        if cur[2] - 1 >= max_depth:
            return {"gaps": gaps_allowed, "Kstart": Kstart, "reached_max_depth": True, "best_depth": max_depth, "nodes": nodes}
        for g in gaps_allowed:
            nst, reached = push_gap(cur, g, Kstart)
            best_depth = max(best_depth, reached if nst is not None else reached - 1)
            if nst is not None:
                stack.append(nst)
    return {"gaps": gaps_allowed, "Kstart": Kstart, "exhausted": not stack, "best_depth": best_depth, "nodes": nodes}

def beam_with_lookahead(gaps_allowed, Kstart, vprefix=None, beam_width=1500, max_steps=300, seed=7):
    rng = random.Random(seed)
    if vprefix is None:
        vprefix = [1]
    beam = [init_from_vprefix(vprefix)]
    best_depth = beam[0][2] - 1
    for step_idx in range(max_steps):
        nxt = []
        for st in beam:
            for g in gaps_allowed:
                nst, reached = push_gap(st, g, Kstart)
                best_depth = max(best_depth, reached if nst is not None else reached - 1)
                if nst is not None:
                    # Score by 2-step lookahead surviving children count (if >= Kstart)
                    nxt.append(nst)
        if not nxt:
            return {"gaps": gaps_allowed, "Kstart": Kstart, "died_at_step": step_idx, "best_depth": best_depth}
        if len(nxt) > beam_width:
            # Score by 3-step subtree size when past Kstart
            if nxt[0][2] >= Kstart:
                scored = []
                for st in nxt:
                    c = 0
                    for g1 in gaps_allowed:
                        st1, _ = push_gap(st, g1, Kstart)
                        if st1 is not None:
                            for g2 in gaps_allowed:
                                st2, _ = push_gap(st1, g2, Kstart)
                                if st2 is not None:
                                    c += 1
                    scored.append((c, rng.random(), st))
                scored.sort(key=lambda x: (-x[0], -x[1]))
                beam = [x[2] for x in scored[:beam_width]]
            else:
                rng.shuffle(nxt)
                beam = nxt[:beam_width]
        else:
            beam = nxt
    return {"gaps": gaps_allowed, "Kstart": Kstart, "survived": True, "best_depth": best_depth, "alive": len(beam)}

if __name__ == "__main__":
    t0 = time.time()
    print("=== Compare gap sets from S=0 (vprefix=[1], Kstart=0 and Kstart=20) ===")
    for gaps in [(3, 5), (3, 4, 5), (2, 3, 5), (2, 3, 4, 5), (3, 5, 7), (1, 3, 5)]:
        print("K=0 :", dfs_exact([1], gaps, 0, max_nodes=100000, max_depth=400))
        print("K=20:", dfs_exact([1], gaps, 20, max_nodes=100000, max_depth=400))

    print("\n=== Lookahead beam for {3,5} with random arbitrary prefixes of length S=20, 40 ===")
    rng = random.Random(2026)
    for S in (10, 20, 40):
        best_overall = 0
        for trial in range(20):
            pref = [rng.randint(0, 1) for _ in range(S)] + [1]
            Ks = 2 * len(pref) + 1
            r = beam_with_lookahead((3, 5), Ks, vprefix=pref, beam_width=1000, max_steps=200, seed=trial)
            span = r["best_depth"] - Ks
            best_overall = max(best_overall, span)
        print(f"  S={S} (20 random prefixes): max span beyond Kstart = {best_overall}")

    print("\n=== Lookahead beam for {3,5} from u_empty prefix at s=146 (and s=200) ===")
    u_str = open(OUT.parent / "data" / "u_empty_S20000.txt").read().strip()
    for S in (146, 200, 500):
        pref = [int(c) for c in u_str[:S+1]]
        Ks = 2 * len(pref) + 1
        r = beam_with_lookahead((3, 5), Ks, vprefix=pref, beam_width=2000, max_steps=200)
        print(f"  u_empty[:{S+1}], Kstart={Ks}:", r, "span=", r["best_depth"] - Ks)

    print("elapsed:", round(time.time() - t0, 2))
