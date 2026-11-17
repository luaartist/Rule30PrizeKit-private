"""Explore Task 5 and Task 3:
1. Does ANY {3,5}-gap-law v (from S=0, or with small prefix) avoid row-1 010?
   - Exhaustive DFS from S=0 (with and without initial transient prefix)
   - All periodic {3,5}-gap words up to word length 14
2. Check arbitrary f (without gap law): can Theta(f) eventually avoid BAD5?
   - Greedy / DFS over arbitrary f from s=0 avoiding row-1 010!
   - Check which periodic orbits in Y or Z_odd can appear as tails of Theta(f)!
"""
import json, time
from itertools import product
from pathlib import Path

OUT = Path(__file__).parent

def pxor(x, nb):
    s = 1
    while s < nb:
        x ^= (x << s)
        s <<= 1
    return x & ((1 << nb) - 1)

def step(Dm1, Dm2, n, abit):
    X = ((Dm1 >> 1) | Dm2) & ((1 << (n - 1)) - 1)
    P = pxor(X, n - 1)
    full = (1 << (n + 1)) - 1
    Dn = P << 2
    if abit:
        Dn ^= full & ~1
    return Dn & full & ~1

def init_state(vprefix):
    """Build anti-diagonal state after v[0..len-1]. Returns (Dm1, Dm2, n, last2_row1, row1_list, row0_list)."""
    ab = []
    for b in vprefix:
        ab.extend([1, 1 - b])
    if not ab:
        return (0, 0, 0, (0, 0), [0], [0])
    Dm2, Dm1 = 0, ab[0] << 1
    r = {0: 0}
    row0 = [0, ab[0]]
    for n in range(2, len(ab) + 1):
        Dn = step(Dm1, Dm2, n, ab[n - 1])
        r[n - 1] = (Dn >> (n - 1)) & 1
        row0.append((Dn >> 0) & 1)  # wait: Dn bit 1 is depth 1? Let's verify: Dn bit k is depth k!
        Dm2, Dm1 = Dm1, Dn
    n = len(ab)
    r[n] = None
    # Note: r[k] for k=1..n-1 is recon(a, k, 1) = (D_{k+1} >> k)? Wait:
    # Let's check probe_gap_game_value.py: D_n[k] = recon a k (n-k).
    # So at n, bit k=n-1 is recon a (n-1) 1 = row1[n-1]!
    return (Dm1, Dm2, n, (r.get(n - 2, 0), r.get(n - 1, 0)))

def push_vbits(state, vbits, Kstart):
    Dm1, Dm2, n, (a2, a1) = state
    for vb in vbits:
        for ab in (1, 1 - vb):
            n += 1
            if n == 1:
                Dn = ab << 1
                b = 0  # n-1 = 0, row1[0] = 0
            else:
                Dn = step(Dm1, Dm2, n, ab)
                b = (Dn >> (n - 1)) & 1
            if n - 1 >= 3 and (a2, a1, b) == (0, 1, 0) and (n - 3) >= Kstart:
                return None, n - 3  # K = n-3 has 010 at K+1..K+3 = n-2, n-1, n? Wait!
            a2, a1 = a1, b
            Dm2, Dm1 = Dm1, Dn
    return (Dm1, Dm2, n, (a2, a1)), n - 1

# Wait: let's carefully check indexing of row1[n-1] vs K!
# In probe_gap_game_value.py:
# D_n[k] = recon a k (n-k).
# At step n, (Dn >> (n-1)) & 1 is D_n[n-1] = recon a (n-1) 1 = row1[n-1].
# So b = row1[n-1], a1 = row1[n-2], a2 = row1[n-3].
# (a2, a1, b) == (0, 1, 0) means (row1[n-3], row1[n-2], row1[n-1]) == (0, 1, 0), which is K = n-4!
# Wait: K+1 = n-3, K+2 = n-2, K+3 = n-1!
# Let's double check against recon directly!

def check_indexing():
    v = [1, 0, 0, 1, 0, 0, 0, 0, 1]
    ab = []
    for b in v:
        ab.extend([1, 1 - b])
    T = len(ab)
    a_bits = sum(bit << t for t, bit in enumerate(ab))
    Wp, Wc = 0, a_bits
    r_recon = [0, (a_bits >> 1) & 1]
    for k in range(2, T):
        Wn = (Wc >> 1) ^ (Wc | Wp)
        Wp, Wc = Wc, Wn
        r_recon.append((Wc >> 1) & 1)
    # Now anti-diagonal:
    Dm2, Dm1 = 0, ab[0] << 1
    r_diag = [0]
    for n in range(2, T + 1):
        Dn = step(Dm1, Dm2, n, ab[n - 1])
        r_diag.append((Dn >> (n - 1)) & 1)
        Dm2, Dm1 = Dm1, Dn
    assert r_recon == r_diag, (r_recon, r_diag)
    print("Indexing verified: r_recon == r_diag, len =", len(r_recon))

def dfs_gap_from_S0(prefix_v, Kstart, max_nodes=200000):
    st = init_state(prefix_v)
    stack = [(st, 0)]  # last gap placed; next must be 3 or 5
    nodes = 0
    best_depth = st[2] - 1
    while stack and nodes < max_nodes:
        cur, _ = stack.pop()
        nodes += 1
        for g in (3, 5):
            vb = [0] * (g - 1) + [1]
            # push bit by bit checking K = n - 4 >= Kstart
            Dm1, Dm2, n, (a2, a1) = cur
            ok = True
            for val in vb:
                for ab in (1, 1 - val):
                    n += 1
                    Dn = step(Dm1, Dm2, n, ab) if n >= 2 else (ab << 1)
                    b = (Dn >> (n - 1)) & 1 if n >= 2 else 0
                    K = n - 4
                    if K >= Kstart and (a2, a1, b) == (0, 1, 0):
                        ok = False
                        best_depth = max(best_depth, n - 2)
                        break
                    a2, a1 = a1, b
                    Dm2, Dm1 = Dm1, Dn
                if not ok:
                    break
            if ok:
                best_depth = max(best_depth, n - 1)
                stack.append(((Dm1, Dm2, n, (a2, a1)), g))
    return {"prefix": prefix_v, "Kstart": Kstart, "exhausted": not stack, "nodes": nodes, "max_row1_depth": best_depth}

def dfs_arbitrary_f(prefix_f, Kstart, max_nodes=100000, max_depth=300):
    """Can ANY f (without gap law) avoid row-1 010 from Kstart onward?"""
    st = init_state([1 - x for x in prefix_f])  # wait: init_state expects v, where ab = [1, 1-v]. So f = 1-v!
    # Actually let's pass ab directly or v = 1 - f!
    stack = [st]
    nodes = 0
    best_depth = st[2] - 1
    witness = None
    while stack and nodes < max_nodes:
        cur = stack.pop()
        nodes += 1
        if cur[2] >= max_depth:
            best_depth = max(best_depth, cur[2] - 1)
            continue
        for val in (0, 1):
            Dm1, Dm2, n, (a2, a1) = cur
            ok = True
            for ab in (1, val):  # val is f(s)
                n += 1
                Dn = step(Dm1, Dm2, n, ab) if n >= 2 else (ab << 1)
                b = (Dn >> (n - 1)) & 1 if n >= 2 else 0
                K = n - 4
                if K >= Kstart and (a2, a1, b) == (0, 1, 0):
                    ok = False
                    break
                a2, a1 = a1, b
                Dm2, Dm1 = Dm1, Dn
            if ok:
                best_depth = max(best_depth, n - 1)
                stack.append((Dm1, Dm2, n, (a2, a1)))
    return {"Kstart": Kstart, "exhausted": not stack, "nodes": nodes, "max_row1_depth": best_depth}

def test_all_periodic_gap_words():
    """Test all primitive gap words over {3,5} up to word length 12 (up to ~60s? No, fast!)."""
    hits = []
    avoiders = []
    K = 4000
    T = K + 6
    for L in range(1, 13):
        for w in product((3, 5), repeat=L):
            # primitive + lex min rotation
            rots = [w[i:] + w[:i] for i in range(L)]
            if w != min(rots):
                continue
            if any(L % d == 0 and w == w[:d] * (L // d) for d in range(1, L)):
                continue
            v = []
            i = 0
            while len(v) < T // 2 + 2:
                g = w[i % L]
                v.extend([1] + [0] * (g - 1))
                i += 1
            a = 0
            for t in range(T):
                bit = 1 if t % 2 == 0 else 1 - v[t // 2]
                a |= bit << t
            Wp, Wc = 0, a
            r = [0, (a >> 1) & 1]
            for k in range(2, K + 4):
                Wn = (Wc >> 1) ^ (Wc | Wp)
                Wp, Wc = Wc, Wn
                r.append((Wc >> 1) & 1)
            occ = [k for k in range(0, K) if (r[k + 1], r[k + 2], r[k + 3]) == (0, 1, 0)]
            late = [k for k in occ if k >= K // 2]
            if not late:
                avoiders.append({"word": w, "total_010": len(occ), "last_010": occ[-1] if occ else None})
            else:
                hits.append((w, len(occ), occ[-1]))
    return {"tested": len(hits) + len(avoiders), "avoiders": avoiders, "min_late_count": min(h[1] for h in hits) if hits else None}

if __name__ == "__main__":
    check_indexing()
    t0 = time.time()
    print("--- DFS gap from S=0 (with initial v[0]=1, Kstart=0) ---")
    print(dfs_gap_from_S0([1], 0))
    print("--- DFS gap from S=0 with Kstart=100 (Wait: first 100 depths unconstrained by Kstart, still gap-law) ---")
    for ks in (0, 20, 40, 80, 150):
        print(f"Kstart={ks}:", dfs_gap_from_S0([1], ks, max_nodes=300000))
    print("--- DFS gap with ALL prefixes of length 6 (v[0..5]) and Kstart=12 ---")
    surv = []
    for p in product((0, 1), repeat=6):
        res = dfs_gap_from_S0(list(p) + [1], 14, max_nodes=100000)
        if not res["exhausted"] or res["max_row1_depth"] > 200:
            surv.append(res)
    print("Survivors with 6-bit prefix (not exhausted or depth > 200):", surv)
    print("--- All periodic {3,5}-gap words up to length 12 ---")
    per_res = test_all_periodic_gap_words()
    print(per_res)
    print("--- DFS arbitrary f (no gap law), Kstart=0, max_depth=150 ---")
    print(dfs_arbitrary_f([], 0, max_nodes=100000, max_depth=150))
    print("elapsed:", round(time.time() - t0, 2))
