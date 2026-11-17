"""Deep check:
1. Exact periodic form of Theta(sigma^r f0) for f0 = (1000)^inf (all r=0,1,2,3) and its row 1.
2. Check ALL 72 periodic words in Y (len <= 10) for InX compatibility (K0 <= 16) and whether any gives {3,5}-gap v.
3. Evolutionary / hill-climbing search on prefix v[0..S-1] (S=25, 45) to maximize {3,5}-gap 010-free span after Kstart.
4. Compute exact local forcing radius R_odd for Z_odd (or Z_ge1 first).
"""
import json, random, time
from pathlib import Path

OUT = Path(__file__).parent

def Fout(a, b, c):
    return c ^ (a | b)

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

# ---- 1. Exact closed form of Theta(sigma^r f0) for f0 = (1000)^inf ----
print("=== 1. Closed form of f0 = (1000)^inf ===")
for r in range(4):
    pat = [1, 0, 0, 0]
    T = 80
    a = [1 if t % 2 == 0 else pat[(t // 2 + r) % 4] for t in range(T)]
    # compute recon grid
    recon = [[False] * (T + 1) for _ in range(T + 1)]
    for t in range(T):
        recon[1][t] = bool(a[t])
    for k in range(2, 60):
        for t in range(T - k):
            recon[k][t] = recon[k - 1][t + 1] ^ (recon[k - 1][t] or recon[k - 2][t])
    row0 = "".join("1" if recon[k][0] else "0" for k in range(60))
    row1 = "".join("1" if recon[k][1] else "0" for k in range(60))
    # check if row0[k+7] == row0[k] for k >= K0
    k0_r0 = next((k0 for k0 in range(30) if all(row0[k] == row0[k + 7] for k in range(k0, 50))), None)
    k0_r1 = next((k0 for k0 in range(30) if all(row1[k] == row1[k + 7] for k in range(k0, 50))), None)
    # check if recon[k][t+8] == recon[k][t]
    t0 = next((tt for tt in range(20) if all(recon[k][t] == recon[k][t + 8] for k in range(1, 30) for t in range(tt, 30))), None)
    print(f"  r={r}: row0_per7_from={k0_r0} row0[:28]={row0[:28]}")
    print(f"       row1_per7_from={k0_r1} row1[:28]={row1[:28]} time_per8_from={t0}")

# ---- 2. Check ALL 72 periodic words in Y (len <= 10) for InX compatibility ----
print("\n=== 2. Periodic words in Y (len <= 10) compatible with InX ===")
vdata = json.loads((OUT / "variants_results.json").read_text(encoding="utf-8"))
y_words = vdata[0]["periodic_words_le_10"]
y_survivors = []
# Precompute InX prefixes up to K0 = 16 (at most 2^7 = 128 prefixes per K0!)
prefixes_by_K0 = {}
cur = [([0, 1], 0, 1 << 1, 1)]
for K0 in range(2, 17):
    nxt = []
    for Lp, Dm2, Dm1, n in cur:
        opts = (0, 1) if n % 2 == 1 else (1,)
        for ab in opts:
            Dn = step_diag(Dm1, Dm2, n + 1, ab)
            nxt.append((Lp + [(Dn >> (n + 1)) & 1], Dm1, Dn, n + 1))
    cur = nxt
    prefixes_by_K0[K0] = [Lp for Lp, _, _, _ in cur]

for w in y_words:
    pw = [int(c) for c in w]
    p = len(pw)
    found = None
    for K0 in range(3, 17):
        T_sim = K0 + 50
        for rot in range(p):
            tail_int = 0
            for i in range(55):
                if pw[(rot + i) % p]:
                    tail_int |= 1 << (K0 + i)
            for Lp in prefixes_by_K0[K0]:
                row = tail_int
                for idx, b in enumerate(Lp):
                    if b: row |= 1 << idx
                ok = True
                f_bits = []
                for t in range(T_sim - 2):
                    if t % 2 == 0 and not ((row >> 1) & 1):
                        ok = False; break
                    if t % 2 == 1:
                        f_bits.append((row >> 1) & 1)
                    row = ((row >> 1) ^ (row | (row << 1))) & ~1
                if ok:
                    v_bits = [1 - x for x in f_bits]
                    # check if v_bits tail has {3,5}-gaps!
                    tail_v = v_bits[K0 // 2:]
                    blacks = [i for i, b in enumerate(tail_v) if b]
                    gaps = [blacks[i+1] - blacks[i] for i in range(len(blacks) - 1)]
                    found = (w, K0, rot, "".join(map(str, Lp)), "".join(map(str, v_bits[-24:])), gaps[-8:])
                    break
            if found: break
        if found: break
    if found:
        y_survivors.append(found)
print(f"Found {len(y_survivors)} Y-orbits (len<=10, K0<=16) with InX-survivor:")
for s in y_survivors:
    print(" ", s)

# ---- 3. Evolutionary search on prefix v[0..S-1] to maximize {3,5}-gap span ----
print("\n=== 3. Evolutionary optimization of prefix v[0..S-1] ===")
def init_v(vpref):
    Dm2, Dm1, n = 0, 0, 0
    a2, a1 = 0, 0
    for vb in vpref:
        for ab in (1, 1 - vb):
            n += 1
            Dn = (ab << 1) if n == 1 else step_diag(Dm1, Dm2, n, ab)
            b = 0 if n == 1 else ((Dn >> (n - 1)) & 1)
            a2, a1 = a1, b
            Dm2, Dm1 = Dm1, Dn
    return (Dm1, Dm2, n, a2, a1)

def max_gap_span(vpref, max_nodes=4000):
    st0 = init_v(vpref)
    Kstart = 2 * len(vpref) + 1
    stack = [st0]
    best = Kstart - 1
    nodes = 0
    while stack and nodes < max_nodes:
        Dm1, Dm2, n, a2, a1 = stack.pop()
        nodes += 1
        for g in (3, 5):
            cDm1, cDm2, cn, ca2, ca1 = Dm1, Dm2, n, a2, a1
            ok = True
            for idx in range(g):
                vb = 1 if idx == g - 1 else 0
                for ab in (1, 1 - vb):
                    cn += 1
                    cDn = step_diag(cDm1, cDm2, cn, ab)
                    cb = (cDn >> (cn - 1)) & 1
                    if cn - 4 >= Kstart and (ca2, ca1, cb) == (0, 1, 0):
                        ok = False; break
                    ca2, ca1 = ca1, cb
                    cDm2, cDm1 = cDm1, cDn
                if not ok: break
            if ok:
                best = max(best, cn - 1)
                stack.append((cDm1, cDm2, cn, ca2, ca1))
            else:
                best = max(best, cn - 2)
    return best - Kstart + 1, not stack

rng = random.Random(20261116)
for S in (15, 30, 50):
    pop = [[rng.randint(0, 1) for _ in range(S)] + [1] for _ in range(40)]
    scored = [(max_gap_span(p), p) for p in pop]
    scored.sort(key=lambda x: -x[0][0])
    for gen in range(15):
        parents = [p for _, p in scored[:10]]
        children = list(parents)
        while len(children) < 40:
            par = list(rng.choice(parents))
            for _ in range(rng.randint(1, 3)):
                idx = rng.randrange(S)
                par[idx] ^= 1
            children.append(par)
        scored = [(max_gap_span(p), p) for p in children]
        scored.sort(key=lambda x: -x[0][0])
    print(f"  S={S}: best_span={scored[0][0]}, top5_spans={[x[0] for x in scored[:5]]}")
