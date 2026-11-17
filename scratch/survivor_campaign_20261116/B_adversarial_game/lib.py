"""Shared engine for Approach B (adversarial game on the row-1 010 pattern).

Driver a = alt(!v): a(2s)=1, a(2s+1)=1-v(s).  Row 1 depth k = recon a k 1.
Exact anti-diagonal recurrence (FACT_SHEET): D_n[k] = recon a k (n-k), D_n[1] = a(n-1),
D_n[k+2] = D_n[k+1] xor (D_{n-1}[k+1] or D_{n-2}[k]);  row-1 depth n-1 = D_n[n-1].
Appending driver bit a(n-1) yields row-1 depth n-1.

Laws: a law answers, given dist = s - (index of last black of v), which values v(s) may take.
"""
import random

U_PATH = r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\survivor_campaign_20261116\data\u_empty_S20000.txt"


def load_u():
    return [int(c) for c in open(U_PATH).read().strip()]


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


class State:
    """Engine state after driver bits a(0..n-1). r2=(row1[n-2], row1[n-1])."""
    __slots__ = ("Dm1", "Dm2", "n", "r2")

    def __init__(self, Dm1, Dm2, n, r2):
        self.Dm1, self.Dm2, self.n, self.r2 = Dm1, Dm2, n, r2


def state_from_v(vbits):
    """State after driver bits for v(0..len-1) (2*len driver bits)."""
    ab = []
    for b in vbits:
        ab += [1, 1 - b]
    Dm2, Dm1 = 0, ab[0] << 1
    r = {0: 0, 1: ab[0] if False else None}
    rows = [0]  # row1 depth 0 = recon a 0 1 = 0
    for n in range(2, len(ab) + 1):
        Dn = step(Dm1, Dm2, n, ab[n - 1])
        rows.append((Dn >> (n - 1)) & 1)
        Dm2, Dm1 = Dm1, Dn
    return State(Dm1, Dm2, len(ab), (rows[-2], rows[-1])), rows


def push_v(st, vb, Kstart):
    """Append one v bit (two driver bits). Returns (newstate or None if a row-1 010 window
    ending at depth >= Kstart appears, last depth processed)."""
    Dm1, Dm2, n = st.Dm1, st.Dm2, st.n
    a2, a1 = st.r2
    for ab in (1, 1 - vb):
        n += 1
        Dn = step(Dm1, Dm2, n, ab)
        b = (Dn >> (n - 1)) & 1
        if a2 == 0 and a1 == 1 and b == 0 and n - 1 >= Kstart:
            return None, n - 1
        a2, a1 = a1, b
        Dm2, Dm1 = Dm1, Dn
    return State(Dm1, Dm2, n, (a2, a1)), n - 1


def push_v_free(st, vb):
    """Append one v bit, no pruning; returns new state and the two new row-1 bits."""
    Dm1, Dm2, n = st.Dm1, st.Dm2, st.n
    a2, a1 = st.r2
    out = []
    for ab in (1, 1 - vb):
        n += 1
        Dn = step(Dm1, Dm2, n, ab)
        b = (Dn >> (n - 1)) & 1
        out.append(b)
        a2, a1 = a1, b
        Dm2, Dm1 = Dm1, Dn
    return State(Dm1, Dm2, n, (a2, a1)), out


# ---------------- laws ----------------
# allowed(dist) -> tuple of allowed v(s) values, where dist = s - last_black (>=1)
def law_gapset(G):
    G = tuple(sorted(G))
    gmax = max(G)

    def allowed(dist):
        res = []
        if dist < gmax:
            res.append(0)
        if dist in G:
            res.append(1)
        return tuple(res)
    allowed.name = "gaps" + "".join(map(str, G))
    return allowed


def law_ge2whites():
    def allowed(dist):
        return (0, 1) if dist >= 3 else (0,)
    allowed.name = "black_then_ge2_whites"
    return allowed


def law_free():
    def allowed(dist):
        return (0, 1)
    allowed.name = "skeleton_only_free"
    return allowed


def direct_row1(vbits, K):
    """Direct packed recon (as in survivor_ground_truth.py): row1[k] = recon a k 1, k<=K."""
    T = K + 4
    a = 0
    for t in range(T):
        bit = 1 if t % 2 == 0 else 1 - vbits[t // 2]
        a |= bit << t
    Wp, Wc = 0, a
    r = [0, (a >> 1) & 1]
    for k in range(2, K + 1):
        Wn = (Wc >> 1) ^ (Wc | Wp)
        Wp, Wc = Wc, Wn
        r.append((Wc >> 1) & 1)
    return r


def occ010(r, lo=0):
    return [k for k in range(max(lo, 0), len(r) - 3) if (r[k + 1], r[k + 2], r[k + 3]) == (0, 1, 0)]
