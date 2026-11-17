"""Test:
1. Exact behavior of all 4 shifts of f = (1000)^inf (counterexample to Z-landing & non-periodicity).
2. Behavior of zrow L t 1 when L = arbitrary prefix + periodic tail from Z_odd (00111, 0001, 0000001, 0011111).
   Does the boundary defect stay periodic or spread chaotically?
3. Check if ANY prefix of length up to 40 + (0000001)^inf or (00111)^inf can produce a {3,5}-gap v or non-periodic f while satisfying InX.
4. Compute exact SFT forcing radius for Z_ge1 and check Z_odd.
"""
import json, random
from pathlib import Path

OUT = Path(__file__).parent

def sim_L(L_prefix, tail_word, steps=300):
    pw = [int(c) for c in tail_word]
    p = len(pw)
    # need L of length len(L_prefix) + steps + 10
    L = list(L_prefix) + [pw[i % p] for i in range(steps + 10)]
    row = L[:]
    col1 = []
    for t in range(steps):
        col1.append(row[1])
        row = [0] + [row[j+1] ^ (row[j] | row[j-1]) for j in range(1, len(row) - 1)]
    return col1

def find_period(seq, start=100, max_p=80):
    for p in range(1, max_p + 1):
        if all(seq[i] == seq[i + p] for i in range(start, len(seq) - p)):
            return p
    return None

print("=== 1. All 4 shifts of f = (1000)^inf ===")
for shift in range(4):
    pat = [1, 0, 0, 0]
    f_seq = [pat[(s + shift) % 4] for s in range(400)]
    T = 400
    a_bits = sum((1 if t % 2 == 0 else f_seq[t // 2]) << t for t in range(T))
    Wp, Wc = 0, a_bits
    psi = [0, a_bits & 1]
    row1 = [0, (a_bits >> 1) & 1]
    for k in range(2, T - 4):
        Wn = (Wc >> 1) ^ (Wc | Wp)
        Wp, Wc = Wc, Wn
        psi.append(Wc & 1)
        row1.append((Wc >> 1) & 1)
    occ0 = [k for k in range(len(psi) - 4) if (psi[k+1], psi[k+2], psi[k+3]) == (0, 1, 0)]
    occ1 = [k for k in range(len(row1) - 4) if (row1[k+1], row1[k+2], row1[k+3]) == (0, 1, 0)]
    print(f"  shift={shift}: f[:8]={f_seq[:8]}, row0[:25]={''.join(map(str, psi[:25]))}, row0_010_count={len(occ0)}, row1_010={occ1}")

print("\n=== 2. Boundary defect next to Z_odd periodic tails (random prefixes of length 15, 30) ===")
rng = random.Random(123)
for tw in ["0", "00111", "0001", "0011", "0000001", "0011111", "00010001010011"]:
    periods = []
    for trial in range(20):
        pref = [0] + [rng.randint(0, 1) for _ in range(20)]
        c1 = sim_L(pref, tw, steps=400)
        per = find_period(c1, start=150, max_p=100)
        periods.append(per)
    print(f"  tail={tw:16s} periods_found(20 trials)={periods}")

print("\n=== 3. Check all prefixes L[1..K0-1] for K0=1..14 with 00111 / 0001 / 0000001: check longest InX survival ===")
# Does ANY prefix survive InX longest on 00111? Check max survival time of InX across K0 <= 22!
for tw in ["00111", "0001", "0011", "00001", "00101", "1", "0"]:
    pw = [int(c) for c in tw]
    p = len(pw)
    # Wait: prefixes satisfying InX up to K0-1!
    prefixes = [([0, 1], 0, 1 << 1, 1)]
    max_surv = 0
    best_ex = None
    for K0 in range(2, 22):
        nxt = []
        for Lp, Dm2, Dm1, n in prefixes:
            opts = (0, 1) if n % 2 == 1 else (1,)
            for ab in opts:
                X = ((Dm1 >> 1) | Dm2) & ((1 << n) - 1)
                s = 1; P = X
                while s < n: P ^= (P << s); s <<= 1
                P &= (1 << n) - 1
                Dn = (P << 2) ^ (((1 << (n + 2)) - 2) if ab else 0)
                Dn &= (1 << (n + 2)) - 2
                nxt.append((Lp + [(Dn >> (n + 1)) & 1], Dm1, Dn, n + 1))
        prefixes = nxt
        if K0 >= 4:
            T_sim = K0 + 80
            for rot in range(p):
                tail_int = 0
                for i in range(85):
                    if pw[(rot + i) % p]:
                        tail_int |= 1 << (K0 + i)
                for Lp, _, _, _ in prefixes:
                    row = tail_int
                    for idx, b in enumerate(Lp):
                        if b: row |= 1 << idx
                    died_at = None
                    for t in range(T_sim - 2):
                        if t % 2 == 0 and not ((row >> 1) & 1):
                            died_at = t
                            break
                        row = ((row >> 1) ^ (row | (row << 1))) & ~1
                    if died_at is None:
                        died_at = T_sim
                    if died_at > max_surv:
                        max_surv = died_at
                        best_ex = (K0, rot, "".join(map(str, Lp)))
    print(f"  tail={tw:8s}: max_InX_time(K0<=21)={max_surv} at {best_ex}")
