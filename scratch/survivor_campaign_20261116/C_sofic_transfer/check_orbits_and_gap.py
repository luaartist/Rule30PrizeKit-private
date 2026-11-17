"""Check details of Z_odd orbits, InX compatibility of 00111 / 0001 / 0000001,
and test whether ANY periodic or non-periodic {3,5}-gap v can avoid row-1 010.
"""
import json, time
from pathlib import Path

OUT = Path(__file__).parent

def Fout(a, b, c):
    return c ^ (a | b)

# 1. Check subshift_analysis.json has_010 bug?
data = json.loads((OUT / "subshift_analysis.json").read_text(encoding="utf-8"))
print("Checking Z_odd orbits:")
for oa in data["Z_odd_rows"]["orbit_actions"]:
    w = oa["word"]
    ww = w * 3 if len(w) < 3 else w + w[:2]
    print(f"  {w:16s} has_010_in_json={oa['has_010']} actual_010={'010' in ww} F={oa['F_image']} F2={oa['F2_image']}")

# 2. Verify the InX survivor on 0000001 from probe_arbitrary_and_orbits.py!
# sample={'word': '0000001', 'K0': 6, 'rot': 3, 'prefix_L': '010111', 'v_tail': '01110111...'}
def test_exact_periodic_L(prefix_L, period_word, rot, T_check=400):
    pw = [int(c) for c in period_word]
    p = len(pw)
    L = [int(c) for c in prefix_L] + [pw[(rot + i) % p] for i in range(T_check + 20)]
    row = L[:]
    col1 = []
    rows_have_010_odd = []
    rows_have_010_even = []
    for t in range(T_check):
        col1.append(row[1])
        # check 010 in row[1..]
        has010 = any((row[k+1], row[k+2], row[k+3]) == (0, 1, 0) for k in range(len(row) - 4))
        if t % 2 == 1 and has010:
            rows_have_010_odd.append(t)
        if t % 2 == 0 and has010:
            rows_have_010_even.append(t)
        row = [0] + [row[j+1] ^ (row[j] | row[j-1]) for j in range(1, len(row) - 1)]
    inX_ok = all(col1[2*s] == 1 for s in range(len(col1) // 2))
    f = [col1[2*s + 1] for s in range((len(col1) - 1) // 2)]
    return {
        "inX_ok": inX_ok,
        "f_first_32": "".join(map(str, f[:32])),
        "f_tail_32": "".join(map(str, f[-32:])),
        "rows_with_010_odd": rows_have_010_odd[:10],
        "rows_with_010_even": rows_have_010_even[:10],
    }

print("\nTesting L = '010111' + rot3('0000001')^inf:")
print(test_exact_periodic_L("010111", "0000001", 3, T_check=200))

#Wait: what about testing ALL f that are eventually periodic of period <= 16?
# Actually, let's test the dual: if f IS eventually periodic of period P (for P=1..12) with short prefix,
# does Theta(f) ever avoid row-1 010? Wait: we tested periodic {3,5}-gaps!
# What about periodic arbitrary f? E.g., f = (1000)^\infty!
def check_Theta_of_f_tail(f_prefix, f_period, K_max=400):
    f = f_prefix + (f_period * ((K_max // 2) // len(f_period) + 5))
    T = K_max + 4
    a_bits = 0
    for t in range(T):
        bit = 1 if t % 2 == 0 else f[t // 2]
        a_bits |= bit << t
    Wp, Wc = 0, a_bits
    psi = [0, a_bits & 1]
    row1 = [0, (a_bits >> 1) & 1]
    for k in range(2, K_max + 1):
        Wn = (Wc >> 1) ^ (Wc | Wp)
        Wp, Wc = Wc, Wn
        psi.append(Wc & 1)
        row1.append((Wc >> 1) & 1)
    occ = [k for k in range(len(row1) - 3) if (row1[k+1], row1[k+2], row1[k+3]) == (0, 1, 0)]
    return {
        "row0_tail_40": "".join(map(str, psi[-40:])),
        "row1_010_count": len(occ),
        "row1_010_last_10": occ[-10:],
    }

print("\nTesting Theta(f) for f = 10001000... (from v_tail = 0111...):")
# In test_exact_periodic_L: v_tail was 01110111..., so f_tail = 10001000...
print(check_Theta_of_f_tail([], [1, 0, 0, 0], K_max=400))
print(check_Theta_of_f_tail([1], [1, 0, 0, 0], K_max=400))
print(check_Theta_of_f_tail([0, 1], [1, 0, 0, 0], K_max=400))
print(check_Theta_of_f_tail([1, 0], [1, 0, 0, 0], K_max=400))

# 3. Check 00111 and 0001 and 0011 for InX up to K0 = 30!
# Wait: for K0 <= 30, 2^14 = 16384 is too big if done naively for 22..30,
# EXCEPT we can do DFS on f[0..m-1] pruning on InX? No, Theta(f) is ALWAYS InX!
# Instead, wait: if L[k] = period_word[(rot + k - K0) % p] for k >= K0,
# that determines zrow L t 1 for ALL t! Why check 2^{K0/2} prefixes?
# Even simpler: check backwards! No, forward simulation for K0=1..28 only takes 2^13 = 8192 for K0=27?
# Wait: for a FIXED K0, there are 2^((K0-1)//2) prefixes L[1..K0-1] satisfying InX!
# If we just test K0 = 20..26 for '00111' (period 5) and '0001' (period 4) and '0011' (period 4):
def search_InX_for_orbit(pw_str, K0_min, K0_max, sim_extra=40):
    pw = [int(c) for c in pw_str]
    p = len(pw)
    # Build prefixes iteratively: at depth K0, keep L[0..K0-1] and (Dm2, Dm1)
    prefixes = [([0, 1], 0, 1 << 1, 1)]
    hits = []
    for K0 in range(2, K0_max + 1):
        nxt = []
        for Lp, Dm2, Dm1, n in prefixes:
            if n % 2 == 1:
                for ab in (0, 1):
                    X = ((Dm1 >> 1) | Dm2) & ((1 << n) - 1)
                    s = 1
                    P = X
                    while s < n:
                        P ^= (P << s); s <<= 1
                    P &= (1 << n) - 1
                    Dn = (P << 2) ^ (((1 << (n + 2)) - 2) if ab else 0)
                    Dn &= (1 << (n + 2)) - 2
                    nxt.append((Lp + [(Dn >> (n + 1)) & 1], Dm1, Dn, n + 1))
            else:
                X = ((Dm1 >> 1) | Dm2) & ((1 << n) - 1)
                s = 1
                P = X
                while s < n:
                    P ^= (P << s); s <<= 1
                P &= (1 << n) - 1
                Dn = (P << 2) ^ ((1 << (n + 2)) - 2)
                Dn &= (1 << (n + 2)) - 2
                nxt.append((Lp + [(Dn >> (n + 1)) & 1], Dm1, Dn, n + 1))
        prefixes = nxt
        if K0 >= K0_min:
            # Test all prefixes against all rotations
            # Notice we only need to run zrow from K0 for sim_extra steps!
            # Wait: zrow L t 1 for t < K0-1 ALREADY satisfies InX by construction!
            #Wait: we just simulate zrow starting from t=0? No, for fast testing, pack into int!
            # Actually, even faster: compute row at t = K0 - 2 directly? No, len(Lp)=K0 is only ~28,
            # wait: for K0=25, len(prefixes) = 2^12 = 4096. 4096 * 5 rotations = 20480 tests * 50 steps = 1M ops (~0.3s in packed ints!).
            T_sim = K0 + sim_extra
            mask = (1 << (T_sim + 2)) - 2
            for rot in range(p):
                tail_int = 0
                for i in range(sim_extra + 5):
                    if pw[(rot + i) % p]:
                        tail_int |= 1 << (K0 + i)
                for Lp, _, _, _ in prefixes:
                    row = tail_int
                    for idx, b in enumerate(Lp):
                        if b:
                            row |= 1 << idx
                    ok = True
                    for t in range(T_sim - 2):
                        if t % 2 == 0 and not ((row >> 1) & 1):
                            ok = False
                            break
                        row = ((row >> 1) ^ (row | (row << 1))) & ~1
                    if ok:
                        hits.append((K0, rot, "".join(map(str, Lp))))
                        if len(hits) >= 3:
                            return hits
    return hits

print("\nSearching InX up to K0=25 for 00111, 0001, 0011, 00001, 00101, 1:")
for w in ["00111", "0001", "0011", "00001", "00101", "1", "0"]:
    h = search_InX_for_orbit(w, 2, 25, sim_extra=50)
    print(f"  {w}: {len(h)} hits (K0<=25)", h[:2])
