"""Probe:
1. Verify constructive proof that arbitrary f (no gap law) can avoid row-1 010 from K=0 forever,
   with Theta(f) non-FinSupp.
2. Check ALL 14 periodic orbits in Z_odd (and short periodic orbits in Y) for compatibility with InX
   for prefixes up to K0 = 32.
3. Deep beam search + DFS for {3,5}-gap-law v avoiding row-1 010 from various Kstart / prefixes.
"""
import json, time
from pathlib import Path
from itertools import product

OUT = Path(__file__).parent

def Fout(a, b, c):
    return c ^ (a | b)

BAD5 = {"00011", "01101", "10101", "11101"}
BAD5_PRE4 = {"0001", "0110", "1010", "1110"}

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

# ---------- Part 1: Constructive Theta(f) avoiding BAD5 at all depths >= 0 ----------
def test_constructive_arbitrary_f(J=500):
    """Build f[0..J-1] such that row 0 L[0..2J+2] has NO BAD5 window (hence row 1 has NO 010).
    Uses recon_aff / tri_even: at step j, L[2j+1] is fixed by f[0..j-1]; we pick f[j] so L[2j+2]
    avoids BAD5 ending at 2j+2 AND avoids 4-bit BAD5-prefix ending at 2j+2."""
    # Track a(t) = alt(f)(t) and anti-diagonals? Even simpler: maintain W_prev, W_cur as ints for row 0!
    # Wait: L[k] = recon a k 0. Using anti-diagonal D_n:
    # D_n[k] = recon a k (n-k). So D_n[n] = recon a n 0 = L[n]!!
    # Let's check! At n=1: D_1[1] = a(0) = 1. At n=2: D_2[2] = L[2] depends on a(1) = f(0)!
    #Wait: D_{2j+1}[2j+1] = L[2j+1] depends on a(0..2j), which uses f(0..j-1) and a(2j)=1!
    # Then D_{2j+2}[2j+2] = L[2j+2] flips with a(2j+1) = f(j)!
    f = []
    L = [0, 1]  # L[0]=0, L[1]=a(0)=1
    Dm2, Dm1 = 0, 1 << 1  # n=1, a(0)=1
    n = 1
    # verify D_1[1] = 1
    assert (Dm1 >> 1) & 1 == 1
    row1 = [0]
    for j in range(J):
        # Step n -> n+1 = 2j+2 uses a(2j+1) = f[j], wait!
        # Wait: index of a!
        # a(0)=1 -> n=1 -> D_1[1]=L[1].
        # a(1)=f(0) -> n=2 -> D_2[2]=L[2] (and D_2[1]=row1[1]).
        # a(2)=1 -> n=3 -> D_3[3]=L[3] (and D_3[2]=row1[2]).
        # So FIRST push a(2j+1)=f(j) to get L[2j+2], THEN push a(2j+2)=1 to get L[2j+3]!
        # Wait: at step j=0, L[0..1] = [0, 1] is ready; we choose L[2] by picking f[0].
        # Wait: at step j>=1, we ALREADY pushed a(2j)=1 at the end of step j-1, so L[2j+1] is already in L!
        # Let's check what we want L[2j+2] to be:
        w3 = "".join(map(str, L[-3:])) if len(L) >= 3 else ""
        w4 = "".join(map(str, L[-4:])) if len(L) >= 4 else ""
        # Check which b in (0, 1) are valid:
        valid_b = []
        for b in (0, 1):
            ok_a = (len(L) < 4) or ((w4 + str(b)) not in BAD5)
            ok_b = (len(L) < 3) or ((w3 + str(b)) not in BAD5_PRE4)
            if ok_a and ok_b:
                valid_b.append(b)
        assert valid_b, f"Stuck at j={j}, L[-4:]={w4}"
        # Prefer b=1 when valid so Theta(f) stays non-FinSupp!
        target_b = 1 if 1 in valid_b else valid_b[0]
        # Try f_bit = 0, check D_{n+1}[n+1]; if != target_b, use f_bit = 1
        D_try0 = step(Dm1, Dm2, n + 1, 0)
        b0 = (D_try0 >> (n + 1)) & 1
        if b0 == target_b:
            f_bit = 0
            Dn = D_try0
        else:
            f_bit = 1
            Dn = step(Dm1, Dm2, n + 1, 1)
            assert ((Dn >> (n + 1)) & 1) == target_b
        f.append(f_bit)
        L.append(target_b)
        row1.append((Dn >> n) & 1)
        Dm2, Dm1 = Dm1, Dn
        n += 1
        # Now push a(2j+2) = 1
        Dn2 = step(Dm1, Dm2, n + 1, 1)
        L.append((Dn2 >> (n + 1)) & 1)
        row1.append((Dn2 >> n) & 1)
        Dm2, Dm1 = Dm1, Dn2
        n += 1
    # Independently verify row1 has ZERO occurrences of 010 and L has ZERO occurrences of BAD5!
    occ_bad5 = [k for k in range(len(L) - 4) if "".join(map(str, L[k:k+5])) in BAD5]
    occ_010 = [k for k in range(len(row1) - 3) if (row1[k+1], row1[k+2], row1[k+3]) == (0, 1, 0)]
    return {
        "J": J,
        "len_L": len(L),
        "len_row1": len(row1),
        "occ_bad5_count": len(occ_bad5),
        "occ_010_count": len(occ_010),
        "L_ones_count": sum(L),
        "L_last_100": "".join(map(str, L[-100:])),
        "f_first_40": "".join(map(str, f[:40])),
        "v_first_40": "".join(str(1 - x) for x in f[:40]),
    }

# ---------- Part 2: Check periodic tails of L (from Z_odd and Y) for InX compatibility ----------
def check_periodic_tail_InX(period_word, max_K0=24, sim_extra=80):
    """Test whether L with L[1..K0-1] constrained by InX and L[k] = period_word[(k-K0)%p] for k>=K0
    can keep zrow L (2s) 1 = 1 for all s up to (K0 + sim_extra)//2."""
    p = len(period_word)
    pw = [int(c) for c in period_word]
    survivors = []
    # Build constrained prefixes L[1..K0-1] iteratively!
    # Wait: L[1..2m] satisfies InX up to 2*(m-1) iff L is a prefix of Theta(f[0..m-1])!
    # Even simpler: at each step s=0,1,..., (K0-2)//2, f[s] in {0,1} generates L[2s+1], L[2s+2] (with L[1]=1).
    # Wait: better, enumerate all K0 up to max_K0, and all rotations of period_word!
    # For a fixed K0 = 2*M + 1 (or 2*M), prefixes L[1..K0-1] satisfying InX up to K0-2 have 2^((K0-1)//2) choices!
    # For K0 <= 25, 2^12 = 4096 choices per (K0, rot)! Actually let's test K0 up to 21 (2^10 = 1024).
    for K0 in range(1, min(max_K0, 22)):
        # Generate all InX-valid prefixes L[1..K0-1]
        # Start with n=1, a(0)=1 -> L[1]=1.
        # Use DFS over f bits until length(L) >= K0
        prefixes = [([0, 1], 0, 1 << 1, 1)]  # (L, Dm2, Dm1, n)
        while prefixes and len(prefixes[0][0]) < K0:
            nxt_list = []
            for Lp, Dm2, Dm1, n in prefixes:
                if n % 2 == 1:
                    # next a(n) is f(n//2) in {0, 1}
                    for ab in (0, 1):
                        Dn = step(Dm1, Dm2, n + 1, ab)
                        nxt_list.append((Lp + [(Dn >> (n + 1)) & 1], Dm1, Dn, n + 1))
                else:
                    # next a(n) = 1
                    Dn = step(Dm1, Dm2, n + 1, 1)
                    nxt_list.append((Lp + [(Dn >> (n + 1)) & 1], Dm1, Dn, n + 1))
            prefixes = nxt_list
        # Now each prefix has len(L) == K0 (indices 0..K0-1)
        for rot in range(p):
            tail = [pw[(rot + i) % p] for i in range(sim_extra + 10)]
            for Lp, Dm2, Dm1, n in prefixes:
                #Simulate zrow L t 1 for t = 0 .. K0 + sim_extra - 1!
                #Wait: zrow L t 1 uses L[1..t+1].
                Lfull = Lp + tail
                # Fast row evolution! Wait: we just need zrow L t 1 for t <= K0 + sim_extra - 2
                T_sim = len(Lfull) - 1
                row = Lfull[:]
                ok = True
                f_tail = []
                for t in range(T_sim):
                    if t % 2 == 0 and row[1] != 1:
                        ok = False
                        break
                    if t % 2 == 1:
                        f_tail.append(row[1])
                    # step row: new_row[j] = row[j+1] ^ (row[j] | row[j-1]) for 1 <= j < len(row)-1
                    row = [0] + [row[j + 1] ^ (row[j] | row[j - 1]) for j in range(1, len(row) - 1)]
                if ok:
                    v_tail = [1 - x for x in f_tail]
                    # check if v_tail satisfies {3,5} gaps after some index
                    blacks = [i for i, b in enumerate(v_tail) if b]
                    gaps = [blacks[i + 1] - blacks[i] for i in range(len(blacks) - 1)]
                    survivors.append({
                        "word": period_word,
                        "K0": K0,
                        "rot": rot,
                        "prefix_L": "".join(map(str, Lp)),
                        "v_tail": "".join(map(str, v_tail)),
                        "gaps_tail": gaps[-10:],
                    })
                    if len(survivors) >= 5:
                        return survivors
    return survivors

# ---------- Part 3: Beam search for {3,5}-gap v maximizing row-1 010-free length ----------
def beam_search_gap(Kstart=0, beam_width=2000, max_steps=150):
    # State: (Dm1, Dm2, n, a2, a1, prefix_v_len, last_v_choices)
    # Start with v[0]=1 (or arbitrary short prefix if Kstart > 0)
    st0_ab = [1, 0]  # v[0]=1 -> a=[1,0]
    Dm2, Dm1 = 0, 1 << 1
    Dn = step(Dm1, Dm2, 2, 0)
    beam = [(Dn, Dm1, 2, 0, (Dn >> 1) & 1, [1])]
    best_depth = 1
    history = []
    for step_idx in range(max_steps):
        nxt_beam = []
        for Dm1, Dm2, n, a2, a1, vhist in beam:
            for g in (3, 5):
                vb = [0] * (g - 1) + [1]
                cDm1, cDm2, cn, ca2, ca1 = Dm1, Dm2, n, a2, a1
                ok = True
                for val in vb:
                    for ab in (1, 1 - val):
                        cn += 1
                        cDn = step(cDm1, cDm2, cn, ab)
                        cb = (cDn >> (cn - 1)) & 1
                        K = cn - 4
                        if K >= Kstart and (ca2, ca1, cb) == (0, 1, 0):
                            ok = False
                            break
                        ca2, ca1 = ca1, cb
                        cDm2, cDm1 = cDm1, cDn
                    if not ok:
                        break
                if ok:
                    best_depth = max(best_depth, cn - 1)
                    nxt_beam.append((cDm1, cDm2, cn, ca2, ca1, vhist[-20:] + [g]))
        if not nxt_beam:
            return {"Kstart": Kstart, "died_at_step": step_idx, "best_depth": best_depth, "history_tail": history[-5:]}
        # Keep diverse / deepest / or shortest? Keep deepest or sample up to beam_width
        nxt_beam.sort(key=lambda x: -x[2])
        beam = nxt_beam[:beam_width]
        history.append({"step": step_idx, "alive": len(nxt_beam), "max_n": beam[0][2], "min_n": beam[-1][2]})
    return {"Kstart": Kstart, "survived_all_steps": True, "best_depth": best_depth, "alive_final": len(beam), "history_tail": history[-5:]}

if __name__ == "__main__":
    t0 = time.time()
    print("=== Part 1: Constructive arbitrary f avoiding BAD5 ===")
    p1 = test_constructive_arbitrary_f(500)
    print(p1)

    print("=== Part 2: Periodic orbits in Z_odd compatible with InX ===")
    zodd_words = ['0', '1', '001', '0001', '0011', '00001', '00101', '00111', '000101', '0000001', '0001001', '0010011', '0011111', '00010001010011']
    p2_res = {}
    for w in zodd_words:
        s = check_periodic_tail_InX(w, max_K0=20, sim_extra=60)
        p2_res[w] = len(s)
        if s:
            print(f"  Orbit {w}: {len(s)} InX-survivors up to sim_extra=60! sample={s[0]}")
        else:
            print(f"  Orbit {w}: 0 InX-survivors")

    print("=== Part 3: Beam search {3,5}-gap v ===")
    p3_res = []
    for ks in (0, 20, 40, 80, 120, 160, 200):
        r = beam_search_gap(Kstart=ks, beam_width=3000, max_steps=150)
        p3_res.append(r)
        print(f"  Kstart={ks}:", r)

    out = {"part1": p1, "part2_zodd_InX": p2_res, "part3_beam": p3_res, "seconds": round(time.time() - t0, 2)}
    (OUT / "probe_arbitrary_and_orbits.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
