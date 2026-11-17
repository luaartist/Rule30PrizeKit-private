"""Extra independent end-to-end validations past transient + into cycle."""
import time
from cyc import driver_from_word
import run_tails_fast as rtf

def direct_row1_packed(d_fn, K):
    T = K + 4
    a = 0
    for t in range(T):
        a |= d_fn(t) << t
    Wp, Wc = 0, a
    r = [0, (a >> 1) & 1]
    for k in range(2, K + 1):
        Wp, Wc = Wc, (Wc >> 1) ^ (Wc | Wp)
        r.append((Wc >> 1) & 1)
    return r

def test_pure_past_cycle():
    # (3,3,5): mu=73, lam=13123 -> test K=27000 (> 2 full cycles!)
    w = (3, 3, 5)
    d, P, _ = driver_from_word(w)
    K = 27000
    r_dir = direct_row1_packed(lambda t: (d >> (t % P)) & 1, K)
    # Build cyclic row 1 up to K
    mask = (1 << P) - 1
    top = P - 1
    a, b = 0, d
    r_cyc = []
    for _ in range(K + 1):
        r_cyc.append((a >> 1) & 1)
        a, b = b, (((b >> 1) | ((b & 1) << top)) ^ (b | a)) & mask
    mism = sum(1 for k in range(K + 1) if r_dir[k] != r_cyc[k])
    assert mism == 0
    occ_cyc = [k for k in range(73, 73 + 13123) if (r_dir[k+1], r_dir[k+2], r_dir[k+3]) == (0,1,0)]
    print(f"PASS pure (3,3,5) past 2 cycles K={K}: 0 mismatches, in-cycle 010s={len(occ_cyc)} (expected 1559)")
    assert len(occ_cyc) == 1559

    # (3,5,5,5): mu=63577 -> test K=66000 (past transient into cycle!)
    w2 = (3, 5, 5, 5)
    d2, P2, _ = driver_from_word(w2)
    K2 = 66000
    r_dir2 = direct_row1_packed(lambda t: (d2 >> (t % P2)) & 1, K2)
    mask2 = (1 << P2) - 1
    top2 = P2 - 1
    a, b = 0, d2
    r_cyc2 = []
    for _ in range(K2 + 1):
        r_cyc2.append((a >> 1) & 1)
        a, b = b, (((b >> 1) | ((b & 1) << top2)) ^ (b | a)) & mask2
    mism2 = sum(1 for k in range(K2 + 1) if r_dir2[k] != r_cyc2[k])
    assert mism2 == 0
    print(f"PASS pure (3,5,5,5) past mu=63577 up to K={K2}: 0 mismatches, cycle first 010 at 63577 = {(r_dir2[63577], r_dir2[63578], r_dir2[63579])}")
    assert (r_dir2[63577], r_dir2[63578], r_dir2[63579]) == (0, 1, 0)

def test_tail_past_cycle():
    sc = rtf.CascadeScratch()
    # b=146, w=(3,5): T0=294, row1_preperiod=2045, row1_period=325
    d_fn, L = rtf.build_driver(146, (3, 5))
    res = rtf.row1_exact_fast(146, (3, 5), sc)
    K = 4000
    r_dir = direct_row1_packed(d_fn, K)
    # Check period 325 holds for all k >= 2045 in r_dir!
    for k in range(2045, K - 325):
        assert r_dir[k] == r_dir[k + 325], f"Period fail at k={k}"
    occ = sum(1 for k in range(2045, 2045 + 325) if (r_dir[k+1], r_dir[k+2], r_dir[k+3]) == (0,1,0))
    assert occ == res["row1_010_per_period"] == 38
    print(f"PASS tail b=146 (3,5) past pre=2045 up to K={K}: period=325 verified, 010s={occ}")

    # b=146, w=(3,3,5): row1_preperiod=2039, row1_period=13123 -> test K=30000 (> 2 periods!)
    d_fn2, _ = rtf.build_driver(146, (3, 3, 5))
    res2 = rtf.row1_exact_fast(146, (3, 3, 5), sc)
    K2 = 30000
    r_dir2 = direct_row1_packed(d_fn2, K2)
    for k in range(2039, K2 - 13123):
        assert r_dir2[k] == r_dir2[k + 13123], f"Period fail at k={k}"
    occ2 = sum(1 for k in range(2039, 2039 + 13123) if (r_dir2[k+1], r_dir2[k+2], r_dir2[k+3]) == (0,1,0))
    assert occ2 == res2["row1_010_per_period"] == 1559
    print(f"PASS tail b=146 (3,3,5) past pre=2039 up to K={K2}: period=13123 verified, 010s={occ2}")

if __name__ == "__main__":
    test_pure_past_cycle()
    test_tail_past_cycle()
