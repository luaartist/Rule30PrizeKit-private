"""Task 2/3 & Task 5 investigations:
1. Space-time diagram of Theta(1000^inf) and zrow(P ++ C^inf) for C in {00111, 0001, 0000001}
   to test absorption / ether barrier / InX survival.
2. Exact 8-shift test on u_empty (S=20000): occurrences of row-1 010 in Theta(sigma^n(!v)) for n=0..7,
   max gap of union, and whether Psi empty ever enters L_11(Z_odd) for long runs.
3. Task 5: Staying in Y = F^{-1}(010-free) forever under Theta f:
   - Unconstrained f (tree branching, non-periodic construction?)
   - no_00, no_00+no_11111, col1Forbidden (width 6)
   - {3,5} gap-law f (from s=0 with various K0, and from arbitrary prefixes f[0..S-1], and periodic gap words).
"""
from __future__ import annotations
import json, random
from collections import deque
from pathlib import Path

from sofic import Fout, BAD5, ground_truth

OUT = Path(__file__).parent
BAD5_INT = {int(w, 2) for w in BAD5}


def step_ab(Dm2: int, Dm1: int, n: int, abit: int) -> int:
    mask = ((1 << (n + 1)) - 1) & ~1
    Y = ((Dm1 << 1) | (Dm2 << 2)) & (mask & ~3)
    Z = (abit << 1) ^ Y
    Dn = Z
    sh = 1
    while sh <= n:
        Dn ^= (Dn << sh)
        sh <<= 1
    return Dn & mask


def zrow_sim(L_list: list[int], T: int) -> list[list[int]]:
    """Simulate zrow L t k for t = 0..T, k = 0..len(L_list)-1-T."""
    rows = [[0] + L_list[1:]]
    for t in range(T):
        prev = rows[-1]
        nxt = [0]
        for k in range(1, len(prev) - 1):
            nxt.append(prev[k + 1] ^ (prev[k] | prev[k - 1]))
        rows.append(nxt)
    return rows


def part1_ether_and_cycles():
    print("=== PART 1: Space-time of Theta((1000)^inf) and boundary tests on {00111, 0001, 0000001} ===")
    # Theta((1000)^inf): f = 1,0,0,0, 1,0,0,0, ...
    f = [1 if s % 4 == 0 else 0 for s in range(30)]
    Dm2, Dm1 = 0, 0
    th = [0]
    for s in range(25):
        D1 = step_ab(Dm2, Dm1, 2 * s + 1, 1)
        th.append((D1 >> (2 * s + 1)) & 1)
        D2 = step_ab(Dm1, D1, 2 * s + 2, f[s])
        th.append((D2 >> (2 * s + 2)) & 1)
        Dm2, Dm1 = D1, D2
    print("Theta(1000^inf)[0..45]:", "".join(map(str, th[:46])))
    rows = zrow_sim(th, 16)
    for t in range(12):
        print(f"  t={t:2d}:", "".join(map(str, rows[t][:32])))

    # Also test: for C in {'00111', '0001', '0000001'}, let L = P ++ C^inf where P has length m-1=12.
    # For 200 random P's (and also small exhaustive m=8 -> 2^7=128 P's), how long can InX hold?
    # Note: we only need L up to m + 2*T_max to know zrow L t 1 for t <= 2*T_max!
    boundary_stats = {}
    for cyc in ["00111", "0001", "0000001"]:
        p = len(cyc)
        cbits = [int(c) for c in cyc]
        max_inx_s = 0
        examples_long = []
        # Exhaustive over m = 11 (10 free bits = 1024 prefixes) and all phases 0..p-1
        m = 11
        T_sim = 80
        for phase in range(p):
            tail = [cbits[(phase + k) % p] for k in range(m, m + 2 * T_sim + 10)]
            for pre in range(1 << (m - 1)):
                L = [0] + [(pre >> i) & 1 for i in range(m - 1)] + tail
                # check InX up to T_sim (even t = 0, 2, ..., 2*(T_sim-1))
                # Actually compute zrow column 1 fast using bit-packed row!
                row_int = 0
                for k, b in enumerate(L):
                    row_int |= b << k
                mask_all = (1 << len(L)) - 1
                died_s = None
                f_out = []
                cur = row_int
                for s in range(T_sim):
                    if ((cur >> 1) & 1) != 1:
                        died_s = s
                        break
                    # step 1
                    cur = ((cur >> 1) ^ (cur | (cur << 1))) & ~1
                    f_out.append((cur >> 1) & 1)
                    # step 2
                    cur = ((cur >> 1) ^ (cur | (cur << 1))) & ~1
                if died_s is None:
                    max_inx_s = max(max_inx_s, T_sim)
                    examples_long.append({
                        "phase": phase, "pre": bin(pre),
                        "f_out_first40": "".join(map(str, f_out[:40])),
                    })
                else:
                    max_inx_s = max(max_inx_s, died_s)
        boundary_stats[cyc] = {
            "m": m, "T_sim": T_sim, "max_InX_s_before_fail": max_inx_s,
            "num_surviving_T_sim": len(examples_long),
            "sample_survivors": examples_long[:5],
        }
        print(f"Boundary m={m} on ({cyc})^inf: max_InX_s={max_inx_s}, survivors={len(examples_long)}")
        for ex in examples_long[:3]:
            print(" ", ex)
    return boundary_stats


def part2_8shift_u_empty():
    print("\n=== PART 2: 8-shift 010 test on u_empty (S=20000) ===")
    u, psi, row1 = ground_truth(20000)
    # Build Z_odd 11-factors from zodd_analysis.json
    za = json.loads((OUT / "zodd_analysis.json").read_text())
    zodd_11 = set(za["Z_odd_words_len_11"])

    # Check how often 11-windows of Psi empty lie in Z_odd, and max consecutive run in Z_odd or Y
    psi_str = "".join(map(str, psi))
    in_zodd_11 = [i for i in range(len(psi_str) - 10) if psi_str[i:i + 11] in zodd_11]
    max_run_zodd = 0
    cur_run = 0
    prev_i = -2
    for i in in_zodd_11:
        if i == prev_i + 1:
            cur_run += 1
        else:
            cur_run = 1
        max_run_zodd = max(max_run_zodd, cur_run)
        prev_i = i

    # Now compute row1 occurrences of 010 for each shift n = 0..7!
    # By zrow_Theta_even, zrow(Theta(!v), 2n+1, k) = zrow(Theta(sigma^n(!v)), 1, k)!
    # Let's compute zrow(Psi empty, t, k) directly for t = 0..15 AND verify vs Theta(sigma^n(!v))!
    # Wait: even simpler, compute recon(a_n, k, 1) for n=0..7 using bit-packed W!
    shift_occ = {}
    union_occ = set()
    T = 2 * 20000
    a_full = 0
    for t in range(T):
        a_full |= (1 if t % 2 == 0 else 1 - u[t // 2]) << t

    for n in range(8):
        a_n = a_full >> (2 * n)
        K_MAX = T - 2 * n - 2
        Wp, Wc = 0, a_n
        r1 = [0, (a_n >> 1) & 1]
        for k in range(2, K_MAX + 1):
            Wn = (Wc >> 1) ^ (Wc | Wp)
            Wp, Wc = Wc, Wn
            r1.append((Wc >> 1) & 1)
        occ = [k for k in range(0, len(r1) - 4) if (r1[k + 1], r1[k + 2], r1[k + 3]) == (0, 1, 0)]
        gaps = [occ[i + 1] - occ[i] for i in range(len(occ) - 1)]
        shift_occ[n] = {
            "count": len(occ),
            "first_5": occ[:5],
            "last_5": occ[-5:],
            "max_gap": max(gaps) if gaps else None,
        }
        union_occ.update(occ)
        print(f"Shift n={n}: count={len(occ)}, first={occ[:5]}, last={occ[-3:]}, max_gap={max(gaps)}")

    u_sorted = sorted(union_occ)
    ugaps = [u_sorted[i + 1] - u_sorted[i] for i in range(len(u_sorted) - 1)]
    print(f"UNION of 8 shifts: count={len(u_sorted)}, max_gap={max(ugaps)}, first10={u_sorted[:10]}, last5={u_sorted[-5:]}")
    print(f"Psi empty windows in L_11(Z_odd): {len(in_zodd_11)} out of {len(psi_str)-10}, max_run={max_run_zodd}")

    return {
        "psi_in_Z_odd_11_count": len(in_zodd_11),
        "psi_max_consecutive_Z_odd_11": max_run_zodd,
        "shift_occ_summary": shift_occ,
        "union_count": len(u_sorted),
        "union_max_gap": max(ugaps),
        "union_first_10": u_sorted[:10],
        "union_last_10": u_sorted[-10:],
    }


def survive_Y_search(mode: str, K0: int, max_s: int, init_prefix: list[int] | None = None, branch_cap: int = 50000):
    """Test how far f can survive avoiding row-1 010 (i.e. BAD5 in Theta f) from depth K0 onward!
    Theta f depth k has 5-windows ending at k >= 4 (starting at k-4).
    A row-1 010 at K..K+3 corresponds to Theta f[K..K+4] in BAD5.
    So avoiding row-1 010 from K0 onward means: NO k >= K0+4 has Theta f[k-4..k] in BAD5.
    At step s (adding Theta f[2s+1] and Theta f[2s+2]):
    We check k = 2s+1 (if k >= K0+4) and k = 2s+2 (if k >= K0+4)!
    Maintain state: (Dm2, Dm1, last4_int, mode_state).
    """
    init_prefix = init_prefix or []
    # Advance through init_prefix if any
    def valid_next(st, b):
        if mode == "unconstrained":
            return 0
        elif mode == "no_00":
            return None if (st == 0 and b == 0) else b
        elif mode == "no_00_no_11111":
            # st = (prev_bit, run_of_1s)
            prev, r1 = st
            if b == 0:
                return None if prev == 0 else (0, 0)
            else:
                return None if r1 >= 4 else (1, r1 + 1)
        elif mode == "gap35":
            if st in (0, 1, 3):
                return st + 1 if b == 1 else None
            elif st == 2:
                return 0 if b == 0 else 3
            elif st == 4:
                return 0 if b == 0 else None
        elif mode == "col1_w6":
            # Complemented col1Forbidden from Rule30PeriodTwoWidth6:
            # v = 1 - f has no 11, no 00000, no gaps 21, 23, 12, 114, 132, 241, 243!
            # Remember in Rule30PeriodTwoWidth6:
            # g21 = [T, F, F, T, F, T] => gaps (3, 2)!
            # g23 = [T, F, F, T, F, F, F, T] => gaps (3, 4)!
            # g12 = [T, F, T, F, F, T] => gaps (2, 3)!
            # g114 = [T, F, T, F, T, F, F, F, F, T] => gaps (2, 2, 5)!
            # g132 = [T, F, T, F, F, F, T, F, F, T] => gaps (2, 4, 3)!
            # g241 = [T, F, F, T, F, F, F, F, T, F, T] => gaps (3, 5, 2)!
            # g243 = [T, F, F, T, F, F, F, F, T, F, F, F, T] => gaps (3, 5, 4)!
            # Wait: let's track last 13 bits of v = 1 - f, or gap-tuple (cur_run_0s, prev_gaps)!
            # In v: st = (zeros_since_last_1, g_m2, g_m1)
            # No 11 => gap >= 2; no 00000 => zeros_since_last_1 <= 4 (gap <= 5)!
            z, g2, g1 = st
            vb = 1 - b
            if vb == 0:
                if z >= 4:
                    return None  # 00000 in v!
                return (z + 1, g2, g1)
            else:
                if z == 0 and g1 is not None:
                    return None  # 11 in v!
                if g1 is None:
                    return (0, None, None) if z == 0 else (0, None, z + 1)
                g = z + 1
                if (g1, g) in ((3, 2), (3, 4), (2, 3)):
                    return None
                if (g2, g1, g) in ((2, 2, 5), (2, 4, 3), (3, 5, 2), (3, 5, 4)):
                    return None
                return (0, g1, g)
        raise ValueError(mode)

    if mode == "unconstrained":
        init_states = [0]
    elif mode == "no_00":
        init_states = [None]
    elif mode == "no_00_no_11111":
        init_states = [(None, 0)]
    elif mode == "gap35":
        init_states = [0, 1, 2, 3, 4]
    elif mode == "col1_w6":
        init_states = [(0, None, None), (1, None, None), (2, None, None), (3, None, None), (4, None, None)]

    # Use BFS layer by layer (up to branch_cap per layer!) OR DFS if small
    # Wait: for gap35, branching is tiny, so BFS with cap=50000 is exact unless > 50000!
    layer = []
    for ist in init_states:
        Dm2, Dm1 = 0, 0
        last4 = 0  # theta[0] = 0
        st = ist
        ok = True
        for s_idx, b in enumerate(init_prefix):
            n1 = 2 * s_idx + 1
            D1 = step_ab(Dm2, Dm1, n1, 1)
            b1 = (D1 >> n1) & 1
            w5_1 = ((last4 << 1) | b1) & 31
            if n1 >= K0 + 4 and w5_1 in BAD5_INT:
                ok = False; break
            last4 = w5_1 & 15
            n2 = 2 * s_idx + 2
            D2 = step_ab(Dm1, D1, n2, b)
            b2 = (D2 >> n2) & 1
            w5_2 = ((last4 << 1) | b2) & 31
            if n2 >= K0 + 4 and w5_2 in BAD5_INT:
                ok = False; break
            last4 = w5_2 & 15
            Dm2, Dm1 = D1, D2
            st = valid_next(st, b)
            if st is None:
                ok = False; break
        if ok:
            layer.append((Dm2, Dm1, last4, st))

    s_start = len(init_prefix)
    counts = []
    truncated = False
    max_s_reached = s_start - 1 if not layer else s_start
    for s in range(s_start, max_s):
        nxt_layer = []
        n1 = 2 * s + 1
        n2 = 2 * s + 2
        for Dm2, Dm1, last4, st in layer:
            D1 = step_ab(Dm2, Dm1, n1, 1)
            b1 = (D1 >> n1) & 1
            w5_1 = ((last4 << 1) | b1) & 31
            if n1 >= K0 + 4 and w5_1 in BAD5_INT:
                continue
            l4_1 = w5_1 & 15
            for b in (0, 1):
                nst = valid_next(st, b)
                if nst is None:
                    continue
                D2 = step_ab(Dm1, D1, n2, b)
                b2 = (D2 >> n2) & 1
                w5_2 = ((l4_1 << 1) | b2) & 31
                if n2 >= K0 + 4 and w5_2 in BAD5_INT:
                    continue
                nxt_layer.append((D1, D2, w5_2 & 15, nst))
                if len(nxt_layer) >= branch_cap:
                    truncated = True
                    break
            if truncated:
                break
        if not nxt_layer:
            counts.append((s, 0))
            break
        max_s_reached = s + 1
        counts.append((s, len(nxt_layer)))
        layer = nxt_layer
        if truncated:
            break
    return {
        "mode": mode, "K0": K0, "init_prefix_len": len(init_prefix),
        "max_s_reached": max_s_reached, "max_K_reached": 2 * max_s_reached,
        "truncated": truncated,
        "counts_sample": counts[:15] + (counts[-10:] if len(counts) > 15 else []),
        "final_count": counts[-1][1] if counts else 0,
    }


def part3_task5_probes():
    print("\n=== PART 3: Task 5 (Staying in Y = F^-1(010-free)) ===")
    results = []
    for mode in ["unconstrained", "no_00", "no_00_no_11111", "col1_w6", "gap35"]:
        for K0 in [0, 10, 20, 40]:
            if mode in ("unconstrained", "no_00", "no_00_no_11111") and K0 > 20:
                continue
            r = survive_Y_search(mode, K0, max_s=120, branch_cap=50000)
            results.append(r)
            print(f"{mode:16s} K0={K0:2d}: max_s={r['max_s_reached']:3d} (K={r['max_K_reached']:3d}), "
                  f"final_cnt={r['final_count']}, trunc={r['truncated']}", flush=True)

    # Also test: gap35 AFTER an unconstrained prefix of length S=8 (all 256 prefixes!) with K0 = 2*S = 16!
    print("\n--- Testing ALL 256 unconstrained prefixes of length S=8 followed by gap35 from s=8 (K0=16) ---")
    max_s_all = 0
    best_pre = None
    for pre_int in range(256):
        pre = [(pre_int >> i) & 1 for i in range(8)]
        # Wait: at s=8, gap35 can start in any of 5 states (by setting init_prefix ONLY for Theta, not gap35!)
        # Let's check using a small helper!
        Dm2, Dm1, last4 = 0, 0, 0
        ok = True
        for s_idx, b in enumerate(pre):
            D1 = step_ab(Dm2, Dm1, 2 * s_idx + 1, 1)
            last4 = ((last4 << 1) | ((D1 >> (2 * s_idx + 1)) & 1)) & 15
            D2 = step_ab(Dm1, D1, 2 * s_idx + 2, b)
            last4 = ((last4 << 1) | ((D2 >> (2 * s_idx + 2)) & 1)) & 15
            Dm2, Dm1 = D1, D2
        # Now run gap35 from s=8..120, checking BAD5 from K0=16 (k>=20)
        layer = [(Dm2, Dm1, last4, st) for st in (0, 1, 2, 3, 4)]
        for s in range(8, 120):
            nxt = []
            n1, n2 = 2 * s + 1, 2 * s + 2
            for d2, d1, l4, st in layer:
                D1 = step_ab(d2, d1, n1, 1)
                w5_1 = ((l4 << 1) | ((D1 >> n1) & 1)) & 31
                if n1 >= 20 and w5_1 in BAD5_INT:
                    continue
                l4_1 = w5_1 & 15
                choices = [1] if st in (0, 1, 3) else ([0, 1] if st == 2 else [0])
                for b in choices:
                    nst = (st + 1) if (b == 1) else 0
                    D2 = step_ab(d1, D1, n2, b)
                    w5_2 = ((l4_1 << 1) | ((D2 >> n2) & 1)) & 31
                    if n2 >= 20 and w5_2 in BAD5_INT:
                        continue
                    nxt.append((D1, D2, w5_2 & 15, nst))
            if not nxt:
                if s > max_s_all:
                    max_s_all = s
                    best_pre = "".join(map(str, pre))
                break
            layer = nxt
        else:
            max_s_all = 120
            best_pre = "".join(map(str, pre))
            print("  SURVIVED TO s=120! prefix=", best_pre)
    print(f"All 256 prefixes (S=8) + gap35: max_s_reached={max_s_all}, best_pre={best_pre}")
    return results, {"S8_gap35_max_s": max_s_all, "best_pre": best_pre}


def main():
    b_stats = part1_ether_and_cycles()
    shift_stats = part2_8shift_u_empty()
    t5_res, s8_res = part3_task5_probes()
    (OUT / "task5_and_ether_results.json").write_text(json.dumps({
        "boundary_stats": b_stats,
        "u_empty_8shifts": shift_stats,
        "task5_Y_survival": t5_res,
        "task5_S8_gap35": s8_res,
    }, indent=1))


if __name__ == "__main__":
    main()
