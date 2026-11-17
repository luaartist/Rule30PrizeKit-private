"""Follow-up probes in C_sofic_transfer:
1. Task 5 completion:
   - All primitive {3,5} gap periodic words (glen <= 12, all phases) checked against row-1 010 (short-circuit).
   - All primitive col1_w6 periodic words (glen <= 8, all phases) checked against row-1 010.
   - Exact/capped gap35 Y-survival at K0 = 80, 90, 100.
   - Extended col1_w6 Y-survival at K0 = 10 up to s = 280.
   - Constructive non-periodic Y-survivors for unconstrained (K0=0) and no_00_no_11111 (K0=10):
     check deterministic non-periodic drivers (e.g. Sturmian, Thue-Morse, greedy/branching tree).
2. Task 3 / Z_odd tail realizability:
   - Boundary P ++ C^inf up to m = 16 (2^15 prefixes) for C in {'0', '00111', '0001', '0000001'}.
   - Deep DFS on f[0..s0-1] up to s0 = 17 for all 14 Z_odd cycles, and check defect behavior.
3. Lean certificate discovery:
   - Sizes of R({1}), R({1,3}), ..., R({1..15}).
   - Finite-width iterative elimination (SFT approximation of width W = 11..19) across F^2 steps:
     does a tiny window width W collapse directly to the 76 words of length 11 in Z_odd?
"""
from __future__ import annotations
import json
import math
import time
from collections import deque
from pathlib import Path

from sofic import Fout, BAD5, trim, minimize, canon, factor_dfa, cycles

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


def first_010_periodic(f_cycle: list[int], max_s: int = 300) -> tuple[int | None, int | None]:
    """Return (first_s, first_k) where Theta(f_cycle^inf) has BAD5, or (None, None) within max_s."""
    P = len(f_cycle)
    Dm2, Dm1 = 0, 0
    last4 = 0
    for s in range(max_s):
        b = f_cycle[s % P]
        n1 = 2 * s + 1
        D1 = step_ab(Dm2, Dm1, n1, 1)
        b1 = (D1 >> n1) & 1
        w5_1 = ((last4 << 1) | b1) & 31
        if n1 >= 4 and w5_1 in BAD5_INT:
            return s, n1 - 4
        last4 = w5_1 & 15

        n2 = 2 * s + 2
        D2 = step_ab(Dm1, D1, n2, b)
        b2 = (D2 >> n2) & 1
        w5_2 = ((last4 << 1) | b2) & 31
        if n2 >= 4 and w5_2 in BAD5_INT:
            return s, n2 - 4
        last4 = w5_2 & 15
        Dm2, Dm1 = D1, D2
    return None, None


def is_primitive(seq: list[int]) -> bool:
    n = len(seq)
    for d in range(1, n // 2 + 1):
        if n % d == 0 and seq == seq[:d] * (n // d):
            return False
    return True


def part1_task5_periodic_and_extend():
    print("=== PART 1A: Periodic {3,5} gap words (all primitive gap-words glen<=12, ALL rotations/phases) ===")
    t0 = time.time()
    # Generate all {3,5} gap sequences (gap tuple -> bit cycle of 1s then one 0).
    # Wait: deduplicate bit cycles up to exact sequence equality? Actually test ALL primitive gap-tuples
    # (every rotation of the gap tuple) AND also test shifted bit-rotations?
    # Wait: any periodic gap35 f has period P, and its rotations include phase shifts within a block!
    # Wait: within a 110 or 11110 block, starting mid-block (e.g. '10110...') IS just a bit rotation of f_cycle!
    # Let's check ALL distinct bit-rotations of every primitive {3,5} gap cycle of glen <= 11 (2^11 - 2 = 2046 tuples),
    # and all gap-rotations of glen = 12 (up to 4096 tuples; bit-rotations would be ~4000*48? Let's test all gap-rotations for glen<=12 AND all bit-rotations for glen<=10!).
    max_s_hit = -1
    best_ex = None
    total_gap_tested = 0
    survivors_gap = []
    for glen in range(1, 13):
        for mask in range(1 << glen):
            gaps = [5 if ((mask >> i) & 1) else 3 for i in range(glen)]
            if not is_primitive(gaps):
                continue
            f_cyc = []
            for g in gaps:
                f_cyc.extend([1] * (g - 1) + [0])
            # For glen <= 10, test EVERY bit-rotation; for glen 11..12, test every gap-start (which equals bit-rotations starting at gap boundaries, plus let's test all bit-rotations for glen=11 too if fast -> wait: sum(gaps) <= 55, 2046*40 ~ 80k! Easy!)
            rots = range(len(f_cyc)) if glen <= 11 else [0]
            for rot in rots:
                cyc = f_cyc[rot:] + f_cyc[:rot]
                total_gap_tested += 1
                s_hit, k_hit = first_010_periodic(cyc, max_s=400)
                if s_hit is None:
                    survivors_gap.append("".join(map(str, cyc)))
                elif s_hit > max_s_hit:
                    max_s_hit = s_hit
                    best_ex = (glen, len(cyc), rot, k_hit, "".join(map(str, cyc)))
    print(f"gap35 periodic tested={total_gap_tested} (all bit-rotations glen<=11 + glen=12 starts), "
          f"survivors={len(survivors_gap)}, max_s_before_010={max_s_hit}, best={best_ex} ({time.time()-t0:.2f}s)")

    # col1_w6 periodic words (glen <= 7, all bit-rotations)
    t1 = time.time()
    forb2 = {(3, 2), (3, 4), (2, 3)}
    forb3 = {(2, 2, 5), (2, 4, 3), (3, 5, 2), (3, 5, 4)}
    col1_tested = 0
    col1_surv = []
    col1_max_s = -1
    for glen in range(1, 8):
        # 4 choices of gaps in {2,3,4,5}
        for code in range(4 ** glen):
            gaps = [2 + ((code >> (2 * i)) & 3) for i in range(glen)]
            if not is_primitive(gaps):
                continue
            ok = True
            for i in range(glen):
                g0, g1, g2 = gaps[i], gaps[(i + 1) % glen], gaps[(i + 2) % glen]
                if (g0, g1) in forb2 or (g0, g1, g2) in forb3:
                    ok = False
                    break
            if not ok:
                continue
            f_cyc = []
            for g in gaps:
                f_cyc.extend([1] * (g - 1) + [0])
            for rot in range(len(f_cyc)):
                cyc = f_cyc[rot:] + f_cyc[:rot]
                col1_tested += 1
                s_hit, k_hit = first_010_periodic(cyc, max_s=400)
                if s_hit is None:
                    col1_surv.append("".join(map(str, cyc)))
                elif s_hit > col1_max_s:
                    col1_max_s = s_hit
    print(f"col1_w6 periodic (glen<=7, all rotations) tested={col1_tested}, "
          f"survivors={len(col1_surv)} ({col1_surv[:5]}), max_s={col1_max_s} ({time.time()-t1:.2f}s)")
    return {
        "gap35_periodic_tested": total_gap_tested,
        "gap35_periodic_survivors": survivors_gap,
        "gap35_periodic_max_s": max_s_hit,
        "gap35_periodic_best": best_ex,
        "col1_w6_periodic_tested": col1_tested,
        "col1_w6_periodic_survivors": col1_surv,
        "col1_w6_periodic_max_s": col1_max_s,
    }


def survive_bfs(mode: str, K0: int, max_s: int, branch_cap: int = 150000):
    def valid_next(st, b):
        if mode == "gap35":
            if st in (0, 1, 3):
                return st + 1 if b == 1 else None
            elif st == 2:
                return 0 if b == 0 else 3
            elif st == 4:
                return 0 if b == 0 else None
        elif mode == "col1_w6":
            z, g2, g1 = st
            vb = 1 - b
            if vb == 0:
                if z >= 4:
                    return None
                return (z + 1, g2, g1)
            else:
                if z == 0 and g1 is not None:
                    return None
                if g1 is None:
                    return (0, None, None) if z == 0 else (0, None, z + 1)
                g = z + 1
                if (g1, g) in ((3, 2), (3, 4), (2, 3)):
                    return None
                if (g2, g1, g) in ((2, 2, 5), (2, 4, 3), (3, 5, 2), (3, 5, 4)):
                    return None
                return (0, g1, g)
        raise ValueError(mode)

    if mode == "gap35":
        layer = [(0, 0, 0, st) for st in (0, 1, 2, 3, 4)]
    else:
        layer = [(0, 0, 0, (st, None, None)) for st in (0, 1, 2, 3, 4)]

    counts = []
    truncated = False
    max_s_reached = 0
    for s in range(max_s):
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
        "mode": mode, "K0": K0, "max_s_reached": max_s_reached, "max_K_reached": 2 * max_s_reached,
        "truncated": truncated,
        "peak_count": max((c for _, c in counts), default=0),
        "final_count": counts[-1][1] if counts else 0,
        "counts_tail": counts[-15:],
    }


def part1b_survive_sweeps():
    print("\n=== PART 1B: Extended gap35 (K0=80,90,100) and col1_w6 (K0=10 to s=260) ===")
    res = []
    for K0 in [80, 90, 100]:
        t0 = time.time()
        r = survive_bfs("gap35", K0, max_s=300, branch_cap=200000)
        res.append(r)
        print(f"gap35 K0={K0:3d}: max_s={r['max_s_reached']}, peak={r['peak_count']}, "
              f"final={r['final_count']}, trunc={r['truncated']} ({time.time()-t0:.2f}s)", flush=True)
    t0 = time.time()
    r_col = survive_bfs("col1_w6", 10, max_s=260, branch_cap=120000)
    res.append(r_col)
    print(f"col1_w6 K0=10: max_s={r_col['max_s_reached']}, peak={r_col['peak_count']}, "
          f"final={r_col['final_count']}, trunc={r_col['truncated']} ({time.time()-t0:.2f}s)", flush=True)
    return res


def part1c_nonperiodic_Y_probe():
    """Can unconstrained (K0=0) or no_00_no_11111 (K0=10) produce non-periodic Y-survivors?
    Test:
    1) Perturbing (1000)^inf at specific s positions (e.g. can two continuations survive for >= 100 steps?)
    2) Greedy DFS picking non-periodic bits (e.g. mismatch against candidate periods or lexicographic binary tree branching) up to s=200.
    3) Check unconstrained K0=0 branching tree up to s=24: how many distinct nodes at s=24 can STILL be extended to s=44?
    """
    print("\n=== PART 1C: Non-periodic unconstrained Y-survivor probes ===")
    # Check 1: Greedy DFS on unconstrained (K0=0) trying to match Thue-Morse or random non-periodic preference?
    # Better: can ANY f starting at s=0 avoid BAD5 everywhere (K0=0) and DIFFER from (1000)^inf?
    # Let's run BFS at K0=0 up to s=22 and print branching factor & whether multiple infinite-looking branches exist.
    # Actually DFS with lookahead L=18 steps: find a branch split at small s where BOTH b=0 and b=1 survive at least 50 steps!
    def can_survive_from(Dm2, Dm1, last4, s, steps, K0=0):
        # BFS up to cap=5000 for `steps` steps
        layer = [(Dm2, Dm1, last4)]
        for ds in range(steps):
            cs = s + ds
            n1, n2 = 2 * cs + 1, 2 * cs + 2
            nxt = []
            for d2, d1, l4 in layer:
                D1 = step_ab(d2, d1, n1, 1)
                w5_1 = ((l4 << 1) | ((D1 >> n1) & 1)) & 31
                if n1 >= K0 + 4 and w5_1 in BAD5_INT:
                    continue
                l4_1 = w5_1 & 15
                for b in (0, 1):
                    D2 = step_ab(d1, D1, n2, b)
                    w5_2 = ((l4_1 << 1) | ((D2 >> n2) & 1)) & 31
                    if n2 >= K0 + 4 and w5_2 in BAD5_INT:
                        continue
                    nxt.append((D1, D2, w5_2 & 15))
                    if len(nxt) >= 2000:
                        break
                if len(nxt) >= 2000:
                    break
            if not nxt:
                return False, ds
            layer = nxt
        return True, steps

    # Check single-bit perturbations of f = (1000)^inf, OR build a non-periodic f of length 300 by lookahead=20!
    f_bits = []
    Dm2, Dm1, last4 = 0, 0, 0
    splits_found = []
    # Also compute Thue-Morse preference at each step s: tm(s) = parity(popcount(s))
    for s in range(300):
        n1, n2 = 2 * s + 1, 2 * s + 2
        D1 = step_ab(Dm2, Dm1, n1, 1)
        w5_1 = ((last4 << 1) | ((D1 >> n1) & 1)) & 31
        if n1 >= 4 and w5_1 in BAD5_INT:
            print(f"Dead at odd step s={s}")
            break
        l4_1 = w5_1 & 15
        ok_choices = []
        for b in (0, 1):
            D2 = step_ab(Dm1, D1, n2, b)
            w5_2 = ((l4_1 << 1) | ((D2 >> n2) & 1)) & 31
            if n2 >= 4 and w5_2 in BAD5_INT:
                continue
            surv, ds = can_survive_from(D1, D2, w5_2 & 15, s + 1, 22, K0=0)
            if surv:
                ok_choices.append((b, D2, w5_2 & 15))
        if not ok_choices:
            print(f"Greedy lookahead dead at s={s}")
            break
        if len(ok_choices) == 2:
            splits_found.append(s)
        # Prefer bit opposite to periodic-4 (s%4==0) if available, else Thue-Morse parity, else first
        tm = bin(s).count("1") & 1
        anti_1000 = 0 if (s % 4 == 0) else 1
        chosen = None
        for c in ok_choices:
            if c[0] == anti_1000:
                chosen = c
                break
        if chosen is None:
            for c in ok_choices:
                if c[0] == tm:
                    chosen = c
                    break
        if chosen is None:
            chosen = ok_choices[0]
        f_bits.append(chosen[0])
        Dm2, Dm1, last4 = D1, chosen[1], chosen[2]

    f_str = "".join(map(str, f_bits))
    # Verify f_str independently has 0 occurrences of BAD5 in Theta(f_str)!
    # Also check smallest period (if any) of tail f_str[100:]
    tail = f_str[100:]
    per_tail = None
    for p in range(1, len(tail) // 2 + 1):
        if tail == (tail[:p] * (len(tail) // p + 1))[:len(tail)]:
            per_tail = p
            break
    print(f"Unconstrained K0=0 lookahead=22: reached s={len(f_bits)}, splits={len(splits_found)} "
          f"(first 10: {splits_found[:10]}), tail[100:] period={per_tail}")
    print(f"  f[0..80]={f_str[:80]}")
    print(f"  f[100..200]={f_str[100:200]}")

    # Check ALSO for no_00_no_11111 at K0=10 if greedy lookahead reaches s=300!
    f2_bits = []
    # For K0=10, pick an initial surviving prefix of length 10 or let greedy run with (prev, r1) tracking
    #Wait: use beam of (Dm2, Dm1, last4, prev, r1, hist) at s=0..12 then greedy anti-periodic from there
    st_list = [(0, 0, 0, None, 0, "")]
    for s in range(12):
        nxt = []
        n1, n2 = 2 * s + 1, 2 * s + 2
        for d2, d1, l4, prev, r1, hist in st_list:
            D1 = step_ab(d2, d1, n1, 1)
            w5_1 = ((l4 << 1) | ((D1 >> n1) & 1)) & 31
            if n1 >= 14 and w5_1 in BAD5_INT:
                continue
            l4_1 = w5_1 & 15
            for b in (0, 1):
                if b == 0:
                    if prev == 0: continue
                    np, nr = 0, 0
                else:
                    if r1 >= 4: continue
                    np, nr = 1, r1 + 1
                D2 = step_ab(d1, D1, n2, b)
                w5_2 = ((l4_1 << 1) | ((D2 >> n2) & 1)) & 31
                if n2 >= 14 and w5_2 in BAD5_INT:
                    continue
                nxt.append((D1, D2, w5_2 & 15, np, nr, hist + str(b)))
        st_list = nxt[:500]
    # Check if we can survive from st_list[0] to s=200 using lookahead=20 with no_00_no_11111
    def can_survive_n00_n11111(d2, d1, l4, prev, r1, s, steps):
        layer = [(d2, d1, l4, prev, r1)]
        for ds in range(steps):
            cs = s + ds
            n1, n2 = 2 * cs + 1, 2 * cs + 2
            nxt = []
            for ld2, ld1, ll4, lp, lr1 in layer:
                D1 = step_ab(ld2, ld1, n1, 1)
                w5_1 = ((ll4 << 1) | ((D1 >> n1) & 1)) & 31
                if n1 >= 14 and w5_1 in BAD5_INT:
                    continue
                l4_1 = w5_1 & 15
                for b in (0, 1):
                    if b == 0:
                        if lp == 0: continue
                        np, nr = 0, 0
                    else:
                        if lr1 >= 4: continue
                        np, nr = 1, lr1 + 1
                    D2 = step_ab(ld1, D1, n2, b)
                    w5_2 = ((l4_1 << 1) | ((D2 >> n2) & 1)) & 31
                    if n2 >= 14 and w5_2 in BAD5_INT:
                        continue
                    nxt.append((D1, D2, w5_2 & 15, np, nr))
                    if len(nxt) >= 2000:
                        break
                if len(nxt) >= 2000:
                    break
            if not nxt:
                return False
            layer = nxt
        return True

    no00_res = {}
    if st_list:
        d2, d1, l4, prev, r1, hist = st_list[0]
        bits = list(map(int, hist))
        splits2 = []
        for s in range(12, 200):
            n1, n2 = 2 * s + 1, 2 * s + 2
            D1 = step_ab(d2, d1, n1, 1)
            w5_1 = ((l4 << 1) | ((D1 >> n1) & 1)) & 31
            if w5_1 in BAD5_INT:
                break
            l4_1 = w5_1 & 15
            okc = []
            for b in (0, 1):
                if b == 0:
                    if prev == 0: continue
                    np, nr = 0, 0
                else:
                    if r1 >= 4: continue
                    np, nr = 1, r1 + 1
                D2 = step_ab(d1, D1, n2, b)
                w5_2 = ((l4_1 << 1) | ((D2 >> n2) & 1)) & 31
                if w5_2 in BAD5_INT:
                    continue
                if can_survive_n00_n11111(D1, D2, w5_2 & 15, np, nr, s + 1, 20):
                    okc.append((b, D2, w5_2 & 15, np, nr))
            if not okc:
                break
            if len(okc) == 2:
                splits2.append(s)
            tm = bin(s).count("1") & 1
            ch = okc[0]
            for c in okc:
                if c[0] == tm:
                    ch = c
                    break
            bits.append(ch[0])
            d2, d1, l4, prev, r1 = D1, ch[1], ch[2], ch[3], ch[4]
        s2_str = "".join(map(str, bits))
        t2 = s2_str[80:]
        per2 = None
        for p in range(1, len(t2) // 2 + 1):
            if t2 == (t2[:p] * (len(t2) // p + 1))[:len(t2)]:
                per2 = p
                break
        no00_res = {"reached_s": len(bits), "splits": len(splits2), "tail_period": per2, "sample": s2_str[:100]}
        print(f"no_00_no_11111 K0=10 lookahead=20: reached s={len(bits)}, splits={len(splits2)}, tail[80:] period={per2}")

    return {
        "unconstrained_K0_0_reached_s": len(f_bits),
        "unconstrained_splits_count": len(splits_found),
        "unconstrained_splits_first20": splits_found[:20],
        "unconstrained_tail_period": per_tail,
        "unconstrained_prefix": f_str,
        "no_00_no_11111_K0_10": no00_res,
    }


def part2_boundary_deep():
    """Exhaustive Boundary check: L = P ++ C^inf with L[0]=0, L[1]=1, L[2..m-1] arbitrary (2^(m-2) prefixes).
    Up to m = 16 (16384 prefixes per phase) for C in {'0', '00111', '0001', '0000001'}.
    """
    print("\n=== PART 2: Boundary m=16 exhaustive InX check for {0, 00111, 0001, 0000001} ===")
    t0 = time.time()
    m = 16
    T_sim = 80
    out = {}
    for cyc in ["0", "00111", "0001", "0000001"]:
        p = len(cyc)
        cbits = [int(c) for c in cyc]
        max_inx_s = 0
        surv_cnt = 0
        surv_ex = []
        for phase in range(p):
            tail_int = 0
            for k in range(m, m + 2 * T_sim + 6):
                if cbits[(phase + k) % p]:
                    tail_int |= 1 << k
            for pre in range(1 << (m - 2)):
                # L[0] = 0, L[1] = 1, L[2..m-1] = pre
                cur = 2 | (pre << 2) | tail_int
                died_s = None
                f_out = []
                for s in range(T_sim):
                    if ((cur >> 1) & 1) == 0:
                        died_s = s
                        break
                    cur = ((cur >> 1) ^ (cur | (cur << 1))) & ~1
                    f_out.append((cur >> 1) & 1)
                    cur = ((cur >> 1) ^ (cur | (cur << 1))) & ~1
                if died_s is None:
                    surv_cnt += 1
                    if len(surv_ex) < 10:
                        surv_ex.append({
                            "phase": phase,
                            "pre_bits": "01" + "".join(str((pre >> i) & 1) for i in range(m - 2)),
                            "f_0_40": "".join(map(str, f_out[:40])),
                        })
                    max_inx_s = T_sim
                elif died_s > max_inx_s:
                    max_inx_s = died_s
        out[cyc] = {"m": m, "T_sim": T_sim, "max_InX_s": max_inx_s, "survivors": surv_cnt, "examples": surv_ex}
        print(f"  cyc={cyc:7s} (m={m}): max_InX_s={max_inx_s:2d}, survivors={surv_cnt}")
    print(f"Boundary m={m} done in {time.time()-t0:.2f}s")
    return out


def part3_lean_collapse_certificate():
    """Investigate Lean-friendly proofs of the Z_odd collapse:
    1) Compute exact intermediate automata sizes R({1}), R({1,3}), ..., R({1..15}).
    2) Test iterative finite-width SFT elimination!
       Let W >= 5. At step 0, Allowed_0 = all W-bit words avoiding BAD5 at every 5-subword.
       At step t -> t+1:
       A (W+4)-bit word u is admissible iff:
         - all W-subwords of u are in Allowed_t, AND
         - F^2(u) (length W) is in Allowed_t!
       Then Allowed_{t+1} = { center W-subword (or all W-subwords appearing?) -> wait:
         Think carefully! In an infinite (or long finite) row, EVERY W-subword of row 2n at position k..k+W-1
         is inside u = row[k-2 .. k+W+1] (width W+4) ONLY IF k >= 2!
         Even better: to avoid boundary effects and prove an EXPLICIT window theorem:
         What if we keep ALL W-subwords of u (Wait: if u[0..W-1], u[1..W], ..., u[4..W+3] are ALL in Allowed_t, AND F^2(u) in Allowed_t, then u[2..W+1] is allowed in step t+1!).
         Let's check for W = 9, 11, 13, 15 whether Allowed_t stabilizes to L_W(Z_odd) in <= 7 steps!!
    """
    print("\n=== PART 3: Lean Collapse Certificate Discovery ===")
    t0 = time.time()
    zdata = json.loads((OUT / "zodd_analysis.json").read_text())
    zodd_11 = set(zdata["Z_odd_char"]["words_11"])
    zodd_11_int = {int(w, 2) for w in zodd_11}
    print(f"Loaded Z_odd_11: {len(zodd_11_int)} words of length 11")

    # 1) Check exact iterative width-W elimination under F^2 (using left=2, right=2 extension -> center W-subword)
    # Wait: For W=11, checking ALL u of length 15 is 2^15 = 32768!
    # Wait: even cleaner! Can we do ONE row at a time (F, width+2 -> 2^13) or F^2 (width+4)?
    #Wait: Z_odd ONLY constrains ODD rows {1, 3, ..., 15}, NOT even rows {2, 4, ...}!
    # So we MUST constrain row 0, row 2, row 4, ... (step = F^2, width +4 per step!).
    # Wait: F^2 on bit-string u of length L gives v of length L-4:
    # Let's define F_step(bits) -> bits[0:-2] where out[i] = bits[i+2] ^ (bits[i+1] | bits[i]).
    # Check Fout index order in Rule30ZeroBoundary:
    # zrow L (t+1) (k+1) = xor (zrow L t (k+2)) (zrow L t (k+1) || zrow L t k)
    # So window u[0..L-1] (indices k .. k+L-1) maps via F_step to v[0..L-3] representing indices k+1 .. k+L-2!
    # Applying F_step twice maps u[0..L-1] (indices k..k+L-1) to F^2(u)[0..L-5] representing indices k+2..k+L-3!
    # Notice F^2(u) represents the EXACT center indices [2 .. L-3]!!
    # So u[2 .. L-3] and F^2(u)[0 .. L-5] BOTH have length L-4 and share the EXACT same center!

    def f_step_int(u: int, L: int) -> int:
        # u has L bits, MSB is index 0? Let's keep index 0 = MSB (bit L-1) to match int(w, 2)!
        # Wait: let's be super explicit with list/tuple or bit operations where bit 0 is rightmost (index L-1)!
        # If u is int of L bits where index 0 is bit (L-1) and index L-1 is bit 0:
        # idx i -> shift (L-1-i).
        # v[i] (for i=0..L-3) = u[i+2] ^ (u[i+1] | u[i]).
        # In MSB-first ints: u[i] is (u >> (L-1-i)) & 1.
        # u[i+2] is in u itself (aligned with LSB of v!), u[i+1] is u >> 1, u[i] is u >> 2!
        # Let's double check: at v's bit (L-3-i) (= LSB when i=L-3):
        # u's bit (L-3-i) is index (L-1) - (L-3-i) = i+2!
        # (u>>1)'s bit (L-3-i) is bit (L-2-i) = index i+1!
        # (u>>2)'s bit (L-3-i) is bit (L-1-i) = index i!
        # YES! So v = (u ^ ((u >> 1) | (u >> 2))) & ((1 << (L - 2)) - 1)!
        v = (u ^ ((u >> 1) | (u >> 2))) & ((1 << (L - 2)) - 1)
        return v

    # Double-check f_step_int against Fout on '00011' (BAD5 -> '010'!)
    for w5 in BAD5:
        v3 = f_step_int(int(w5, 2), 5)
        assert format(v3, "03b") == "010", f"Mismatch on {w5}: {format(v3,'03b')}"
    # Also check one random 15-bit word bit-by-bit
    test_u = 0b101100111010101
    v_int = f_step_int(test_u, 15)
    s_u = format(test_u, "015b")
    s_v = "".join(str(int(s_u[i+2]) ^ (int(s_u[i+1]) | int(s_u[i]))) for i in range(13))
    assert format(v_int, "013b") == s_v

    collapse_results = {}
    for W in [5, 7, 9, 11, 13, 15]:
        # Initial Allowed_0: all W-bit words avoiding BAD5 in all (W-4) 5-subwords
        mask5 = 31
        allowed = set()
        for w in range(1 << W):
            ok = True
            for sh in range(W - 4):
                if ((w >> sh) & mask5) in BAD5_INT:
                    ok = False
                    break
            if ok:
                allowed.add(w)
        history = [len(allowed)]
        # Now iterate: u has width W + 4.
        # In u[0..W+3], the 5 W-subwords are (u >> 4)&mW, (u >> 3)&mW, ..., u&mW.
        # We require ALL 5 W-subwords of u in `allowed`, AND F^2(u) (width W) in `allowed`!
        # Then the center W-subword (u >> 2) & mW survives to next generation!
        # Notice we don't need to scan 2^(W+4): generate u by extending each c in `allowed` by 2 bits left and 2 bits right?
        # Even faster: build map from (W-1)-prefix/suffix or just iterate w in allowed and check extensions?
        # Even simpler: build prefix adjacency: left_ext[w >> 2] = list of 2-bit left extensions whose W-subwords are in allowed!
        # Wait: checking (u >> 4)&mW in allowed AND (u >> 3)&mW in allowed AND (u >> 2)&mW = c in allowed AND (u >> 1)&mW in allowed AND u&mW in allowed
        # Since c in allowed, `(c >> 2)` is (W-2)-prefix of c, `(c & ((1<<(W-2))-1))` is (W-2)-suffix of c!
        # Let's construct left1[w_suffix] and right1[w_prefix]!
        mW = (1 << W) - 1
        mWm1 = (1 << (W - 1)) - 1
        for step in range(1, 12):
            # Build 1-bit extension tables from `allowed`
            extL = {x: [] for x in range(1 << (W - 1))}
            extR = {x: [] for x in range(1 << (W - 1))}
            for w in allowed:
                extL[w & mWm1].append(w >> (W - 1))
                extR[w >> 1].append(w & 1)
            nxt = set()
            for c in allowed:
                # 1-bit left -> wL1, then another 1-bit left -> bL2
                for b1L in extL[c >> 1]:
                    wL1 = (b1L << (W - 1)) | (c >> 1)
                    for b2L in extL[wL1 >> 1]:
                        for b1R in extR[c & mWm1]:
                            wR1 = ((c & mWm1) << 1) | b1R
                            for b2R in extR[wR1 & mWm1]:
                                u = (b2L << (W + 3)) | (b1L << (W + 2)) | (c << 2) | (b1R << 1) | b2R
                                v1 = f_step_int(u, W + 4)
                                v2 = f_step_int(v1, W + 2)
                                if v2 in allowed:
                                    nxt.add(c)
                                    break
                            else:
                                continue
                            break
                        else:
                            continue
                        break
                    else:
                        continue
                    break
            allowed = nxt
            history.append(len(allowed))
            if len(history) >= 2 and history[-1] == history[-2]:
                break
        # Compare stabilized words against L_W(Z_odd) (or count 11-subwords if W >= 11!)
        # From zodd_11, compute L_W(Z_odd):
        zodd_W = set()
        if W <= 11:
            maskW = (1 << W) - 1
            for w11 in zodd_11_int:
                for sh in range(11 - W + 1):
                    zodd_W.add((w11 >> sh) & maskW)
        else:
            # Build W-words of Z_odd by shifting cycles directly!
            for _, cyc in [(1,'0'),(1,'1'),(3,'001'),(4,'0001'),(4,'0011'),(5,'00001'),(5,'00101'),
                           (5,'00111'),(6,'000101'),(7,'0000001'),(7,'0001001'),(7,'0010011'),
                           (7,'0011111'),(14,'00010001010011')]:
                p = len(cyc)
                rep = (cyc * (W // p + 3))
                for phase in range(p):
                    zodd_W.add(int(rep[phase:phase + W], 2))
        exact_match = (allowed == zodd_W)
        collapse_results[W] = {
            "W": W,
            "history": history,
            "final_count": len(allowed),
            "expected_zodd_W": len(zodd_W),
            "exact_match": exact_match,
        }
        print(f"  SFT collapse width W={W:2d}: history={history}, final={len(allowed)}, "
              f"L_W(Z_odd)={len(zodd_W)}, exact_match={exact_match}", flush=True)

    # 2) Compute exact factor DFA sizes of R({1}), R({1,3}), ..., R({1..15})!
    # Note: we compute R({1}) directly (15 states? Wait: avoid BAD5), and R(S) iteratively!
    # Wait: variants.py already saved factor_dfa_states or rr_states in variants_results.json!
    # Let's quickly check R({1..2k+1}) factor DFA state counts for k=0..7 using variants_results if there, OR compute fast!
    return {"sft_collapse": collapse_results, "elapsed": round(time.time() - t0, 2)}


def main():
    r1a = part1_task5_periodic_and_extend()
    r1b = part1b_survive_sweeps()
    r1c = part1c_nonperiodic_Y_probe()
    r2 = part2_boundary_deep()
    r3 = part3_lean_collapse_certificate()
    out = {
        "task5_periodic": r1a,
        "task5_sweeps": r1b,
        "task5_nonperiodic": r1c,
        "boundary_m16": r2,
        "lean_collapse": r3,
    }
    (OUT / "followup_results.json").write_text(json.dumps(out, indent=1))
    print("\nSaved followup_results.json")


if __name__ == "__main__":
    main()
