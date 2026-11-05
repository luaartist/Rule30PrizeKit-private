#!/usr/bin/env python3
"""
Exact Lean-Aligned 2-Adic Post-Fault Diagonal Transducer Analysis for Branch C Delta_C = 3 (M = 2*k0 + 3)
Matches BranchC_BareSeparator.lean:
  - alternatingTriangleValue 0 r = decide (r % 2 = 0)
  - alternatingTriangleValue 1 r = decide (r % 4 != 3)
  - alternatingTriangleValue (d + 2) r = recoverLeftBit (alt (d + 1) r) (alt d r) (alt (d + 1) (r + 1))
  - recoverLeftBit q r next_q = xor next_q (q || r)
"""

import json

def recover_left_bit(q, r, next_q):
    return next_q ^ (q or r)

def build_alt_triangle():
    memo = {}
    def rec(d, r):
        if d == 0:
            return (r % 2 == 0)
        if d == 1:
            return (r % 4 != 3)
        key = (d, r)
        if key not in memo:
            memo[key] = recover_left_bit(rec(d - 1, r), rec(d - 2, r), rec(d - 1, r + 1))
        return memo[key]
    return [[rec(d, r) for r in range(4)] for d in range(7)]

ALT_TRI = build_alt_triangle()

def alt_tri(d, r):
    return ALT_TRI[d % 7][r % 4]

def recon_left_from_tail(tail_bits, m, r):
    """
    Evaluate reconLeft for shifted carrier b'(i) = b(k0 + 2 + i) at depth m, row r.
    """
    memo = {}
    def rec(d, row):
        if d == 0:
            return (row % 2 == 0)
        if d == 1:
            if row % 2 == 0:
                return True
            idx = row // 2
            b_val = tail_bits[idx] if idx < len(tail_bits) else False
            return not b_val
        key = (d, row)
        if key not in memo:
            memo[key] = recover_left_bit(rec(d - 1, row), rec(d - 2, row), rec(d - 1, row + 1))
        return memo[key]
    return rec(m, r)

def post_fault_vec(tail_bits, num_diags, t_max):
    init_vec = tuple(recon_left_from_tail(tail_bits, m, 0) for m in range(1, num_diags + 1))
    table = [[None] * 4 for _ in range(t_max + 1)]
    for r in range(4):
        table[0][r] = init_vec
    for t in range(t_max):
        for r in range(4):
            prev_s = table[t][(r + 1) % 4]
            f0 = alt_tri(t, r)
            f1 = not alt_tri(t + 1, r)
            cur = []
            prev_d1 = f1
            prev_d2 = f0
            for idx in range(num_diags):
                nxt = recover_left_bit(prev_d1, prev_d2, prev_s[idx])
                cur.append(nxt)
                prev_d2 = prev_d1
                prev_d1 = nxt
            table[t + 1][r] = tuple(cur)
    return table

def analyze_delta3_exact():
    print("=" * 80)
    print("1. STAGE s <= 3 SURVIVORS MOD 112 (MATCHING delta3SurvivesStage3 IN LEAN)")
    print("=" * 80)
    gm_pairs = [(False, False), (False, True), (True, False)]
    pf5 = {pair: post_fault_vec(list(pair), 5, 224) for pair in gm_pairs}

    surviving_mod112 = {}
    for m112 in range(0, 112, 2):
        M_mod7 = (2 * m112 + 3) % 7
        s0_0 = alt_tri(M_mod7, 0)
        s0_1 = not alt_tri(M_mod7, 1)
        if not (s0_0 and s0_1):
            continue
        surv_pairs = []
        for pair in gm_pairs:
            tbl = pf5[pair]
            s1_0 = tbl[(2 * m112 + 3) % 224][1][0]
            s1_1 = tbl[(2 * m112 + 2) % 224][2][1]
            s2_0 = tbl[(2 * m112 + 2) % 224][2][2]
            s2_1 = tbl[(2 * m112 + 1) % 224][3][3]
            s3_0 = tbl[(2 * m112 + 1) % 224][3][4]
            if s1_0 and s1_1 and s2_0 and s2_1 and s3_0:
                surv_pairs.append(pair)
        if surv_pairs:
            surviving_mod112[m112] = surv_pairs
            print(f"k0 % 112 = {m112:3d} [k0 % 14 = {m112 % 14:2d}, k0 % 28 = {m112 % 28:2d}]: "
                  f"forced (b2, b3) in {surv_pairs}")

    print("\n" + "=" * 80)
    print("2. STAGE s = 3, 4 (v6..v9, MOD 448 / PERIOD 896) FOR {16, 32, 50, 72, 88}")
    print("=" * 80)
    gm_quads = [
        (b2, b3, b4, b5)
        for (b2, b3) in gm_pairs
        for (b4, b5) in gm_pairs
        if not (b3 and b4)
    ]
    pf9 = {quad: post_fault_vec(list(quad), 9, 896) for quad in gm_quads}

    surviving_mod448 = {}
    for m112, pairs in surviving_mod112.items():
        print(f"\n--- Subfamily k0 % 112 = {m112} (forced (b2,b3) in {pairs}) ---")
        for j in range(4):
            m448 = m112 + 112 * j
            surv_quads = []
            quad_details = {}
            for (b2, b3) in pairs:
                for (b4, b5) in gm_pairs:
                    if b3 and b4:
                        continue
                    quad = (b2, b3, b4, b5)
                    tbl9 = pf9[quad]
                    # s = 3, j = 1: v6 at t = 2*k0, r = 4 (r%4=0)
                    s3_1 = tbl9[(2 * m448) % 896][0][5]
                    # s = 4, j = 0: v7 at t = 2*k0, r = 4 (r%4=0)
                    s4_0 = tbl9[(2 * m448) % 896][0][6]
                    # s = 4, j = 1: v8 at t = 2*k0 - 1, r = 5 (r%4=1)
                    s4_1 = tbl9[(2 * m448 - 1) % 896][1][7]
                    # s = 5, j = 0: v9 at t = 2*k0 - 1, r = 5 (r%4=1)
                    s5_0 = tbl9[(2 * m448 - 1) % 896][1][8]
                    quad_details[(b4, b5)] = (s3_1, s4_0, s4_1, s5_0)
                    if s3_1 and s4_0 and s4_1 and s5_0:
                        surv_quads.append(quad)
            print(f"  k0 % 448 = {m448:3d} [k0 % 224 = {m448 % 224:3d}]: surviving (b2,b3,b4,b5) through s=5,j=0: {surv_quads}")
            for b45, det in quad_details.items():
                print(f"     (b4,b5)={b45}: v6(s3_1)={det[0]}, v7(s4_0)={det[1]}, v8(s4_1)={det[2]}, v9(s5_0)={det[3]}")
            if surv_quads:
                surviving_mod448[m448] = surv_quads

    print("\n" + "=" * 80)
    print("3. EXACT REFUTATION STAGES FOR REMAINING MOD-448 SUBCLASSES")
    print("=" * 80)
    deep_results = {}
    for m448, quads in surviving_mod448.items():
        print(f"\n=== Tracing k0 ≡ {m448} (mod 448) [k0 % 112 = {m448 % 112}, k0 % 224 = {m448 % 224}] ===")
        sub_res = []
        for q_idx in range(4):
            k0_val = m448 + 448 * q_idx
            if k0_val < 4:
                k0_val += 448 * 4
            # Trace stage-by-stage deterministic forcing from s = 1!
            tail = []
            refuted_at = None
            for s in range(1, 20):
                t_j0 = 2 * k0_val + 4 - s
                r_j0 = s
                m_j0 = 2 * s - 1
                tbl = post_fault_vec(tail, m_j0 + 1, t_j0)
                val_j0 = tbl[t_j0][r_j0 % 4][m_j0 - 1]
                if not val_j0:
                    refuted_at = {"stage": s, "j": 0, "diag": m_j0, "reason": f"v_{m_j0} = False"}
                    break
                t_j1 = 2 * k0_val + 3 - s
                r_j1 = s + 1
                m_j1 = 2 * s
                forced_bits = []
                for bit in [False, True]:
                    tbl1 = post_fault_vec(tail + [bit], m_j1, t_j1)
                    if tbl1[t_j1][r_j1 % 4][m_j1 - 1]:
                        forced_bits.append(bit)
                b_next = forced_bits[0]
                prev_bit = False if s == 1 else tail[-1]
                tail.append(b_next)
                if prev_bit and b_next:
                    refuted_at = {"stage": s, "j": 1, "diag": m_j1, "reason": f"GM_11 at b(k0+{s})=1, b(k0+{s+1})=1"}
                    break
            print(f"  k0 = {k0_val:4d} [mod 896={k0_val%896:3d}, mod 1792={k0_val%1792:4d}]: "
                  f"tail={[int(x) for x in tail]} -> {refuted_at}")
            sub_res.append({"k0": k0_val, "mod896": k0_val % 896, "mod1792": k0_val % 1792, "tail": [int(x) for x in tail], "refuted_at": refuted_at})
        deep_results[m448] = sub_res

    with open("scratch/branch_c_delta3_and_parameter_audit.json", "w", encoding="utf-8") as f:
        json.dump({
            "surviving_mod112_after_s3_j0": {str(k): [list(p) for p in v] for k, v in surviving_mod112.items()},
            "surviving_mod448_after_s5_j0": {str(k): [list(q) for q in v] for k, v in surviving_mod448.items()},
            "deep_results_by_mod448": {str(k): v for k, v in deep_results.items()},
        }, f, indent=2)
    print("\nSaved exact Lean-aligned Delta_C = 3 table to scratch/branch_c_delta3_and_parameter_audit.json")

    print("\n" + "=" * 80)
    print("4. EXACT PERIOD IN t OF DIAGONALS FOR EACH FORCED PREFIX OF {16, 32, 50, 72, 88}")
    print("=" * 80)
    for label, prefix, max_m in [
        ("k0%112=88 (m448=312): prefix [0,1,0,1]", [False, True, False, True], 10),
        ("k0%112=16 (m448=128): prefix [0,0,0,0,0]", [False, False, False, False, False], 11),
        ("k0%112=16 (m448=240): prefix [0,0,1,0,1]", [False, False, True, False, True], 11),
        ("k0%112=32 (m448=368): prefix [0,0,1,0,0]", [False, False, True, False, False], 11),
        ("k0%112=50 (m448=162): prefix [1,0,1,0,1]", [True, False, True, False, True], 12),
        ("k0%112=32 (m448=256): prefix [0,0,0,0,1,0,1]", [False, False, False, False, True, False, True], 15),
        ("k0%112=72 (m448=184): prefix [0,1,0,1,0,0,1,0]", [False, True, False, True, False, False, True, False], 17),
    ]:
        tbl = post_fault_vec(prefix, max_m, 3584 * 2)
        periods = []
        for m in range(1, max_m + 1):
            found_p = None
            for p in [28, 56, 112, 224, 448, 896, 1792, 3584]:
                if all(tbl[t + p][r][m - 1] == tbl[t][r][m - 1] for t in range(3584) for r in range(4)):
                    found_p = p
                    break
            periods.append((m, found_p))
        print(f"{label}:")
        print("  ", ", ".join(f"v_{m}:p={p}" for m, p in periods))

    print("\n" + "=" * 80)
    print("5. CHECKING MOD 3584 / 7168 FOR m448 IN {256, 386, 184}")
    print("=" * 80)
    for m448 in [256, 386, 184]:
        print(f"\n--- Subclass k0 ≡ {m448} (mod 448) across 16 values up to 7168 ---")
        for q_idx in range(16):
            k0_val = m448 + 448 * q_idx
            tail = []
            refuted_at = None
            for s in range(1, 25):
                t_j0 = 2 * k0_val + 4 - s
                r_j0 = s
                m_j0 = 2 * s - 1
                tbl = post_fault_vec(tail, m_j0 + 1, t_j0)
                if not tbl[t_j0][r_j0 % 4][m_j0 - 1]:
                    refuted_at = f"s={s}, j=0 (v_{m_j0}=False)"
                    break
                t_j1 = 2 * k0_val + 3 - s
                r_j1 = s + 1
                m_j1 = 2 * s
                forced_bits = [
                    bit for bit in [False, True]
                    if post_fault_vec(tail + [bit], m_j1, t_j1)[t_j1][r_j1 % 4][m_j1 - 1]
                ]
                b_next = forced_bits[0]
                prev_bit = False if s == 1 else tail[-1]
                tail.append(b_next)
                if prev_bit and b_next:
                    refuted_at = f"s={s}, j=1 (GM_11 at b(k0+{s})=1, b(k0+{s+1})=1)"
                    break
            print(f"  k0={k0_val:4d} [mod 896={k0_val%896:3d}, mod 1792={k0_val%1792:4d}, mod 3584={k0_val%3584:4d}]: tail={[int(x) for x in tail]} -> {refuted_at}")

if __name__ == "__main__":
    analyze_delta3_exact()
