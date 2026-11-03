#!/usr/bin/env python3
"""
Independent reproduction and mechanism analysis of:
1. u(s) = drv(altCol, empty)(2*s + 1, 1) period-7 window [1, 152] (margin B = 274)
2. Reconstructed Psi(empty) = Theta(!u(empty)) positive-depth values (1..512)
3. Spacetime mechanism of the period-7 window in drv(altCol, empty) and why it breaks at s = 146 (s+7 = 153)
4. Extended scan up to s = 2500 (t = 5001) for any window with clock margin B = 2*l + 2 - 2*s0 - 4*p > 274
5. Comparison with C3s001 (w = 001 constrained ZBL starts of width W)
"""

import json
from pathlib import Path


def rule30(l: int, c: int, r: int) -> int:
    return l ^ (c | r)


def alt_col(t: int) -> int:
    return 1 if (t % 2 == 0) else 0


def compute_drv_empty(max_t: int):
    """
    Exact reproduction of Rule30DrivenRight.drv altCol empty t p
    for 0 <= t <= max_t and 0 <= p <= max_t + 2.
    At t = 0:
      p = 0 -> altCol(0) = 0
      p >= 1 -> empty(p) = 0
    At t + 1:
      p = 0 -> altCol(t + 1)
      p = 1 -> rule30(altCol(t), row[1], row[2])
      p >= 2 -> rule30(row[p-1], row[p], row[p+1])
    """
    rows = []
    row = [0] * (max_t + 4)
    row[0] = alt_col(0)
    rows.append(row[:])
    for t in range(max_t):
        nxt = [0] * (max_t + 4)
        nxt[0] = alt_col(t + 1)
        nxt[1] = rule30(alt_col(t), row[1], row[2])
        # Support of drv altCol empty at step t+1 is at most p <= t + 1
        limit = min(t + 3, max_t + 2)
        for p in range(2, limit + 1):
            nxt[p] = rule30(row[p - 1], row[p], row[p + 1])
        row = nxt
        rows.append(row[:])
    return rows


def compute_theta_from_free(f_bits):
    """
    Exact reproduction of Rule30ZeroBoundary.Theta f = recon 0 (alt f)
    where:
      alt f (2*s) = 1
      alt f (2*s + 1) = f(s)
      recon t c 0 = 0
      recon t c (k + 1) = rule30 (recon (t + 1) c k) (recon t c k) (c t if k == 0 else recon (t - 1) c (k - 1))
     Wait: let's check the exact definition of Rule30ZeroBoundary.recon / lam!
    Equivalently, Theta f is the unique start L (with L(0)=0) such that:
      zrow L (2*s) 1 = 1
      zrow L (2*s + 1) 1 = f(s)
    Let's use the exact Rule30ZeroBoundary forward zrow / sideways recurrence!
    In zrow L:
      zrow L 0 k = L(k) (for k >= 1, and 0 for k = 0)
      zrow L (t + 1) 0 = 0
      zrow L (t + 1) (k + 1) = rule30 (zrow L t (k + 2)) (zrow L t (k + 1)) (zrow L t k)
      Wait: in Rule30ZeroBoundary:
        rule30(L_left, center, R_right) where k is depth to the left (position -k):
        Position -(k+1) has left neighbor -(k+2), center -(k+1), right neighbor -k.
        So zrow L (t+1) (k+1) = rule30(zrow L t (k+2), zrow L t (k+1), zrow L t k)
        At k = 0 (position -1):
        zrow L (t+1) 1 = rule30(zrow L t 2, zrow L t 1, 0) = zrow L t 2 ^ zrow L t 1!
        Wait: since rule30(l, c, r) = l ^ (c | r):
        For any k >= 0, we know zrow L (t+1) (k+1), zrow L t (k+1), zrow L t k, so:
          zrow L t (k+2) = zrow L (t+1) (k+1) ^ (zrow L t (k+1) | zrow L t k)!
    Let's verify this exact sideways reconstruction!
    """
    num_s = len(f_bits)
    # c[t] = zrow L t 1 for t = 0 .. 2*num_s - 1
    c = []
    for s in range(num_s):
        c.append(1)          # t = 2*s
        c.append(f_bits[s])  # t = 2*s + 1
    max_t = len(c)
    # col[k][t] = zrow L t k for k >= 0, 0 <= t < max_t - (k - 1)
    col0 = [0] * max_t
    col1 = c[:]
    prev_col = col0
    curr_col = col1
    theta = [0]  # theta[0] = 0, theta[1] = curr_col[0]
    theta.append(curr_col[0])
    for k in range(1, max_t):
        next_len = len(curr_col) - 1
        nxt_col = [0] * next_len
        for t in range(next_len):
            # curr_col[t+1] = zrow L (t+1) k = rule30(zrow L t (k+1), zrow L t k, zrow L t (k-1))
            # => zrow L t (k+1) = curr_col[t+1] ^ (curr_col[t] | prev_col[t])
            nxt_col[t] = curr_col[t + 1] ^ (curr_col[t] | prev_col[t])
        theta.append(nxt_col[0])
        prev_col = curr_col
        curr_col = nxt_col
    return theta


def main():
    max_s = 2500
    max_t = 2 * max_s + 20
    rows = compute_drv_empty(max_t)
    u = [rows[2 * s + 1][1] for s in range(max_s + 1)]

    print("=== 1. Verify u(empty) prefix and period-7 window [1..145] ===")
    print("u[0..19]:", u[:20])
    mismatches_1_145 = [s for s in range(1, 146) if u[s + 7] != u[s]]
    print(f"Mismatches in 1 <= s <= 145 for u(s+7) == u(s): {mismatches_1_145}")
    print(f"At s = 0: u[0]={u[0]}, u[7]={u[7]} (mismatch={u[0] != u[7]})")
    print(f"At s = 146: u[146]={u[146]}, u[153]={u[153]} (mismatch={u[146] != u[153]})")
    s0, l, p = 1, 151, 7
    margin = 2 * l + 2 - 2 * s0 - 4 * p
    print(f"Clock window parameters: s0={s0}, l={l}, p={p}, s0+l={s0+l}, margin B = {margin}")

    print("\n=== 2. Reconstruct Psi(empty) = Theta(!u) for depths 1..512 ===")
    f_bits = [1 - u[s] for s in range(300)]
    psi = compute_theta_from_free(f_bits)
    black_depths_300 = [k for k in range(1, 300) if psi[k] == 1]
    print(f"First 20 black depths of Psi(empty): {black_depths_300[:20]}")
    print(f"Black depths of Psi(empty) in [260, 290]: {[k for k in range(260, 291) if psi[k] == 1]}")
    print(f"Psi(empty)[274] = {psi[274]}")

    print("\n=== 3. Why does u(s+7) == u(s) hold for 1 <= s <= 145 and break at s = 146 (t = 307)? ===")
    # In drv altCol empty, let's check the 7x4 ether pattern on the right half!
    # Under period 4 in time t and period 7 in space p:
    # Let's check for each t where rows[t + 14][p] != rows[t][p] (since 2*(s+7)+1 = (2*s+1) + 14, and lcm(2,4)=4, Wait: 14 steps in t!)
    # Wait: 14 steps in t is NOT a multiple of 4 (14 = 3*4 + 2)!
    # Wait why is u(s) periodic with period 7 in s (which is period 14 in t)?
    # Because 14 steps in t is 7 double-steps! And in the 7x4 ether, what is the temporal period at p = 1?
    # Let's check the period in t of rows[t][p] for small p!
    for p_col in range(1, 15):
        # check period 14 in t (at odd t or all t)
        first_break_t = None
        for t in range(3, 320):
            if rows[t + 14][p_col] != rows[t][p_col]:
                first_break_t = t + 14
                break
        print(f"Column p={p_col:2d}: first t+14 >= 17 where drv(t+14, p) != drv(t, p) is t+14 = {first_break_t}")

    # Let's check the wavefront of the defect that breaks the period-14 (7 double-step) crystal!
    print("\nWavefront of defect D(t, p) = (drv(t, p) != drv(t - 14, p)) for t >= 17:")
    for t in range(17, 315, 10):
        defect_cols = [p for p in range(1, t + 2) if rows[t][p] != rows[t - 14][p]]
        min_p = min(defect_cols) if defect_cols else None
        max_p = max(defect_cols) if defect_cols else None
        print(f"  t={t:3d}: defect range p in [{min_p}, {max_p}] (count={len(defect_cols)})")

    for t in range(295, 312):
        defect_cols = [p for p in range(1, 25) if rows[t][p] != rows[t - 14][p]]
        print(f"  t={t:3d} (s={(t-1)//2 if t%2==1 else 'even'}): defect cols <= 24: {defect_cols}")

    print("\n=== 4. Scan u(empty) up to s = 2500 for ALL periodic windows (p in 1..150) with positive clock margin B ===")
    best_windows = []
    for p_test in range(1, 151):
        # Find maximal contiguous runs of s where u[s + p_test] == u[s]
        s = 0
        while s + p_test <= max_s:
            if u[s + p_test] == u[s]:
                s_start = s
                while s + p_test <= max_s and u[s + p_test] == u[s]:
                    s += 1
                s_end_inclusive = s - 1  # last s where s + p_test <= s0 + l
                s0_w = s_start
                l_w = (s_end_inclusive + p_test) - s0_w
                B_w = 2 * l_w + 2 - 2 * s0_w - 4 * p_test
                if B_w > 0:
                    best_windows.append({
                        "p": p_test,
                        "s0": s0_w,
                        "s_last": s_end_inclusive,
                        "l": l_w,
                        "margin_B": B_w,
                    })
            else:
                s += 1
    best_windows.sort(key=lambda x: (-x["margin_B"], x["s0"]))
    print(f"Found {len(best_windows)} windows with positive clock margin B > 0 (for s <= {max_s}, p <= 150):")
    for w in best_windows[:15]:
        print(f"  B={w['margin_B']:4d} | p={w['p']:3d}, s0={w['s0']:4d}, s_last={w['s_last']:4d}, l={w['l']:4d}")

    out_path = Path(__file__).parent / "empty_right_clock_probe_results.json"
    out_path.write_text(json.dumps({
        "u_prefix_64": u[:64],
        "psi_black_depths_300": black_depths_300,
        "positive_margin_windows": best_windows[:30],
    }, indent=2))
    print(f"\nSaved JSON summary to {out_path}")


if __name__ == "__main__":
    main()
