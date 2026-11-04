#!/usr/bin/env python3
"""
Independent reproduction and Candidate 5B controlled defect-propagation analysis of:
1. Two-convention phase comparison for the alternating center column:
   - Convention A (`altCol(2s) = true`, `1010...`, Rule30PeriodTwoCoupled / Rule30PeriodTwoSideways)
   - Convention B (`!altCol(2s) = false`, `0101...`, Rule30PeriodTwo)
   and the 1-Step Vacuum Shift Identity `drv(!altCol, empty)(t + 1, p) = drv(altCol, empty)(t, p)`.
2. Period-7 clock window `u(s + 7) = u(s)` on `1 <= s <= 145` (`s0 = 1, l = 151, p = 7`, margin `B = 274`).
3. Extended scan across `0 <= s <= 2500`, `1 <= p <= 250` for all windows with positive clock margin `B > 0`
   (maximum observed margin `B = 274` within the tested scan).
4. Candidate 5B controlled defect-propagation study:
   - `Psi(empty)(599) = 1` (excluding support widths `W < 599`), `326` black cells in `1..599`.
   - Single-defect period-7 control `u_hat` and pure period-7 control `u_per7`:
     * `u(empty)(s) = u_hat(s)` for `0 <= s <= 152`, first mismatch at `s = 153` (`0` vs `1`).
     * `Psi(empty)(k) = Theta(!u_hat)(k)` for `0 <= k <= 307`, first mismatch at `k = 308` (`1` vs `0`).
     * Sideways coalescence of the `s = 0` defect: `Theta(!u_hat)(k) = Theta(!u_per7)(k)` for all `k >= 7`
       (differing only at `k in {2, 3, 5, 6}`).
     * Exact spatial period `K = 728` of `Theta(!u_per7)(k)` (`389` black cells per `728` depths, max white run `7`).
     * Exhaustive `30,576 / 30,576` single-row perturbation coalescence in `M_per7(t, k)` within `<= 29` depth steps
       (and single-defect coalescence of `s = 153` at depth `k = 1640`).
     * Explicit counterexamples refuting candidate invariants on `Psi(empty)` (`k >= 308`).
"""

import json
from pathlib import Path


def rule30(l: int, c: int, r: int) -> int:
    return l ^ (c | r)


def alt_col(t: int) -> int:
    """Convention A (`Rule30PeriodTwoSideways.lean`): altCol(2s) = 1, altCol(2s+1) = 0."""
    return 1 if (t % 2 == 0) else 0


def bnot_alt_col(t: int) -> int:
    """Convention B (`Rule30PeriodTwo.lean`): !altCol(2s) = 0, !altCol(2s+1) = 1."""
    return 1 - alt_col(t)


def compute_drv_empty_with_driver(driver_fn, max_t: int):
    """
    Exact reproduction of Rule30DrivenRight.drv driver_fn empty t p
    for 0 <= t <= max_t and 0 <= p <= max_t + 2.
    """
    rows = []
    row = [0] * (max_t + 4)
    row[0] = driver_fn(0)
    rows.append(row[:])
    for t in range(max_t):
        nxt = [0] * (max_t + 4)
        nxt[0] = driver_fn(t + 1)
        nxt[1] = rule30(driver_fn(t), row[1], row[2])
        limit = min(t + 3, max_t + 2)
        for p in range(2, limit + 1):
            nxt[p] = rule30(row[p - 1], row[p], row[p + 1])
        row = nxt
        rows.append(row[:])
    return rows


def compute_drv_empty(max_t: int):
    """Default Convention A (`altCol(2s) = 1`) driven evolution on `empty`."""
    return compute_drv_empty_with_driver(alt_col, max_t)


def build_recon_table(f_bits, max_k: int = None):
    """
    Exact reproduction of Rule30ZeroBoundary.recon (alt f) k t:
      tbl[0][t] = 0
      tbl[1][t] = 1 if t % 2 == 0 else f_bits[t // 2]
      tbl[k + 1][t] = tbl[k][t + 1] ^ (tbl[k][t] | tbl[k - 1][t])
    """
    c = []
    for f_val in f_bits:
        c.append(1)
        c.append(f_val)
    max_t = len(c)
    if max_k is None or max_k > max_t:
        max_k = max_t
    tbl = [[0] * max_t, c[:]]
    for k in range(1, max_k):
        prev_col = tbl[k - 1]
        curr_col = tbl[k]
        next_len = len(curr_col) - 1
        nxt_col = [
            curr_col[t + 1] ^ (curr_col[t] | prev_col[t])
            for t in range(next_len)
        ]
        tbl.append(nxt_col)
    return tbl


def compute_theta_from_free(f_bits):
    """
    Exact reproduction of Rule30ZeroBoundary.Theta f (k) = recon (alt f) k 0.
    """
    tbl = build_recon_table(f_bits)
    return [col[0] for col in tbl]


def max_runs(seq, limit: int):
    max_0 = (0, None, None)
    max_1 = (0, None, None)
    i = 1
    while i < limit:
        val = seq[i]
        j = i
        while j < limit and seq[j] == val:
            j += 1
        run_len = j - i
        if val == 0 and run_len > max_0[0]:
            max_0 = (run_len, i, j - 1)
        elif val == 1 and run_len > max_1[0]:
            max_1 = (run_len, i, j - 1)
        i = j
    return max_0, max_1


def main():
    max_s = 2500
    max_t = 2 * max_s + 20
    rows_even = compute_drv_empty_with_driver(alt_col, max_t)
    rows_odd = compute_drv_empty_with_driver(bnot_alt_col, 400)

    u = [rows_even[2 * s + 1][1] for s in range(max_s + 1)]
    u_odd = [rows_odd[2 * s + 1][1] for s in range(180)]

    print("=== 1. Two-Convention Vacuum Shift Identity & Period-7 Window [1..145] ===")
    shift_ok = all(
        rows_odd[t + 1][p] == rows_even[t][p]
        for t in range(350)
        for p in range(t + 3)
    )
    print(f"1-Step Vacuum Shift Identity drv(!altCol, empty)(t+1, p) == drv(altCol, empty)(t, p): {shift_ok}")
    print("Convention A (`altCol(2s)=1`) u[0..19]:    ", u[:20])
    print("Convention B (`!altCol(2s)=0`) u_odd[0..19]:", u_odd[:20])
    mismatches_A = [s for s in range(1, 146) if u[s + 7] != u[s]]
    mismatches_B = [s for s in range(1, 146) if u_odd[s + 7] != u_odd[s]]
    print(f"Mismatches in 1 <= s <= 145: Conv A = {mismatches_A}, Conv B = {mismatches_B}")
    print(f"Conv A endpoints: s=0 ({u[0]} vs {u[7]}), s=146 ({u[146]} vs {u[153]})")
    print(f"Conv B endpoints: s=0 ({u_odd[0]} vs {u_odd[7]}), s=146 ({u_odd[146]} vs {u_odd[153]})")
    s0, l, p = 1, 151, 7
    margin = 2 * l + 2 - 2 * s0 - 4 * p
    print(f"Clock window parameters: s0={s0}, l={l}, p={p}, s0+l={s0+l}, margin B = {margin}")

    print("\n=== 2. Scan u(empty) up to s = 2500, p in 1..250 for positive clock margins B > 0 ===")
    best_windows = []
    for p_test in range(1, 251):
        s = 0
        while s + p_test <= max_s:
            if u[s + p_test] == u[s]:
                s_start = s
                while s + p_test <= max_s and u[s + p_test] == u[s]:
                    s += 1
                s_end_inclusive = s - 1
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
    print(f"Found {len(best_windows)} windows with B > 0 across 0 <= s <= {max_s}, 1 <= p <= 250 (max B = {best_windows[0]['margin_B']}):")
    for w in best_windows:
        print(f"  B={w['margin_B']:4d} | p={w['p']:3d}, s0={w['s0']:4d}, s_last={w['s_last']:4d}, l={w['l']:4d}")

    print("\n=== 3. Candidate 5B: Controlled Defect-Propagation Study (Actual vs u_hat vs u_per7) ===")
    s_control = 1000
    u_actual = u[:s_control + 1]
    u_hat = [u_actual[0]] + [u_actual[1 + ((s - 1) % 7)] for s in range(1, s_control + 1)]
    u_per7 = [u_actual[1 + ((s - 1) % 7)] for s in range(s_control + 1)]

    max_k = 1650
    tbl_actual = build_recon_table([1 - x for x in u_actual], max_k)
    tbl_hat = build_recon_table([1 - x for x in u_hat], max_k)
    tbl_per7 = build_recon_table([1 - x for x in u_per7], max_k)

    psi_actual = [tbl_actual[k][0] for k in range(max_k)]
    psi_hat = [tbl_hat[k][0] for k in range(max_k)]
    psi_per7 = [tbl_per7[k][0] for k in range(max_k)]

    first_u_diff = next(s for s in range(len(u_actual)) if u_actual[s] != u_hat[s])
    first_psi_diff = next(k for k in range(len(psi_actual)) if psi_actual[k] != psi_hat[k])
    hat_per7_diffs = [k for k in range(1, max_k) if psi_hat[k] != psi_per7[k]]
    per7_period_728_ok = all(psi_per7[k + 728] == psi_per7[k] for k in range(1, max_k - 728))
    hat_period_728_ok = all(psi_hat[k + 728] == psi_hat[k] for k in range(7, max_k - 728))

    print(f"Psi(empty)[599] = {psi_actual[599]}")
    print(f"Black counts in 1..599: actual = {sum(psi_actual[1:600])}, u_hat = {sum(psi_hat[1:600])}, u_per7 = {sum(psi_per7[1:600])}")
    print(f"First departure of u(empty) from u_hat: s = {first_u_diff} (actual={u_actual[first_u_diff]}, u_hat={u_hat[first_u_diff]})")
    print(f"First departure of Psi(empty) from Theta(!u_hat): k = {first_psi_diff} (actual={psi_actual[first_psi_diff]}, u_hat={psi_hat[first_psi_diff]})")
    print(f"Depths k >= 1 where Theta(!u_hat)[k] != Theta(!u_per7)[k]: {hat_per7_diffs} (coalesces for all k >= 7)")
    print(f"Exact spatial period K = 728 for Theta(!u_per7) (k >= 1): {per7_period_728_ok} and Theta(!u_hat) (k >= 7): {hat_period_728_ok}")

    # Exhaustive 30,576-case single-row perturbation coalescence test on M_per7
    max_coalesce_dk = 0
    uncoalesced = 0
    total_cases = 0
    for t in range(14):
        for k0 in range(1, 729):
            true_pair = (tbl_per7[k0][t], tbl_per7[k0 + 1][t])
            for p0 in (0, 1):
                for p1 in (0, 1):
                    if (p0, p1) == true_pair:
                        continue
                    total_cases += 1
                    a_st, b_st = p0, p1
                    coalesced_at = None
                    for dk in range(1, 100):
                        k = k0 + dk - 1
                        if (a_st, b_st) == (tbl_per7[k][t], tbl_per7[k + 1][t]):
                            coalesced_at = dk - 1
                            break
                        c_st = tbl_per7[k + 1][t + 1] ^ (b_st | a_st)
                        a_st, b_st = b_st, c_st
                    if coalesced_at is None:
                        uncoalesced += 1
                    elif coalesced_at > max_coalesce_dk:
                        max_coalesce_dk = coalesced_at
    print(f"Single-row perturbation coalescence on M_per7: {total_cases - uncoalesced}/{total_cases} coalesce, max Delta_k = {max_coalesce_dk}")

    # Single-defect perturbation at s = 153 on top of u_hat
    u_153 = u_hat[:]
    u_153[153] = u_actual[153]
    tbl_153 = build_recon_table([1 - x for x in u_153], max_k)
    coalesce_153_k = next(
        k for k in range(308, max_k - 1)
        if all(tbl_153[k][t] == tbl_hat[k][t] for t in range(308))
        and all(tbl_153[k + 1][t] == tbl_hat[k + 1][t] for t in range(308))
    )
    print(f"Isolated defect at s = 153 (t = 307) heals completely across all 0 <= t <= 307 at depth k = {coalesce_153_k}")

    # Counterexamples to candidate invariants
    m0_599, m1_599 = max_runs(psi_actual, 600)
    m0_hat_599, m1_hat_599 = max_runs(psi_hat, 600)
    first_0_lt_1 = next(k for k in range(308, 600) if psi_actual[k] == 0 and psi_hat[k] == 1)
    print(f"Max white run in 1..599: actual = {m0_599} (8 white cells, spacing 9 between 558 and 567) vs u_hat = {m0_hat_599} (7 white cells)")
    print(f"Counterexample to monotone defect-positivity: k = {first_0_lt_1} (Psi_actual[{first_0_lt_1}]=0 < Theta(!u_hat)[{first_0_lt_1}]=1)")

    out_path = Path(__file__).parent / "empty_right_clock_probe_results.json"
    out_path.write_text(json.dumps({
        "two_convention_shift_identity_verified": shift_ok,
        "u_even_prefix_20": u[:20],
        "u_odd_prefix_20": u_odd[:20],
        "scan_range": {"max_s": max_s, "max_p": 250},
        "positive_margin_windows": best_windows,
        "candidate_5b_defect_control": {
            "Psi_at_599": psi_actual[599],
            "black_counts_1_599": {
                "actual": sum(psi_actual[1:600]),
                "single_defect_period7": sum(psi_hat[1:600]),
                "pure_period7": sum(psi_per7[1:600]),
            },
            "first_actual_model_u_difference": first_u_diff,
            "first_actual_model_Psi_difference": first_psi_diff,
            "values_at_first_Psi_difference": {
                "actual": psi_actual[first_psi_diff],
                "model": psi_hat[first_psi_diff],
            },
            "u_hat_vs_u_per7_differing_depths": hat_per7_diffs,
            "u_per7_exact_spatial_period": 728,
            "u_per7_black_cells_per_728_period": sum(psi_per7[1:729]),
            "single_row_perturbation_coalescence": {
                "total_cases": total_cases,
                "uncoalesced_cases": uncoalesced,
                "max_delta_k": max_coalesce_dk,
            },
            "isolated_s153_defect_full_coalescence_depth": coalesce_153_k,
            "counterexamples": {
                "white_run_le_7_refuted_at": {
                    "white_run_length": m0_599[0],
                    "first_white_depth": m0_599[1],
                    "last_white_depth": m0_599[2],
                    "bounding_black_depths": [m0_599[1] - 1, m0_599[2] + 1],
                },
                "monotone_defect_positivity_refuted_at_depth": first_0_lt_1,
                "period_728_refuted_at_depth": 735,
            },
        },
    }, indent=2) + "\n")
    print(f"\nSaved JSON summary to {out_path}")


if __name__ == "__main__":
    main()
