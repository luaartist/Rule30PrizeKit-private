#!/usr/bin/env python3
"""
Exact Slack-Horizon Sharpness Probe (L1 Scratch Experiment)
===========================================================
Replicates the exact Lean definitions from ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean:
- cell(t, p)         : Rule 30 from single seed at (0, 0)
- poolBit(W, t)      : cell(t, -(W + 1))
- refinePoolStep(W, L): keeps L_true if |L_false| <= |L_true| (tie -> true), else L_false
- refinePoolSteps(0, W, L0)
- phaseAlignedPool(t0, P, K) = [t0, t0 + P, ..., t0 + (K - 1) * P]

Tests the sharpness of SlackHorizonProbe.slack_horizon_pair_bound:
At slack horizon W(k) = U - 25 - k (where U = t0 + (K - 1) * P):
1. Does the pool drop K -> ... -> 2 at k = P with survivor pair {*, U}?
2. Or is |refinePoolSteps(0, U - 25 - k, L0)| already 1 at k = P (and up to what k / width W
   does the last 2 -> 1 split j* actually occur)?
"""

import json
from typing import Dict, List, Tuple


def compute_rule30_grid(max_t: int) -> List[List[int]]:
    """Compute exact Rule 30 grid for t = 0 .. max_t, columns -max_t .. +max_t."""
    grid: List[List[int]] = []
    for t in range(max_t + 1):
        if t == 0:
            grid.append([1])  # index p + t -> p = 0 is index 0
        else:
            prev = grid[t - 1]
            row = [0] * (2 * t + 1)
            for p in range(-t, t + 1):
                def get_prev(col: int) -> int:
                    if col < -(t - 1) or col > (t - 1):
                        return 0
                    return prev[col + (t - 1)]
                l_bit = get_prev(p - 1)
                c_bit = get_prev(p)
                r_bit = get_prev(p + 1)
                row[p + t] = l_bit ^ (c_bit | r_bit)
            grid.append(row)
    return grid


def cell_from_grid(grid: List[List[int]], t: int, p: int) -> bool:
    if p < -t or p > t:
        return False
    return bool(grid[t][p + t])


def pool_bit(grid: List[List[int]], W: int, t: int) -> bool:
    return cell_from_grid(grid, t, -(W + 1))


def refine_pool_step(grid: List[List[int]], W: int, L: List[int]) -> List[int]:
    l_true = [t for t in L if pool_bit(grid, W, t)]
    l_false = [t for t in L if not pool_bit(grid, W, t)]
    if len(l_false) <= len(l_true):
        return l_true
    return l_false


def run_trajectory(grid: List[List[int]], t0: int, P: int, K: int) -> Dict:
    L0 = [t0 + m * P for m in range(K)]
    U = t0 + (K - 1) * P
    target_W = U - 25
    L = list(L0)
    history: List[Tuple[int, List[int]]] = [(0, list(L))]
    split_steps: List[Dict] = []

    for W in range(target_W):
        L_next = refine_pool_step(grid, W, L)
        if len(L_next) < len(L):
            split_steps.append({
                "W": W,
                "k_at_W": (U - 25) - W,
                "u_minus_W": (max(L) - W) if len(L) >= 2 else None,
                "before_len": len(L),
                "after_len": len(L_next),
                "before_pool": list(L),
                "after_pool": list(L_next),
            })
        L = L_next
        history.append((W + 1, list(L)))

    # Sample at k = 0 .. P (and k at the last 2->1 split)
    slack_k_table = {}
    for k in range(0, min(P + 1, target_W + 1)):
        W_k = target_W - k
        pool_k = history[W_k][1]
        slack_k_table[k] = {
            "W": W_k,
            "count": len(pool_k),
            "survivors": pool_k,
        }

    last_split = split_steps[-1] if split_steps else None
    return {
        "t0": t0,
        "P": P,
        "K": K,
        "U": U,
        "U_minus_25": target_W,
        "total_splits": len(split_steps),
        "first_singleton_W": split_steps[-1]["W"] + 1 if split_steps else 0,
        "last_split": last_split,
        "all_splits": split_steps,
        "survivors_at_k_0": slack_k_table.get(0),
        "survivors_at_k_P": slack_k_table.get(P),
        "slack_k_0_to_P": slack_k_table,
    }


def main():
    max_t = 600
    grid = compute_rule30_grid(max_t)

    # Sanity check proven sub-diagonal laws on grid:
    # k=0: cell(t, -t) == True for all t
    assert all(cell_from_grid(grid, t, -t) is True for t in range(1, 100))
    # k=1: cell(t+1, -t) == True for t >= 1
    assert all(cell_from_grid(grid, t + 1, -t) is True for t in range(1, 100))
    # k=2: cell(t+2, -t) == False for t >= 1
    assert all(cell_from_grid(grid, t + 2, -t) is False for t in range(1, 100))

    configs = [
        (54, 3, 4),
        (54, 3, 8),
        (54, 3, 16),
        (54, 4, 4),
        (54, 4, 8),
        (54, 5, 4),
        (54, 5, 8),
        (54, 6, 8),
        (54, 7, 8),
        (54, 8, 8),
        (54, 10, 8),
        (54, 12, 8),
        (60, 3, 8),
        (75, 5, 8),
    ]

    results = []
    print(f"{'t0':>3} {'P':>3} {'K':>3} {'U':>4} {'U-25':>4} | {'j* (last 2->1 W)':>16} {'first_1_W':>9} {'k*=U-25-j*':>10} | {'|L(k=P)|':>8} {'last pair [t, u]':>18} {'u - j*':>6}")
    print("-" * 108)
    for t0, P, K in configs:
        res = run_trajectory(grid, t0, P, K)
        results.append(res)
        ls = res["last_split"]
        j_star = ls["W"]
        pair = ls["before_pool"]
        u_minus_j = pair[-1] - j_star
        k_star = res["U_minus_25"] - j_star
        len_kP = res["survivors_at_k_P"]["count"] if res["survivors_at_k_P"] else -1
        print(f"{t0:>3} {P:>3} {K:>3} {res['U']:>4} {res['U_minus_25']:>4} | {j_star:>16} {res['first_singleton_W']:>9} {k_star:>10} | {len_kP:>8} {str(pair):>18} {u_minus_j:>6}")

    out_path = "c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/slack_horizon_sharpness_20261103_v1/slack_horizon_sharpness_results.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved full JSON trace to {out_path}")


if __name__ == "__main__":
    main()
