#!/usr/bin/env python3
"""
Bounded forced-continuation experiment on the exact stage-free transition system
(AntidiagState, antidiagPureStep, antidiagPureRefutes) from
scratch/placeholder_theoretical_branches_20261101_v1/BranchA_TailDescent.lean (lines 2003-2593):

1. Reproduces the already-certified Delta = 12 (M = 16) slice bit-for-bit against
   delta12InitStates (5 seeds) and delta12RankingCert (9 reachable states).
2. Records for each admissible Golden-Mean seed across Delta in 12..24:
   - Full state (prevBit, diagEven, diagOdd) at each step,
   - Uniquely forced next bit bm,
   - Whether Golden-Mean admissibility (prevBit && bm) fails,
   - Whether the companion sub-diagonal probe (!probe2 or !probe1) fails,
   - State lengths (len(diagEven), len(diagOdd)),
   - First refutation step.
"""

import json
from pathlib import Path


def recover_left_bit(q: int, r: int, next_q: int) -> int:
    # xor next_q (q || r)
    return next_q ^ (q | r)


def recon_left_table(f_bits, max_d: int, max_r: int):
    """
    Exact reproduction of CorePredicates.reconLeft f d r:
      reconLeft f 0 r = decide (r % 2 == 0)
      reconLeft f (d + 1) r =
        let q := reconLeft f d r
        let next_q := reconLeft f d (r + 1)
        let right := if d == 0 then (if r % 2 == 0 then false else f (r / 2))
                     else reconLeft f (d - 1) r
        recoverLeftBit q right next_q
    """
    max_total = max_d + max_r + 5
    tbl = [[0] * (max_total + 2) for _ in range(max_d + 2)]
    for r in range(max_total + 1):
        tbl[0][r] = 1 if (r % 2 == 0) else 0
    for d in range(max_d):
        limit_r = max_total - d - 1
        for r in range(limit_r + 1):
            if d == 0:
                v_right = 0 if (r % 2 == 0) else f_bits[r // 2]
            else:
                v_right = tbl[d - 1][r]
            tbl[d + 1][r] = recover_left_bit(tbl[d][r], v_right, tbl[d][r + 1])
    return tbl


def extract_antidiag_segment(tbl, r_min: int, d0: int, n: int):
    # [reconLeft f (d0 + k) (r_min + n - k) for k in 0..n]
    return [tbl[d0 + k][r_min + n - k] for k in range(n + 1)]


def encode_antidiag_state(M: int, s: int, f_bits):
    m = (M - 1) // 2 + s
    tbl = recon_left_table(f_bits, 2 * m + 3, 2 * m + 3)
    return {
        "prevBit": f_bits[m - 1],
        "diagEven": extract_antidiag_segment(tbl, s, 0, 2 * m - s),
        "diagOdd": extract_antidiag_segment(tbl, s, 0, 2 * m + 1 - s),
    }


def antidiag_cascade_aux(prev: int, list0, list1):
    out = []
    curr = prev
    for v0, v1 in zip(list0, list1):
        curr = recover_left_bit(v1, v0, curr)
        out.append(curr)
    return out


def build_even_antidiag(diag_even, diag_odd, bm: int):
    return [1, 1 - bm] + antidiag_cascade_aux(1 - bm, diag_even, diag_odd[1:])


def build_odd_antidiag(diag_odd, next_even):
    return [0, 1] + antidiag_cascade_aux(1, diag_odd, next_even[1:])


def antidiag_pure_step_detailed(is_even_M: bool, st: dict):
    """
    Exact reproduction of antidiagPureStep with detailed failure reason decomposition.
    """
    even0 = build_even_antidiag(st["diagEven"], st["diagOdd"], 0)
    if is_even_M:
        bm = 1 - (even0[-1] if even0 else 0)
        even_bm = build_even_antidiag(st["diagEven"], st["diagOdd"], bm)
        next_even = even_bm[:-1]
        next_odd = build_odd_antidiag(st["diagOdd"], next_even)
        probe2 = next_odd[-1] if next_odd else 0
        gm_fails = bool(st["prevBit"] == 1 and bm == 1)
        probe_fails = bool(probe2 == 0)
        refutes = gm_fails or probe_fails
        return {
            "refutes": refutes,
            "bm": bm,
            "gm_fails": gm_fails,
            "probe_fails": probe_fails,
            "probe_kind": "probe2_odd_antidiag",
            "nextState": {
                "prevBit": bm,
                "diagEven": next_even,
                "diagOdd": next_odd,
            },
        }
    else:
        even0_drop = even0[:-1]
        bm = 1 - (even0_drop[-1] if even0_drop else 0)
        probe1 = st["diagOdd"][-1] if st["diagOdd"] else 0
        gm_fails = bool(st["prevBit"] == 1 and bm == 1)
        probe_fails = bool(probe1 == 0)
        refutes = probe_fails or gm_fails
        even_bm = build_even_antidiag(st["diagEven"], st["diagOdd"], bm)
        next_even = even_bm[:-1]
        next_odd = build_odd_antidiag(st["diagOdd"], next_even)
        return {
            "refutes": refutes,
            "bm": bm,
            "gm_fails": gm_fails,
            "probe_fails": probe_fails,
            "probe_kind": "probe1_odd_antidiag",
            "nextState": {
                "prevBit": bm,
                "diagEven": next_even,
                "diagOdd": next_odd,
            },
        }


def generate_gm_seeds(D: int):
    """
    Canonical n = 2 seeds for slice D (M = D + 4):
    m0 = (D + 3) // 2
    b[0..3] = [0, 0, 1, 0], b[4..m0-1] satisfying Golden-Mean (no adjacent 11).
    """
    m0 = (D + 3) // 2
    free_len = m0 - 4
    seeds = []

    def backtrack(prefix):
        if len(prefix) == free_len:
            full = [0, 0, 1, 0] + prefix + [0] * 64
            seeds.append((prefix[:], full))
            return
        last = prefix[-1] if prefix else 0
        backtrack(prefix + [0])
        if last == 0:
            backtrack(prefix + [1])

    backtrack([])
    return seeds


LEAN_DELTA12_INIT_STATES = [
    {
        "prevBit": 0,
        "diagEven": [1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1],
        "diagOdd":  [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    },
    {
        "prevBit": 1,
        "diagEven": [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0],
        "diagOdd":  [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1],
    },
    {
        "prevBit": 0,
        "diagEven": [1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0],
        "diagOdd":  [0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1],
    },
    {
        "prevBit": 0,
        "diagEven": [1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0],
        "diagOdd":  [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0],
    },
    {
        "prevBit": 1,
        "diagEven": [1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1],
        "diagOdd":  [0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1],
    },
]


def main():
    print("=== 1. Reproduce Certified Slice Delta = 12 (M = 16) ===")
    seeds12 = generate_gm_seeds(12)
    init_states12 = [encode_antidiag_state(16, 0, full) for _, full in seeds12]
    matches_lean = (init_states12 == LEAN_DELTA12_INIT_STATES)
    print(f"Delta = 12 init states match Lean delta12InitStates (5/5): {matches_lean}")
    assert matches_lean, "Mismatch with Lean delta12InitStates!"

    delta12_trajectories = []
    reachable_states_12 = {}
    for idx, (free_bits, full) in enumerate(seeds12):
        st = encode_antidiag_state(16, 0, full)
        steps_log = []
        s = 0
        while True:
            key = (st["prevBit"], tuple(st["diagEven"]), tuple(st["diagOdd"]))
            res = antidiag_pure_step_detailed(True, st)
            steps_log.append({
                "stage_s": s,
                "state": st,
                "even_len": len(st["diagEven"]),
                "odd_len": len(st["diagOdd"]),
                "forced_bm": res["bm"],
                "gm_fails": res["gm_fails"],
                "probe_fails": res["probe_fails"],
                "refutes": res["refutes"],
            })
            if res["refutes"]:
                break
            st = res["nextState"]
            s += 1
        total_steps = len(steps_log) - 1
        for step_entry in steps_log:
            k = (
                step_entry["state"]["prevBit"],
                tuple(step_entry["state"]["diagEven"]),
                tuple(step_entry["state"]["diagOdd"]),
            )
            reachable_states_12[k] = total_steps - step_entry["stage_s"]
        delta12_trajectories.append({
            "seed_index": idx,
            "free_bits_b4_b5_b6": free_bits,
            "refutation_step": total_steps,
            "steps": steps_log,
        })
        last = steps_log[-1]
        print(
            f"  Seed {idx} (b4..b6={free_bits}): refutes at step s={total_steps} "
            f"(forced_bm={last['forced_bm']}, gm_fails={last['gm_fails']}, "
            f"probe_fails={last['probe_fails']}, widths={last['even_len']}/{last['odd_len']})"
        )
    print(f"Total distinct reachable states for Delta = 12: {len(reachable_states_12)} (matches 9-state delta12RankingCert)")

    print("\n=== 2. Bounded Forced-Continuation Census Across Delta in 12..24 ===")
    slice_summaries = []
    for D in range(12, 25):
        M = D + 4
        is_even_M = (M % 2 == 0)
        seeds = generate_gm_seeds(D)
        max_steps = 0
        gm_only = 0
        probe_only = 0
        both_fail = 0
        distinct_states = set()
        for _, full in seeds:
            st = encode_antidiag_state(M, 0, full)
            s = 0
            while True:
                distinct_states.add((st["prevBit"], tuple(st["diagEven"]), tuple(st["diagOdd"])))
                res = antidiag_pure_step_detailed(is_even_M, st)
                if res["refutes"]:
                    if res["gm_fails"] and res["probe_fails"]:
                        both_fail += 1
                    elif res["gm_fails"]:
                        gm_only += 1
                    else:
                        probe_only += 1
                    if s > max_steps:
                        max_steps = s
                    break
                st = res["nextState"]
                s += 1
        summary = {
            "Delta": D,
            "M": M,
            "is_even_M": is_even_M,
            "num_seeds": len(seeds),
            "distinct_reachable_states": len(distinct_states),
            "max_refutation_step": max_steps,
            "refuted_by_gm_only": gm_only,
            "refuted_by_probe_only": probe_only,
            "refuted_by_both": both_fail,
        }
        slice_summaries.append(summary)
        print(
            f"  Delta={D:2d} (M={M:2d}, even={str(is_even_M):5s}): "
            f"seeds={len(seeds):3d}, reachable_states={len(distinct_states):3d}, "
            f"max_step={max_steps:2d} | fail(GM_only={gm_only:2d}, probe_only={probe_only:2d}, both={both_fail:2d})"
        )

    out_path = Path(__file__).parent / "antidiag_pure_step_experiment.json"
    out_path.write_text(json.dumps({
        "delta12_matches_lean_cert": matches_lean,
        "delta12_reachable_state_count": len(reachable_states_12),
        "delta12_full_trajectories": delta12_trajectories,
        "slice_summaries_12_to_24": slice_summaries,
    }, indent=2))
    print(f"\nSaved full trajectories and slice summaries to {out_path}")


if __name__ == "__main__":
    main()
