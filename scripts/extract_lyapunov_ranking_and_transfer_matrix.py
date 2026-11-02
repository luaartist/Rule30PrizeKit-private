#!/usr/bin/env python3
"""
Extracts the Reachable Anti-Diagonal Transducer State Graph, Nilpotent Safe
Transfer Matrix M_Delta, and Exact Longest-Path Discrete Lyapunov Function V(s)
for canonical Branch A slices Delta in [12, 28].

Matches the Lean 4 formalizations in `BranchA_TailDescent.lean`:
  - `SameAntidiagState` & `reconLeft_antidiag_bounded_cone_congr`
  - `DiscreteLyapunovCompression` & `forcedContRefutes_of_lyapunov_compression`
  - `longestSafePath` & `longestSafePath_exact_unit_dissipation`
"""

from collections import Counter
from functools import lru_cache


def recon_left(prefix_bits: tuple[bool, ...], d: int, r: int) -> bool:
    """Exact replica of Lean's `reconLeft` on a zero-extended prefix tuple."""

    @lru_cache(maxsize=None)
    def rec(depth: int, row: int) -> bool:
        if depth == 0:
            return (row % 2) == 0
        if depth == 1:
            if (row % 2) == 0:
                return True
            idx = row // 2
            bit = prefix_bits[idx] if idx < len(prefix_bits) else False
            return not bit
        q = rec(depth - 1, row)
        right = rec(depth - 2, row)
        next_q = rec(depth - 1, row + 1)
        return next_q ^ (q or right)

    return rec(d, r)


def antidiag_state(prefix_bits: tuple[bool, ...], M: int, s: int) -> tuple:
    """
    Computes the Sufficient-State Anti-Diagonal Markov state alpha_s(f) at stage s:
      m = (M - 1) // 2 + s
      prev_bit = f(m - 1)
      diag_even = tuple(reconLeft f d (2*m - d) for d in range(1, 2*m + 1) if 2*m - d >= s)
      diag_odd  = tuple(reconLeft f d (2*m + 1 - d) for d in range(1, 2*m + 2) if 2*m + 1 - d >= s)
    By `reconLeft_antidiag_bounded_cone_congr`, restricting to rows r >= s
    compresses the state to bounded depth d <= 2*m + 1 - s = M + s!
    """
    m = (M - 1) // 2 + s
    prev_bit = prefix_bits[m - 1]
    diag_even = tuple(
        recon_left(prefix_bits, d, 2 * m - d)
        for d in range(1, 2 * m + 1)
        if 2 * m - d >= s
    )
    diag_odd = tuple(
        recon_left(prefix_bits, d, 2 * m + 1 - d)
        for d in range(1, 2 * m + 2)
        if 2 * m + 1 - d >= s
    )
    return (s, prev_bit, diag_even, diag_odd)


def forced_step(prefix_bits: tuple[bool, ...], M: int, s: int):
    """
    Executes one deterministic stage of `forcedContRefutes`:
    returns (is_refuted, channel, next_prefix_bits).
    """
    m = (M - 1) // 2 + s
    if M % 2 == 0:
        bm = not recon_left(prefix_bits, M + s, s)
        next_bits = prefix_bits + (bm,)
        if prefix_bits[m - 1] and bm:
            return True, "GM_11", next_bits
        if not recon_left(next_bits, M + s, s + 1):
            return True, "Other_Probe", next_bits
        return False, "SAFE", next_bits
    else:
        if not recon_left(prefix_bits, M + s, s):
            bm = not recon_left(prefix_bits, M + s, s + 1)
            return True, "Other_Probe", prefix_bits + (bm,)
        bm = not recon_left(prefix_bits, M + s, s + 1)
        next_bits = prefix_bits + (bm,)
        if prefix_bits[m - 1] and bm:
            return True, "GM_11", next_bits
        return False, "SAFE", next_bits


def generate_gm_seeds(m0: int) -> list[tuple[bool, ...]]:
    """Generates all Golden-Mean canonical n=2 seeds of length m0: (F, F, T, F, ...)."""
    seeds = [(False, False, True, False)]
    for _ in range(4, m0):
        nxt = []
        for p in seeds:
            nxt.append(p + (False,))
            if not p[-1]:
                nxt.append(p + (True,))
        seeds = nxt
    return seeds


def analyze_slice_lyapunov(Delta: int):
    M = Delta + 4
    m0 = (M - 1) // 2
    seeds = generate_gm_seeds(m0)

    # Track reachable compressed states, safe edges, and longest safe path V(state)
    state_to_id: dict[tuple, int] = {}
    safe_edges: dict[int, int] = {}
    state_stage: dict[int, int] = {}
    lyapunov_v: dict[int, int] = {}
    seed_v_hist = Counter()

    def get_id(st: tuple) -> int:
        if st not in state_to_id:
            state_to_id[st] = len(state_to_id)
            state_stage[state_to_id[st]] = st[0]
        return state_to_id[st]

    for seed in seeds:
        path_ids = []
        curr = seed
        s = 0
        while True:
            st = antidiag_state(curr, M, s)
            uid = get_id(st)
            path_ids.append(uid)
            refuted, _chan, nxt = forced_step(curr, M, s)
            if refuted:
                break
            curr = nxt
            s += 1

        # Backward topological assignment of Longest-Path Lyapunov V(s) along the deterministic ray
        # Terminal state (immediately refuted at its stage) has V = 0; each predecessor has V = d.
        total_safe_steps = len(path_ids) - 1
        seed_v_hist[total_safe_steps] += 1
        for idx, uid in enumerate(path_ids):
            v_val = total_safe_steps - idx
            if uid in lyapunov_v:
                assert lyapunov_v[uid] == v_val, "State abstraction is deterministic!"
            lyapunov_v[uid] = v_val
            if idx + 1 < len(path_ids):
                vid = path_ids[idx + 1]
                if uid in safe_edges:
                    assert safe_edges[uid] == vid
                safe_edges[uid] = vid

    # Verify strict unit dissipation V(u) = 1 + V(v) across every safe edge u -> v
    for u, v in safe_edges.items():
        assert lyapunov_v[u] == 1 + lyapunov_v[v], (
            f"Dissipation failure on edge {u} -> {v}: {lyapunov_v[u]} vs {lyapunov_v[v]}"
        )

    max_v = max(lyapunov_v.values()) if lyapunov_v else 0
    nilpotency_index = max_v + 1  # M_Delta^(max_v + 1) = 0
    return {
        "Delta": Delta,
        "M": M,
        "m0": m0,
        "num_seeds": len(seeds),
        "reachable_states": len(state_to_id),
        "safe_edges": len(safe_edges),
        "max_V": max_v,
        "nilpotency_index": nilpotency_index,
        "seed_v_hist": dict(sorted(seed_v_hist.items())),
    }


def main():
    print(
        f"{'Delta':>5} | {'M':>3} | {'Seeds':>5} | {'States':>6} | {'SafeEdges':>9} | "
        f"{'max V(s)':>8} | {'Nilpotency k':>12} | Longest-Path Lyapunov V(seed) Distribution"
    )
    print("-" * 110)
    for Delta in range(12, 29):
        res = analyze_slice_lyapunov(Delta)
        print(
            f"{res['Delta']:>5} | {res['M']:>3} | {res['num_seeds']:>5} | "
            f"{res['reachable_states']:>6} | {res['safe_edges']:>9} | "
            f"{res['max_V']:>8} | {'M^' + str(res['nilpotency_index']) + ' = 0':>12} | "
            f"{res['seed_v_hist']}"
        )


if __name__ == "__main__":
    main()
