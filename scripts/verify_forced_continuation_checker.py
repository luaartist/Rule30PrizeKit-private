#!/usr/bin/env python3
"""
Reproducible Forced-Continuation & Two-Candidate Bit-Forcing Verification Script
for Canonical n = 2 Branch A Slices (Delta = 12 .. 27).

Verifies:
1. Direct two-candidate test (`cand in (False, True)`) at every stage without assuming
   the XOR-forcing identity: confirms at most one next bit satisfies Golden Mean + both
   survival probes at every stage, and records the exact elimination stage bound.
2. Exact agreement with the Lean 4 `forcedContRefutes` deterministic checker in
   `BranchA_TailDescent.lean`.
"""

from functools import lru_cache
from itertools import product


def recon_left(b_tuple: tuple[bool, ...], d: int, r: int) -> bool:
    """Exact mirror of `CorePredicates.reconLeft` in Lean 4."""
    @lru_cache(None)
    def rec(depth: int, row: int) -> bool:
        if depth == 0:
            return (row % 2) == 0
        if depth == 1:
            if (row + 1) % 2 != 0:
                return True
            idx = row // 2
            bit = b_tuple[idx] if idx < len(b_tuple) else False
            return not bit
        return rec(depth - 1, row + 1) ^ (rec(depth - 1, row) or rec(depth - 2, row))

    return rec(d, r)


def forced_cont_refutes_lean(M: int, k: int, s: int, b_tuple: tuple[bool, ...]) -> bool:
    """Exact mirror of `forcedContRefutes` in `BranchA_TailDescent.lean`."""
    if k == 0:
        return False
    m = (M - 1) // 2 + s
    assert len(b_tuple) == m
    if M % 2 == 0:
        bm = not recon_left(b_tuple, M + s, s)
        b_next = b_tuple + (bm,)
        if (b_tuple[m - 1] and bm) or (not recon_left(b_next, M + s, s + 1)):
            return True
        return forced_cont_refutes_lean(M, k - 1, s + 1, b_next)
    else:
        if not recon_left(b_tuple, M + s, s):
            return True
        bm = not recon_left(b_tuple, M + s, s + 1)
        b_next = b_tuple + (bm,)
        if b_tuple[m - 1] and bm:
            return True
        return forced_cont_refutes_lean(M, k - 1, s + 1, b_next)


def verify_delta(delta: int) -> dict:
    M = delta + 4
    m0 = (M - 1) // 2
    free_bits = m0 - 4
    prefix_base = (False, False, True, False)  # n = 2: b0=0, b1=0, b2=1, b3=0

    gm_seeds = [
        bits
        for bits in product([False, True], repeat=free_bits)
        if not any(bits[i] and bits[i + 1] for i in range(len(bits) - 1))
    ]

    max_stage_reached = 0
    max_branching_factor = 0

    for seed in gm_seeds:
        cur = prefix_base + seed
        s = 0
        while True:
            valid_next = []
            for cand in (False, True):
                if cur[-1] and cand:
                    continue
                cand_tuple = cur + (cand,)
                p0 = recon_left(cand_tuple, M + s, s)
                p1 = recon_left(cand_tuple, M + s, s + 1)
                if p0 and p1:
                    valid_next.append(cand)
            max_branching_factor = max(max_branching_factor, len(valid_next))
            assert len(valid_next) <= 1, (
                f"Non-unique continuation at Delta={delta}, s={s}: {valid_next}"
            )
            if not valid_next:
                max_stage_reached = max(max_stage_reached, s)
                break
            # Exactly one bit survives: verify it matches the XOR-forced bit
            zero_pad = cur + (False,)
            if M % 2 == 0:
                forced_bit = not recon_left(zero_pad, M + s, s)
            else:
                forced_bit = not recon_left(zero_pad, M + s, s + 1)
            assert valid_next[0] == forced_bit, (
                f"Forced bit mismatch at Delta={delta}, s={s}"
            )
            cur = cur + (valid_next[0],)
            s += 1

        # Also verify the Lean `forcedContRefutes` checker with k = max_stage_reached + 1
        assert forced_cont_refutes_lean(M, max_stage_reached + 1, 0, prefix_base + seed)

    return {
        "delta": delta,
        "M": M,
        "free_bits": free_bits,
        "gm_seeds": len(gm_seeds),
        "eliminated_by_stage": max_stage_reached,
        "max_branching": max_branching_factor,
    }


def main() -> None:
    print(
        f"{'Delta':>5} | {'M':>3} | {'Free bits':>9} | {'GM seeds':>8} | "
        f"{'Elim by stage':>13} | {'Max next bits':>13}"
    )
    print("-" * 66)
    for delta in range(12, 28):
        res = verify_delta(delta)
        print(
            f"{res['delta']:5d} | {res['M']:3d} | {res['free_bits']:9d} | "
            f"{res['gm_seeds']:8d} | {res['eliminated_by_stage']:13d} | "
            f"{res['max_branching']:13d}"
        )


if __name__ == "__main__":
    main()
