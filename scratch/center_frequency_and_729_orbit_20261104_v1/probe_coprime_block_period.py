"""
Tests for Section 4 of CenterFrequencyAnd729Ledger.lean (block-sum / coprime period lemmas).

1. Simulates the WS5 DepthState14 orbit exactly as in Lean (stepVec14 with rotL1) and extracts
   ws5Head k = (iterDepthState14 k).1[0] for k = 1 .. 1456.
2. Checks: 728-periodicity from k = 1, ones-count over one block = 389, gcd(389, 728) = 1.
3. Cross-checks the number-theoretic conclusion (no period 1 <= p < 728) by brute force.
4. Random test of the generic lemmas: if f is p- and P-periodic from k0 then it is gcd(p, P)-periodic,
   and (P / p) divides the P-block ones count whenever p | P.
"""

from __future__ import annotations

import json
import random
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent

A_PER7 = [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0]


def step_vec(v0: list[int], v1: list[int]) -> list[int]:
    rot = v1[1:] + v1[:1]
    return [r ^ (x | y) for r, x, y in zip(rot, v1, v0)]


def ws5_heads(n: int) -> list[int]:
    st = ([0] * 14, A_PER7[:])
    heads = []
    for _ in range(n + 1):
        heads.append(st[0][0])
        st = (st[1], step_vec(st[0], st[1]))
    return heads  # heads[k] for k = 0..n


def is_periodic_from(f: list[int], k0: int, p: int) -> bool:
    return all(f[k + p] == f[k] for k in range(k0, len(f) - p))


def main() -> None:
    h = ws5_heads(1456 + 1)
    per728 = is_periodic_from(h, 1, 728)
    ones = sum(h[1:729])
    brute_smaller = [p for p in range(1, 728) if is_periodic_from(h, 1, p)]

    rng = random.Random(7)
    gcd_failures = 0
    div_failures = 0
    for _ in range(300):
        g = rng.randint(1, 6)
        p = g * rng.randint(1, 5)
        P = g * rng.randint(1, 7)
        k0 = rng.randint(0, 5)
        base = [rng.randint(0, 1) for _ in range(g)]
        prefix = [rng.randint(0, 1) for _ in range(k0)]
        f = prefix + [base[i % g] for i in range(200)]
        if is_periodic_from(f, k0, p) and is_periodic_from(f, k0, P):
            if not is_periodic_from(f, k0, gcd(p, P)):
                gcd_failures += 1
        if P % p == 0 and is_periodic_from(f, k0, p):
            if sum(f[k0 : k0 + P]) % (P // p) != 0:
                div_failures += 1

    report = {
        "ws5Head_periodic_728_from_1": per728,
        "ws5Head_block_ones_k1_to_728": ones,
        "gcd_389_728": gcd(389, 728),
        "brute_force_smaller_periods_from_1": brute_smaller,
        "random_gcd_periodicity_failures": gcd_failures,
        "random_block_divisibility_failures": div_failures,
    }
    out = HERE / "coprime_block_period_summary.json"
    out.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

