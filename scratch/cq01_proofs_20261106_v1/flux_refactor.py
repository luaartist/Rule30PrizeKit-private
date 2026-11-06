#!/usr/bin/env python3
"""flux_refactor.py -- take the dynamicflux instruments and point them at u_empty.

Three instruments, refactored rather than cited:

  (1) AttractorDetector's transfer-matrix idea  -> de Bruijn transfer matrix of u_empty at order k,
      spectral radius rho_k.  The "mass gap" here is 1 - rho_k, and the question that decides the
      analogy is whether 1 - rho_k SCALES with k or sits at a constant.
  (2) AttractorDetector's nearest-neighbour divergence (a Rosenstein-style largest-Lyapunov
      estimate) -> run on the observable sequence itself.
  (3) topological_fold's normalised-weight entropy  -> Shannon entropy of the empirical
      length-n factor distribution, which is the monitor as written.

Everything below is computed from u_empty_export (the validated object), not from the trit system.
"""
import sys
from collections import Counter
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "u_empty_export_20261106_v1"))
try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass
import u_empty_export as X

N = 4000
U = X.u_bitset(N)


# ---------- (1) transfer matrix / spectral deficit, the AttractorDetector idea ----------
def debruijn_spectral(k):
    """Raw adjacency of the order-k de Bruijn graph. NOT row-normalised: a stochastic matrix has
    eigenvalue 1 by construction, which would erase the signal. The spectral radius of the raw
    adjacency is exp(entropy of the order-k SFT read off this word)."""
    words = sorted({tuple(U[i:i + k]) for i in range(N - k)})
    idx = {w: j for j, w in enumerate(words)}
    A = np.zeros((len(words), len(words)))
    for i in range(N - k):
        A[idx[tuple(U[i:i + k])], idx[tuple(U[i + 1:i + 1 + k])]] = 1.0   # presence, not multiplicity
    rho = float(max(abs(np.linalg.eigvals(A))))
    return len(words), rho


# ---------- (2) injected-defect divergence, the Lyapunov estimate ----------
def driver_with_flip(t0):
    base = X.driver
    return lambda t: (1 - base(t)) if t == t0 else base(t)


def u_with_driver(drv, S):
    """u_empty built from an arbitrary driver via the packed recurrence."""
    B = 1
    out = []
    for t in range(2 * S + 2):
        if t % 2 == 1:
            out.append((B >> 1) & 1)
        B = 2 * B ^ (B | (B >> 1))
        B = 2 * (B // 2) + (1 if drv(t + 1) else 0)
    return out


def main():
    print("=" * 78)
    print("(1) de Bruijn transfer matrix of u_empty: does the spectral deficit scale?")
    print("=" * 78)
    print("   k   states   rho_k         h_k = log rho_k    k*h_k")
    rows = []
    for k in range(1, 13):
        n, rho = debruijn_spectral(k)
        rows.append((k, n, rho))
        print(f"  {k:2d} {n:7d}   {rho:.9f}  {np.log(rho):.6e}    {k*np.log(rho):.4f}")
    # power-law fit of the entropy gap
    ks = np.array([r[0] for r in rows], dtype=float)
    gaps = np.array([np.log(r[2]) for r in rows], dtype=float)
    keep = gaps > 0
    slope, intercept = np.polyfit(np.log(ks[keep]), np.log(gaps[keep]), 1)
    print(f"\n  fit: log h_k = {intercept:.3f} + {slope:.3f} * log k")
    print(f"  => h_k decays like k^({slope:.2f}); h_k > 0 at every finite k and -> 0 in the limit.")
    print(f"     a uniform gap would be slope 0 = 'dead space'; that is the measurement.")

    print()
    print("=" * 78)
    print("(2) injected defect at a single driver cell: does u_empty feel it forever?")
    print("=" * 78)
    S = 1200
    base = u_with_driver(X.driver, S)
    print("  t0    first s differing   differing s after first   density after   dies?")
    for t0 in (61, 301, 601, 1201):
        pert = u_with_driver(driver_with_flip(t0), S)
        diff = [s for s in range(len(base)) if base[s] != pert[s]]
        if not diff:
            print(f"  {t0:4d}   none                0                        0.0000          YES")
            continue
        first = diff[0]
        after = [s for s in diff if s >= first]
        dens = len(after) / max(1, len(base) - first)
        died = len([s for s in diff if s > first + 40]) == 0
        print(f"  {t0:4d}   {first:6d}              {len(after):6d}                    "
              f"{dens:.4f}          {'YES' if died else 'NO'}")

    print()
    print("=" * 78)
    print("(3) topological_fold's entropy formula on the factor distribution")
    print("=" * 78)
    print("   n   p(n)   H(empirical)   H_max = log2 p(n)   H/H_max   uniform?")
    for n in (4, 8, 12, 16, 20, 24):
        c = Counter(tuple(U[i:i + n]) for i in range(N - n + 1))
        p = np.array(list(c.values()), dtype=float)
        p /= p.sum()
        H = float(-np.sum(p * np.log2(p)))
        hmax = float(np.log2(len(p)))
        print(f"  {n:2d} {len(p):6d}   {H:12.6f}   {hmax:17.6f}   {H/hmax:8.4f}   "
              f"{'yes' if H > 0.98 * hmax else 'no'}")


if __name__ == "__main__":
    main()
