import sys
from pathlib import Path
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\u_empty_export_20261106_v1")
import u_empty_export as X

ctz_of = lambda x: (x & -x).bit_length() - 1 if x else None


def main():
    N = 120_000
    u_list = X.u_bitset(N)
    mask = (1 << N) - 1
    # a(t) = survivorDriver: even times 1 (Psi_col), odd times !u_empty(t//2)
    W1 = 0
    for t in range(N):
        if t % 2 == 0 or not u_list[t // 2]:
            W1 |= 1 << t
    assert W1 & 1, "R(1,0) must be 1"
    print(f"N = {N};  W_1 = {W1 & 63:06b} mod 64   (expects 111101)")

    K = 60_000
    Ws = [0, W1 & mask]
    marks = {100, 1000, 10_000, 30_000, 60_000}
    stats = {}
    max_ctz = 0
    max_zero_run = 0        # max consecutive k with R(k,0) = 0  -- THE FIXED COUNTER
    cur0 = 0
    zero_total = 0
    ones_at_0 = 0
    for k in range(2, K + 1):
        nxt = ((Ws[-1] >> 1) ^ (Ws[-1] | Ws[-2])) & mask
        Ws.append(nxt); del Ws[-3]
        c = ctz_of(nxt)
        if c is None:
            cur0 += 1
            max_zero_run = max(max_zero_run, cur0)
        else:
            max_ctz = max(max_ctz, c)
            if c > 0:
                cur0 += 1           # ctz > 0  <=>  R(k,0) = 0
                max_zero_run = max(max_zero_run, cur0)
                zero_total += 1
            else:
                cur0 = 0
                ones_at_0 += 1
        if k in marks:
            stats[k] = (max_ctz, max_zero_run, zero_total / k, ones_at_0 / k)
    print()
    print("    k    max-ctz   longest R(k,0)=0 run   frac R=0   frac R=1")
    for k in sorted(stats):
        c, z, f0, f1 = stats[k]
        print(f"  {k:6d}   {c:6d}     {z:12d}          {f0:8.3f}   {f1:8.3f}")
    print()
    print(f"final: max ctz = {max_ctz}; longest run of consecutive R(k,0)=0 across k <= {K} "
          f"= {max_zero_run}")
    print(f"       total depths with R(k,0)=0: {zero_total}/{K}; R(k,0)=1 at {ones_at_0}")
    # compare against the Bernoulli zero-gap law: length m run has prob 2^-m per depth, so
    # expected max over K depths ~ log2(K)
    import math
    print(f"       Bernoulli prediction for the longest zero-run at K={K}: ~{math.log2(K):.1f}")


if __name__ == "__main__":
    main()
