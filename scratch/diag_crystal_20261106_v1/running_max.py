import sys
from pathlib import Path
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\u_empty_export_20261106_v1")
import u_empty_export as X
import math

ctz_of = lambda x: (x & -x).bit_length() - 1 if x else None


def main():
    N = 120_000
    u_list = X.u_bitset(N)
    mask = (1 << N) - 1
    # W_0 = 0 (white wall); W_1 = column -1 = survivorDriver, bit t = a(t)
    W1 = 0
    for t in range(N):
        if t % 2 == 0 or not u_list[t // 2]:
            W1 |= 1 << t
    for s in range(100):                       # Psi_col sanity: even times all 1
        assert (W1 >> (2 * s)) & 1, f"even-time bit failed at s={s}"
    print(f"N={N}; W_1 even-time bits all 1: OK")

    Ws = [0, W1 & mask]
    K = 60_000
    marks = {100, 1000, 10_000, 30_000, 60_000}
    stats = {}
    max_ctz = 0
    longest_zero = 0
    cur0 = 0
    for k in range(2, K + 1):
        nxt = ((Ws[-1] >> 1) ^ (Ws[-1] | Ws[-2])) & mask
        Ws.append(nxt); del Ws[-3]
        c = ctz_of(nxt)
        if c is None:
            cur0 += 1
            longest_zero = max(longest_zero, cur0)
        else:
            cur0 = 0
            if c > max_ctz:
                max_ctz = c
        if k in marks:
            stats[k] = (max_ctz, longest_zero)
    print()
    print("     k    running-max-ctz   longest R(k,0)=0 gap   log2(k)+0.83")
    for k in sorted(stats):
        c, z = stats[k]
        print(f"  {k:6d}   {c:14d}   {z:18d}   {math.log2(k)+0.83:10.2f}")
    print()
    print(f"final: max ctz = {max_ctz}, longest R(k,0)=0 gap = {longest_zero}")
    print("both tracking log2(k)+0.83 => bulk is Bernoulli-chaotic; ctz stalls =>",
          "row 0 carries the signal")


if __name__ == "__main__":
    main()
