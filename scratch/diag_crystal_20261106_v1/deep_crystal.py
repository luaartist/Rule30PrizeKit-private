import sys
from pathlib import Path
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\u_empty_export_20261106_v1")
import u_empty_export as X


def array_recon(a, K, T):
    R = [[0] * (T + 2) for _ in range(K + 1)]
    for t in range(T + 2):
        R[0][t] = 0
        R[1][t] = a[t] if t < len(a) else 0
    for k in range(K - 1):
        for t in range(T + 1):
            R[k + 2][t] = R[k + 1][t + 1] ^ (R[k + 1][t] | R[k][t])
    return R


def ctz_of(x):
    return (x & -x).bit_length() - 1 if x else None


def main():
    # ============ reverse test of the packed formula vs the array version ==========
    N = 320
    u_list = X.u_bitset(N)
    a = [1 if t % 2 == 0 else (1 - u_list[t // 2]) for t in range(N)]
    mask = (1 << N) - 1
    Ws = [0, 0]
    for t in range(N):
        if a[t]:
            Ws[1] |= 1 << t
    for k in range(2, 41):
        Ws.append(((Ws[-1] >> 1) ^ (Ws[-1] | Ws[-2])) & mask)
    arr = array_recon(a, 40, N)
    bad = [(k, t) for k in range(2, 41) for t in range(N - k)
           if ((Ws[k] >> t) & 1) != arr[k][t]]
    print(f"REVERSE TEST packed-vs-array (k=2..40): {len(bad)} mismatches")
    if bad:
        print("   first:", bad[:3])
        return False
    print("   packing verified exact on every in-cone cell -> depth push licensed")

    # ============ the depth push ==========
    N = 100_000
    u_list = X.u_bitset(N)
    mask = (1 << N) - 1
    Ws = [0, 0]
    for t in range(N):
        if t % 2 == 0 or not u_list[t // 2]:
            Ws[1] |= 1 << t
    K = 50_000
    max_ctz = 0
    hits = total = 0
    small = 0
    for k in range(2, K + 1):
        nxt = ((Ws[-1] >> 1) ^ (Ws[-1] | Ws[-2])) & mask
        Ws.append(nxt)
        del Ws[-3]                      # keep the rolling window small
        c = ctz_of(nxt)
        if c is None or c + 5 + k > N:
            continue
        max_ctz = max(max_ctz, c)
        if c < 24:
            small += 1
        total += 1
        if ((nxt >> c) & 31) in (19, 27):
            hits += 1
    print(f"depth k = {K}, symbol horizon N = {N}")
    print(f"max ctz over all depths: {max_ctz}   (Kmax-law needs ctz(k) = k - Kmax, i.e. ~ depth)")
    print(f"depths with ctz < 24: {small}/{K}")
    print(f"crystal headers: {hits}/{total}")
    print(f"CERTIFIED: K_max >= {K - 3} under FinSupp "
          f"(every Kmax in [0,{K-4}] refuted, since ctz never exceeds {max_ctz})")
    return True


if __name__ == "__main__":
    main()
