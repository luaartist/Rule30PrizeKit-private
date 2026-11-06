import sys
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\u_empty_export_20261106_v1")
import u_empty_export as X


def pcount(seq, n, N):
    """distinct length-n factors over the first N symbols"""
    return len({tuple(seq[i:i + n]) for i in range(N - n + 1)})


def main():
    N = 120_000
    u = X.u_bitset(N)                       # list of 0/1, index s

    print("=" * 72)
    print("A. u_empty factor complexity at N = 120,000")
    print("=" * 72)
    print("   n    p(n)    2^n        #RS(n)=p(n+1)-p(n)")
    prev = pcount(u, 1, N)
    print(f"   1  {prev:6d}  {2**1:8d}        -")
    for n in range(2, 15):
        cur = pcount(u, n, N)
        print(f"  {n:2d}  {cur:6d}  {2**n:8d}        {cur - prev:4d}")
        prev = cur

    print()
    print("=" * 72)
    print("B. R(k,0) factor complexity, k = 0..60000")
    print("=" * 72)
    u_list = X.u_bitset(N)
    mask = (1 << N) - 1
    W1 = 0
    for t in range(N):
        if t % 2 == 0 or not u_list[t // 2]:
            W1 |= 1 << t
    Ws = [0, W1 & mask]
    K = 60_000
    row0 = [0, 1]                            # R(0,0)=0 (wall), R(1,0)=1
    for k in range(2, K + 1):
        nxt = ((Ws[-1] >> 1) ^ (Ws[-1] | Ws[-2])) & mask
        Ws.append(nxt); del Ws[-3]
        row0.append(nxt & 1)
    M = len(row0)
    print(f"   sequence length M = {M}; density of 1s = {sum(row0)/M:.4f}")
    print("   n    p(n)    2^n       #RS(n)")
    prev = pcount(row0, 1, M)
    print(f"   1  {prev:6d}  {2**1:8d}       -")
    for n in range(2, 13):
        cur = pcount(row0, n, M)
        print(f"  {n:2d}  {cur:6d}  {2**n:8d}       {cur - prev:4d}")
        prev = cur

    print()
    print("=" * 72)
    print("C. your k=1..6 even-step formulas, verified against the packed recon")
    print("=" * 72)
    # rebuild recon columns Ws for k=1..8, t up to 4000
    W = {}
    w1 = 0
    for t in range(N):
        if t % 2 == 0 or not u_list[t // 2]:
            w1 |= 1 << t
    W[0] = 0
    W[1] = w1
    for k in range(2, 9):
        W[k] = (W[k - 1] >> 1) ^ (W[k - 1] | W[k - 2])
    bit = lambda k, t: (W[k] >> t) & 1
    S = 1500
    checks = [
        ("R(1,2s) = 1", lambda s: bit(1, 2 * s) == 1),
        ("R(2,2s) = u_s", lambda s: bit(2, 2 * s) == u[s]),
        ("R(3,2s) = 1^u_s", lambda s: bit(3, 2 * s) == (1 ^ u[s])),
        ("R(4,2s) = u_{s+1}", lambda s: bit(4, 2 * s) == u[s + 1]),
        ("R(5,2s) = 1^u_s  <-- your collapse", lambda s: bit(5, 2 * s) == (1 ^ u[s])),
        ("R(6,2s) = u_s^u_{s+1}^u_{s+2}  <-- your collapse",
         lambda s: bit(6, 2 * s) == (u[s] ^ u[s + 1] ^ u[s + 2])),
        ("R(1,2s+1) = 1^u_s", lambda s: bit(1, 2 * s + 1) == (1 ^ u[s])),
        ("R(2,2s+1) = u_s", lambda s: bit(2, 2 * s + 1) == u[s]),
        ("R(3,2s+1) = 1^u_{s+1}", lambda s: bit(3, 2 * s + 1) == (1 ^ u[s + 1])),
        ("R(4,2s+1) = u_s & u_{s+1}", lambda s: bit(4, 2 * s + 1) == (u[s] & u[s + 1])),
        ("R(5,2s+1) = u_{s+2}^(u_s | (1^u_{s+1}))",
         lambda s: bit(5, 2 * s + 1) == (u[s + 2] ^ (u[s] | (1 ^ u[s + 1])))),
    ]
    for name, f in checks:
        bad = [s for s in range(S) if not f(s)]
        print(f"   {'OK  ' if not bad else 'FAIL'}  {name}"
              + ("" if not bad else f"   ({len(bad)} violations, first s={bad[0]})"))

    print()
    print("   the invariant your collapse forces: R(3,2s) == R(5,2s) for all s?")
    print(f"   {(W[3] ^ W[5]) & int('01'*2000, 2) == 0}  (masking the even-time bits)")


if __name__ == "__main__":
    main()