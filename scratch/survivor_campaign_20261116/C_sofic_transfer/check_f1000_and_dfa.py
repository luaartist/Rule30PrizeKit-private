"""Check Theta(1000^inf) rows 0..15 in detail (all 010 occurrences, exact temporal period 8),
and check causal diagonal state count for rows 0..15!"""
from __future__ import annotations


def step_ab(Dm2: int, Dm1: int, n: int, abit: int) -> int:
    mask = ((1 << (n + 1)) - 1) & ~1
    Y = ((Dm1 << 1) | (Dm2 << 2)) & (mask & ~3)
    Z = (abit << 1) ^ Y
    Dn = Z
    sh = 1
    while sh <= n:
        Dn ^= (Dn << sh)
        sh <<= 1
    return Dn & mask


def main():
    # Compute Theta(1000^inf) up to k = 80 (s = 0..39)
    Dm2, Dm1 = 0, 0
    th = [0]
    for s in range(45):
        D1 = step_ab(Dm2, Dm1, 2 * s + 1, 1)
        th.append((D1 >> (2 * s + 1)) & 1)
        D2 = step_ab(Dm1, D1, 2 * s + 2, 1 if s % 4 == 0 else 0)
        th.append((D2 >> (2 * s + 2)) & 1)
        Dm2, Dm1 = D1, D2
    print("Theta(1000^inf)[0..50]:", "".join(map(str, th[:51])))

    rows = [th[:80]]
    for t in range(16):
        prev = rows[-1]
        nxt = [0] + [prev[k + 1] ^ (prev[k] | prev[k - 1]) for k in range(1, len(prev) - 1)]
        rows.append(nxt)

    for t in range(16):
        s = "".join(map(str, rows[t][:55]))
        # find all 010 occurrences at k >= 0 (or k >= 1)
        hits_all = [k for k in range(len(rows[t]) - 2) if rows[t][k:k+3] == [0, 1, 0]]
        print(f"t={t:2d} ({'ODD' if t%2==1 else 'evn'}): {s[:45]}  010@={hits_all}")

    # Verify rows[8] == rows[0] on 0..63, and verify rows 0..7 on 10..63 are period-7!
    print("rows[8][:64] == rows[0][:64]:", rows[8][:64] == rows[0][:64])
    for t in range(8):
        tail = rows[t][10:59]
        p7 = tail == (tail[:7] * 7)
        print(f"  t={t}: tail[10..16]={''.join(map(str, tail[:7]))}, periodic_7_on_10..58={p7}")


if __name__ == "__main__":
    main()
