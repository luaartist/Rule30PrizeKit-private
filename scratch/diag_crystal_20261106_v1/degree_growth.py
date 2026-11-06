import sys
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\u_empty_export_20261106_v1")
import u_empty_export as X


def main():
    N = 120_000
    u_list = X.u_bitset(N)
    ubytes = bytes(u_list)                       # fast window slicing
    w1 = 0
    for t in range(N):
        if t % 2 == 0 or not u_list[t // 2]:
            w1 |= 1 << t
    W = {0: 0, 1: w1}
    KMAX = 12
    for k in range(2, KMAX + 1):
        W[k] = (W[k - 1] >> 1) ^ (W[k - 1] | W[k - 2])
    S = 8_000

    def check(k, t_of, label):
        outs = [((W[k] >> t_of(s)) & 1) for s in range(S)]
        for m in range(1, 9):
            tab = {}
            cons = True
            for s in range(S):
                key = ubytes[s:s + m]
                o = outs[s]
                if key in tab:
                    if tab[key] != o:
                        cons = False
                        break
                else:
                    tab[key] = o
            if not cons:
                continue
            keys = list(tab)
            idx = set(keys)
            viol = None
            for a in keys:
                for b in keys:
                    ab = bytes(x ^ y for x, y in zip(a, b))
                    if ab not in idx:
                        continue
                    for c in keys:
                        abc = bytes(x ^ y for x, y in zip(ab, c))
                        if abc in idx and (tab[a] ^ tab[b] ^ tab[c] ^ tab[abc]):
                            viol = (a, b, c, abc)
                            break
                    if viol:
                        break
                if viol:
                    break
            return m, len(tab), ("AFFINE" if viol is None else "NON-AFFINE"), viol
        return None

    print("=" * 74)
    print("for the SMALLEST u-window that makes R(k, t) well-defined, is it affine?")
    print("=" * 74)
    print("   k   even-time                    odd-time")
    for k in range(2, KMAX + 1):
        e = check(k, lambda s: 2 * s, "even")
        o = check(k, lambda s: 2 * s + 1, "odd")
        fe = (f"m={e[0]} ({e[1]:3d} in) {e[2]:10s}" if e else "no consistent m<=8")
        fo = (f"m={o[0]} ({o[1]:3d} in) {o[2]:10s}" if o else "no consistent m<=8")
        print(f"  {k:2d}   {fe}   {fo}")
    print()
    print("a NON-AFFINE verdict is a certified violation of the degree-1 collapse.")
    print("AFFINE means consistent with the collapse, not a proof of it.")


if __name__ == "__main__":
    main()


if __name__ == "__main__":
    main()


def main():
    N = 200_000
    u_list = X.u_bitset(N)
    W = {}
    w1 = 0
    for t in range(N):
        if t % 2 == 0 or not u_list[t // 2]:
            w1 |= 1 << t
    W[0] = 0
    W[1] = w1
    KMAX = 16
    for k in range(2, KMAX + 1):
        W[k] = (W[k - 1] >> 1) ^ (W[k - 1] | W[k - 2])
    bit = lambda k, t: (W[k] >> t) & 1

    S = 20_000                         # s range
    print("Is R(k, 2s) affine in (u_s..u_{s+m-1})?  m = window width")
    print()
    print("   k   smallest functional m   ANF degree at that m   affine?")
    for k in range(2, KMAX + 1):
        best = None
        for m in range(1, 9):
            table = {}
            ok = True
            for s in range(S):
                key = tuple(u_list[s + i] for i in range(m))
                out = bit(k, 2 * s)
                if key in table and table[key] != out:
                    ok = False
                    break
                table[key] = out
            if ok:
                best = (m, table)
                break
        if best is None:
            print(f"  {k:2d}   >8 (needs wider window)")
            continue
        m, table = best
        deg = anf_degree(table, m)
        cov = len(table) / 2 ** m
        print(f"  {k:2d}   m={m}  ({len(table)}/{2**m} inputs, {cov:.0%} covered)      "
              f"{deg if deg is not None else 'incomplete':>4}          "
              f"{'YES' if deg is not None and deg <= 1 else ('no' if deg is not None else '?')}")

    print()
    print("=" * 72)
    print("the same question at ODD times (t = 2s+1)")
    print("=" * 72)
    print("   k   smallest functional m   ANF degree   affine?")
    for k in range(2, KMAX + 1):
        best = None
        for m in range(1, 9):
            table = {}
            ok = True
            for s in range(S):
                key = tuple(u_list[s + i] for i in range(m))
                out = bit(k, 2 * s + 1)
                if key in table and table[key] != out:
                    ok = False
                    break
                table[key] = out
            if ok:
                best = (m, table)
                break
        if best is None:
            print(f"  {k:2d}   >8 (needs wider window)")
            continue
        m, table = best
        deg = anf_degree(table, m)
        print(f"  {k:2d}   m={m}  ({len(table)}/{2**m})      "
              f"{deg if deg is not None else 'incomplete':>4}          "
              f"{'YES' if deg is not None and deg <= 1 else ('no' if deg is not None else '?')}")


if __name__ == "__main__":
    main()