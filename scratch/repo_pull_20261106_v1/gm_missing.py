import sys
from itertools import product
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\u_empty_export_20261106_v1")
import u_empty_export as X

N = 120_000
u = X.u_bitset(N)

# Golden-Mean words of length n: no two consecutive 1s.  Count = Fib(n+2).
def gm_words(n):
    return [w for w in product((0, 1), repeat=n)
            if not any(w[i] == 1 and w[i + 1] == 1 for i in range(n - 1))]

def factors(n):
    return {tuple(u[i:i + n]) for i in range(N - n + 1)}

for n in (3, 4, 5):
    gm = set(gm_words(n))
    f = factors(n)
    missing = sorted(gm - f)
        # words present in u but NOT golden-mean (should be none, since u has no 11)
    extra = sorted(f - gm)
    print(f"n={n}: |GM|={len(gm)}  |factors(u_empty)|={len(f)}  "
          f"missing={len(missing)}  extra={len(extra)}")
    for w in missing:
        print(f"     MISSING  {''.join(map(str, w))}")
    if extra:
        for w in extra:
            print(f"     EXTRA(not GM)  {''.join(map(str, w))}")
    print()

print("verify the universal invariant u_s & u_{s+1} == 0 over the full prefix:")
bad = [i for i in range(N - 1) if u[i] == 1 and u[i + 1] == 1]
print(f"   positions with '11' in u_empty: {len(bad)}")
print()
print("so p(5)=11 is 13 GM words minus the 2 missing above.")