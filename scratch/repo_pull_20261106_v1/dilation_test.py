import sys
from collections import Counter
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\u_empty_export_20261106_v1")
import u_empty_export as X

N = 120_000
u = X.u_bitset(N)
ub = bytes(u)
pos = [s for s in range(N) if u[s]]
gaps = [b - a for a, b in zip(pos, pos[1:])]

# post-onset
pi0 = next(i for i, g in enumerate(gaps) if pos[i] >= 146)
pg = gaps[pi0:]
M = len(pg)
print(f"post-onset gaps M={M}, alphabet {sorted(set(pg))}")

# ---------- 1. THE DILATION TEST: p_u(n) at large n ----------
print()
print("=" * 70)
print("1. p_u(n) for n up to 180 (tests 3n vs the dilation inequality)")
print("=" * 70)
print("    n    p_u(n)    3n      p(3,5)(floor(n/4.67))")
for n in (8, 12, 14, 20, 30, 40, 60, 80, 100, 120, 140, 160, 161, 180):
    c = len({ub[i:i + n] for i in range(N - n + 1)})
    mag = n // 4.67
    pm = len({tuple(pg[i:i + int(mag)]) for i in range(M - int(mag) + 1)}) if mag >= 1 else 0
    print(f"  {n:4d}  {c:7d}  {3*n:6d}      m={int(mag):2d} -> {pm}")

# ---------- 2. SATURATION DIAGNOSTIC ----------
print()
print("=" * 70)
print("2. half-sample split and hapax counts on {3,5}")
print("=" * 70)
half = pg[:M // 2]
print("   m    p_full   p_half    ratio    hapax(count==1)  distinct")
for m in (4, 8, 16, 24, 32):
    cf = Counter(tuple(pg[i:i + m]) for i in range(M - m + 1))
    ch = Counter(tuple(half[i:i + m]) for i in range(len(half) - m + 1))
    hap = sum(1 for v in cf.values() if v == 1)
    print(f"  {m:2d}   {len(cf):7d}   {len(ch):7d}   {len(cf)/len(ch):5.2f}   "
          f"{hap:9d}      {len(cf)}")

# ---------- 3. LEVEL-2: run lengths of 5s between 3s ----------
print()
print("=" * 70)
print("3. LEVEL-2: r_j = number of 5s between consecutive 3s")
print("=" * 70)
threes = [i for i, g in enumerate(pg) if g == 3]
print(f"   number of 3s in post-onset: {len(threes)}")
rs = [threes[j + 1] - threes[j] - 1 for j in range(len(threes) - 1)]
print(f"   number of level-2 gaps: {len(rs)}")
print(f"   alphabet of r_j: {sorted(set(rs))}")
print(f"   counts: {dict(sorted(Counter(rs).items()))}")
zeros = [j for j, r in enumerate(rs) if r == 0]
print(f"   positions with r_j = 0 (i.e. '33'): {zeros}")

# where the single 33 sits
pairs = [(i, pg[i], pg[i + 1]) for i in range(M - 1) if pg[i] == 3 and pg[i + 1] == 3]
print(f"   '33' pairs (gap-index, values): {pairs}")
print(f"   that is gap indices {[p[0] for p in pairs]} of {M}, "
      f"i.e. {[p[0]/M for p in pairs]} through the sequence")