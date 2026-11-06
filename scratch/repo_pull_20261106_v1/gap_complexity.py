import sys
from collections import Counter
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\u_empty_export_20261106_v1")
import u_empty_export as X

N = 120_000
u = X.u_bitset(N)
pos = [s for s in range(N) if u[s]]
gaps = [b - a for a, b in zip(pos, pos[1:])]
print(f"symbols {N}, ones {len(pos)}, gaps {len(gaps)}")
print(f"gap alphabet: {sorted(set(gaps))}")
print(f"gap counts:   { {k: v for k, v in sorted(Counter(gaps).items())} }")

# is 22 forbidden?
print(f"\n'22' occurrences: {sum(1 for a, b in zip(gaps, gaps[1:]) if a == 2 and b == 2)}")
# where do 2s and 4s live?
twos = [i for i, g in enumerate(gaps) if g == 2]
fours = [i for i, g in enumerate(gaps) if g == 4]
print(f"gap-2 indices: count {len(twos)}, max index {max(twos) if twos else None}")
print(f"gap-4 indices: count {len(fours)}, max index {max(fours) if fours else None}")
print(f"post-onset-only alphabet (gap index i where pos[i] >= 146): "
      f"{sorted({g for i, g in enumerate(gaps) if pos[i] >= 146})}")

# ---- subword complexity over the 4-letter alphabet ----
print()
print("=" * 60)
print("p_Sigma(m) = distinct length-m factors of the gap sequence")
print("=" * 60)
M = len(gaps)
print("   m   p_Sigma(m)   4^m    delta")
prev = None
for m in range(1, 9):
    cnt = len({tuple(gaps[i:i + m]) for i in range(M - m + 1)})
    d = "" if prev is None else f"{cnt - prev:+d}"
    print(f"  {m:2d}   {cnt:8d}  {4**m:6d}    {d}")
    prev = cnt

# ---- same, but restricted to the post-onset regime (alphabet {3,5}) ----
print()
print("same question on the POST-ONSET gaps only (alphabet {{3,5}}):")
pg = [g for i, g in enumerate(gaps) if pos[i] >= 146]
print(f"   post-onset gaps: {len(pg)}, alphabet {sorted(set(pg))}")
print("   m   p(m)   2^m")
for m in range(1, 9):
    cnt = len({tuple(pg[i:i + m]) for i in range(len(pg) - m + 1)})
    print(f"  {m:2d}   {cnt:5d}  {2**m:4d}")