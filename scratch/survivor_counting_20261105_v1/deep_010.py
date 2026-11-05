import time, math, sys

D = int(sys.argv[1]) if len(sys.argv) > 1 else 800000
print(f"depth {D}", flush=True)
t0 = time.time()

def u_empty(S):
    row, out = 1, []
    for t in range(2 * S + 1):
        new = ((row << 1) ^ (row | (row >> 1))) & ~1
        if (t + 1) % 2 == 0:
            new |= 1
        row = new
        if t % 2 == 0:
            out.append((row >> 1) & 1)
    return out[:S]

N = D + 4
u = u_empty(N // 2 + 2)
aPsi = [1 if t % 2 == 0 else 1 - u[t // 2] for t in range(N)]
A = 0
for i, x in enumerate(aPsi):
    if x:
        A |= 1 << i

row0 = [0]
row1 = [0]
prev, cur = 0, A
row0.append(cur & 1)
row1.append((cur >> 1) & 1)
for k in range(2, D + 1):
    prev, cur = cur, (cur >> 1) ^ (cur | prev)
    row0.append(cur & 1)
    row1.append((cur >> 1) & 1)
print(f"  built in {time.time()-t0:.1f}s", flush=True)

occ = [K for K in range(0, D - 3)
       if row1[K+1] == 0 and row1[K+2] == 1 and row1[K+3] == 0]
gaps = [b - a for a, b in zip(occ, occ[1:])]
print(f"  occurrences {len(occ)}   rate {len(occ)/D:.6f}")
print(f"  mean gap {sum(gaps)/len(gaps):.4f}   MAX GAP {max(gaps)}")
print(f"  iid E[max gap] ~ ln(N)/ln(8/7) = {math.log(D)/math.log(8/7):.1f}")

rec, best = [], 0
for i, g in enumerate(gaps):
    if g > best:
        best = g
        rec.append((occ[i+1], g))
print("  record gaps:")
for pos, g in rec:
    print(f"    depth {pos:8d}  gap {g:4d}")

# gap histogram at low end, the structural part
print("  low-gap histogram:")
for g in (1, 2, 3, 4, 5, 6, 7, 8):
    obs = sum(1 for x in gaps if x == g) / len(gaps)
    exp = (7/8)**(g-1) * (1/8)
    print(f"    gap={g}: observed {obs:.5f}  iid {exp:.5f}  ratio {obs/exp:.3f}")

bad = sum(1 for K in occ if K + 4 <= D and row0[K+4] != 1)
print(f"  forcing violations (must be 0): {bad}")
print(f"  total {time.time()-t0:.1f}s")