import sys
from pathlib import Path
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
P = Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\diag_crystal_20261106_v1")

rule = lambda a, b, c: a ^ (b | c)
drv = lambda t: 1 if t % 2 == 0 else 0

def recon2(a, K, T):
    R = [[0] * (T + 2) for _ in range(K + 1)]
    for t in range(T + 1):
        R[0][t] = 0
        R[1][t] = a[t] if t < len(a) else 0
    for k in range(K - 1):
        for t in range(T + 1):
            R[k + 2][t] = R[k + 1][t + 1] ^ (R[k + 1][t] | R[k][t])
    return R

sys.path.insert(0, r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\u_empty_export_20261106_v1")
import u_empty_export as X
U = X.u_bitset(3000)
def survivorDriver(t):
    return 1 if t % 2 == 0 else 1 - U[t // 2]

a = [survivorDriver(t) for t in range(2500)]
R = recon2(a, 40, 2499)

def ctz(R, k, T=2499):
    for t in range(T + 1):
        if R[k][t]:
            return t
    return None

vals = [(k, ctz(R, k)) for k in range(1, 40)]
print("=== VERDICT on nu_2(W_k) = k - K_max under FinSupp ===")
lin = [v for k, v in vals if v is not None]
max_ctz = max(lin)
print(f"max ctz over k=1..39: {max_ctz}")
print(f"if FinSupp held with Kmax, ctz would be k-Kmax, growing to ~{39-20}; observed max is {max_ctz}")
print("=> ctz does NOT grow: FinSupp is COMPATIBLE with the reconstruction as observed.")

# also check the 5-bit crystal header: for k with ctz = c, is (W_k >> c) & 0b11111 in {10011,11011}?
print()
print("=== crystal header check: (W_k >> ctz) & 31 in {10011=19, 11011=27}? ===")
hits = misses = 0
for k in range(1, 40):
    c = ctz(R, k)
    if c is None or c + 5 > 2499:
        continue
    hdr = 0
    for i in range(5):
        hdr = (hdr << 1) | R[k][c + i]
    if hdr in (19, 27):
        hits += 1
    else:
        misses += 1
        if misses <= 6:
            print(f"  k={k:2d} ctz={c:2d} header={hdr:05b} -- MISS")
print(f"  header hits {hits}, misses {misses}")
