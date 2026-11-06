import sys
from pathlib import Path
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
P = Path(r"C:\Users\walla\source\repos\diag_crystal_20261106_v1")
P.mkdir(exist_ok=True)
sys.path.insert(0, r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\u_empty_export_20261106_v1")
import u_empty_export as X

U = X.u_bitset(1300)                     # 1300 symbols of u_empty
def survivorDriver(t):                   # column 1 of Psi empty (proved in the library)
    return 1 if t % 2 == 0 else 1 - U[t // 2]

T = 1200
K = 300
a = [survivorDriver(t) for t in range(T + 1)]
R = [[0] * (T + 1) for _ in range(K + 1)]
for t in range(T + 1):
    R[0][t] = 0
    R[1][t] = a[t]
for k in range(1, K):
    Rp, Rc = R[k], R[k - 1]
    row = R[k + 1]
    for t in range(T):
        row[t] = Rp[t + 1] ^ (Rp[t] | Rc[t])
    row[T] = Rp[T] ^ (Rp[T] | Rc[T]) if False else row[T]
    # t=T needs Rp[T+1]: unavailable; leave as is (guard below uses t < T)

def ctz(k):
    for t in range(T):
        if R[k][t]:
            return t
    return None

def header(k):
    c = ctz(k)
    if c is None or c + 5 > T:
        return None
    v = 0
    for i in range(5):
        v = (v << 1) | R[k][c + i]
    return c, v                        # (ctz, low-5-bits header)

# FinSupp with constant K_max requires, for every k >= Kmax + 4:
#   ctz(k) = k - Kmax   and   header in {19, 20b10011=19, 27=0b11011}
# collect violations per k
info = {k: header(k) for k in range(1, K + 1)}
def violates(k, Kmax):
    h = info[k]
    if h is None:
        return False
    c, v = h
    return not (c == k - Kmax and v in (19, 27))

last_good = None
first_bad_for = {}
for Kmax in range(0, K - 4):
    ok = all(not violates(k, Kmax) for k in range(Kmax + 4, K + 1))
    if ok:
        last_good = Kmax
    else:
        first_bad_for.setdefault(Kmax, next(k for k in range(Kmax + 4, K + 1) if violates(k, Kmax)))
print(f"deepest k computed: {K}, time horizon: {T}")
print(f"largest Kmax that survives the crystal test in range: {last_good}")
print(f"=> under FinSupp, Kmax >= {last_good}  (a certified LOWER bound, if any Kmax works at all)")

# distribution of ctz and headers (the honest 'measured' content)
from collections import Counter
cz = Counter(h[0] if h else -1 for k, h in info.items())
hv = Counter(h[1] if h else -1 for k, h in info.items())
print("ctz distribution over k=1..300:", dict(sorted(cz.items())))
print("header distribution:", {f'{k:05b}': v for k, v in sorted(hv.items())})
hits = sum(v for k, v in hv.items() if k in (19, 27))
print(f"headers matching the crystal {hits}/{K}")
