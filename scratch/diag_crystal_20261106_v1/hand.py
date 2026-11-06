import sys
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\u_empty_export_20261106_v1")
import u_empty_export as X

N = 20
u = X.u_bitset(N)                      # list
a = [1 if t % 2 == 0 else (1 - u[t // 2]) for t in range(N)]
print("a[0..19]      :", "".join(map(str, a)))

R = [[0] * (N + 2) for _ in range(5)]
for t in range(N + 2):
    R[0][t] = 0
for t in range(N + 2):
    R[1][t] = a[t] if t < N else 0
for k in range(3):
    for t in range(N):
        R[k + 2][t] = R[k + 1][t + 1] ^ (R[k + 1][t] | R[k][t])

Ws = [0, 0]
W1 = 0
for t in range(N):
    if a[t]:
        W1 |= 1 << t
Ws[1] = W1
for k in range(2, 5):
    nxt = ((Ws[k - 1] >> 1) ^ (Ws[k - 1] | Ws[k - 2])) & ((1 << 18) - 1)   # mask kills the top bits it loses
    Ws.append(nxt)

for k in range(1, 5):
    pa = "".join(str((Ws[k] >> t) & 1) for t in range(18))
    ar = "".join(str(R[k][t]) for t in range(18))
    print(f"k={k} packed {pa}")
    print(f"    array  {ar}   equal? {pa == ar}")
