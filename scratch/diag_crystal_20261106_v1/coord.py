import sys
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
rule = lambda a, b, c: a ^ (b | c)
T = 60; W = T + 8
rows, cur = [], [0] * (2 * W + 1); cur[W] = 1
for _ in range(T + 1):
    rows.append(list(cur))
    l = [0] + cur[:-1]; r = cur[1:] + [0]
    cur = [x ^ (1 if (y or z) else 0) for x, y, z in zip(l, cur, r)]
K = 20
R = [[0] * (T + 2) for _ in range(K + 1)]
for t in range(T + 2):
    R[0][t] = 0
    R[1][t] = rows[t][W] if t <= T else 0        # a = the centre column
for k in range(K - 1):
    for t in range(T + 1):
        R[k + 2][t] = R[k + 1][t + 1] ^ (R[k + 1][t] | R[k][t])
print("find the coordinate: recon[k][t] vs cell(t+shift)(-(k-1)) and other guesses")
for shift in (0, -1, 1, -2, 2, -3):
    bad = sum(1 for k in range(1, 12) for t in range(20, T - 12)
              if R[k][t] != rows[t + shift][W - k + 1])
    print(f"  shift {shift:+d}, cells (-k+1): disagreements {bad}")
print()
print("raw: k=2 row vs centre/parities")
for k in (1, 2, 3, 4):
    print(f"  recon[{k}][0..20]:", "".join(str(R[k][t]) for t in range(21)))
