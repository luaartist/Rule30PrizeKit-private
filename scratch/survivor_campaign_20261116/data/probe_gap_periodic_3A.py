"""Probe: does the {3,5}-gap law on v force row-1 010 recurrence (3A) for driver a = alt(!v)?

For each gap word w over {3,5} (periodic v), build a(t): a(2s)=1, a(2s+1)=1-v(s),
compute row1[k] = recon a k 1 for k <= K, and report 010 occurrences in row 1.
"""
import sys, itertools, json

K = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
T = K + 4

def v_from_gaps(gap_word, n, prefix=None):
    v = list(prefix) if prefix else []
    i = 0
    while len(v) < n:
        g = gap_word[i % len(gap_word)]
        v += [1] + [0] * (g - 1)
        i += 1
    return v[:n]

def row1_010(v):
    a = 0
    for t in range(T):
        bit = 1 if t % 2 == 0 else 1 - v[t // 2]
        a |= bit << t
    Wp, Wc = 0, a
    r = [0, (a >> 1) & 1]
    for k in range(2, K + 1):
        Wn = (Wc >> 1) ^ (Wc | Wp)
        Wp, Wc = Wc, Wn
        r.append((Wc >> 1) & 1)
    occ = [k for k in range(0, K - 3) if (r[k + 1], r[k + 2], r[k + 3]) == (0, 1, 0)]
    return occ

res = {}
words = [(3,), (5,), (3, 5), (5, 5, 3), (3, 5, 5, 5), (5, 5, 5, 5, 3), (3, 3, 5), (3, 5, 5)]
for w in words:
    v = v_from_gaps(w, T // 2 + 2)
    occ = row1_010(v)
    late = [k for k in occ if k > K // 2]
    res[str(w)] = {"count": len(occ), "last": occ[-1] if occ else None, "count_second_half": len(late)}
    print(w, res[str(w)], flush=True)
