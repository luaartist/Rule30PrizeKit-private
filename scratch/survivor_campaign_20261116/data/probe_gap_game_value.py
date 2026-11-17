"""Game value: longest row-1 010-free stretch an adversary can force using only gap-law choices.

From a start just after an actual black of u (index b, b>=146), v(b+1), v(b+2) are forced 0 and
v(b+3) is the first free choice -> first affected row-1 depth Kstart = 2*(b+3)+1.
We search all gap-law continuations (exhaustive DFS, pruned on first 010 whose window's last
depth >= Kstart) and report the maximum 010-free span achieved, plus the forced-play baseline.
"""
import sys, json, random, time

U = open(sys.argv[1]).read().strip()
N_STARTS = int(sys.argv[2])
NODE_LIMIT = int(sys.argv[3])
SEED = 20261116

def pxor(x, nb):
    s = 1
    while s < nb:
        x ^= (x << s); s <<= 1
    return x & ((1 << nb) - 1)

def step(Dm1, Dm2, n, abit):
    X = ((Dm1 >> 1) | Dm2) & ((1 << (n - 1)) - 1)
    P = pxor(X, n - 1)
    full = (1 << (n + 1)) - 1
    Dn = P << 2
    if abit:
        Dn ^= full & ~1
    return Dn & full & ~1

def prefix_state(vbits):
    ab = []
    for b in vbits:
        ab += [1, 1 - b]
    Dm2, Dm1 = 0, ab[0] << 1
    r = {}
    for n in range(2, len(ab) + 1):
        Dn = step(Dm1, Dm2, n, ab[n - 1])
        r[n - 1] = (Dn >> (n - 1)) & 1
        Dm2, Dm1 = Dm1, Dn
    return Dm1, Dm2, len(ab), r

def push_bits(state, vbits, Kstart):
    Dm1, Dm2, n, r2 = state  # r2 = (r[n-2], r[n-1])
    a2, a1 = r2
    for vb in vbits:
        for ab in (1, 1 - vb):
            n += 1
            Dn = step(Dm1, Dm2, n, ab)
            b = (Dn >> (n - 1)) & 1
            if (a2, a1, b) == (0, 1, 0) and n - 1 >= Kstart:
                return None, n - 1
            a2, a1 = a1, b
            Dm2, Dm1 = Dm1, Dn
    return (Dm1, Dm2, n, (a2, a1)), n - 1

blacks = [i for i, c in enumerate(U) if c == '1' and 300 <= i <= 6000]
rng = random.Random(SEED)
starts = sorted(rng.sample(blacks, N_STARTS))
results = []
t0 = time.time()
for b in starts:
    Dm1, Dm2, n, r = prefix_state([int(c) for c in U[:b + 1]])
    Kstart = 2 * (b + 3) + 1
    st0 = (Dm1, Dm2, n, (r[n - 2], r[n - 1]))
    # actual-play baseline: first 010 >= Kstart in the actual row-1
    best = Kstart - 1
    nodes = 0
    stack = [(st0, 0)]  # 0 = just placed a black
    while stack and nodes < NODE_LIMIT:
        st, _ = stack.pop()
        nodes += 1
        for g in (3, 5):
            vb = [0] * (g - 1) + [1]
            nst, reached = push_bits(st, vb, Kstart)
            best = max(best, reached if nst is not None else reached - 1)
            if nst is not None:
                stack.append((nst, 0))
    results.append({"black_index": b, "Kstart": Kstart, "max_010_free_span": best - Kstart + 1,
                    "nodes": nodes, "exhausted": not stack})
spans = [x["max_010_free_span"] for x in results]
summary = {"starts": N_STARTS, "node_limit": NODE_LIMIT, "all_exhausted": all(x["exhausted"] for x in results),
           "max_span": max(spans), "mean_span": round(sum(spans) / len(spans), 2),
           "span_histogram": {s: spans.count(s) for s in sorted(set(spans))},
           "seconds": round(time.time() - t0, 1)}
print(json.dumps(summary, indent=1))
json.dump({"summary": summary, "results": results},
          open(f"gap_game_spans_{N_STARTS}.json", "w"), indent=1)
