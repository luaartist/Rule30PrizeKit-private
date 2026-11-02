#!/usr/bin/env python3
"""Step 2: 'Mutagen-style' carrier breeder on the Golden-Mean grammar (0->{0,1}, 1->{0}).
Pipeline mirrors the recovered 5-stage Mutagen shape (mass generate -> coherence flood top 30%
-> error-correction rerank top 50% -> mutation flood (shift / swap / prune+regrow) top 60% -> top 22),
but the 'trees' are carriers and fitness is survival depth from fast bitwise propagation.
Honest note: survival is prefix-monotone in the carrier, so exact DFS/SAT is the ground truth;
the breeder is evaluated *against* SAT, not assumed to be good."""
import random
import generalp as G


def grammar_random(K, rnd, p1=None):
    p1 = rnd.uniform(0.1, 0.5) if p1 is None else p1
    g = [1]  # first-one slot
    # slot after first-one is forced 0 (a_{n+1}=0)
    g.append(0)
    while len(g) < K:
        if g[-1] == 1:
            g.append(0)
        else:
            g.append(1 if rnd.random() < p1 else 0)
    return g


def repair(g):
    g = list(g)
    g[0] = 1
    if len(g) > 1:
        g[1] = 0
    for i in range(1, len(g) - 1):
        if g[i] and g[i + 1]:
            g[i + 1] = 0
    return g


def fitness(g, col0, n, delta, mode, Smax):
    M = 2 * n + delta
    L = M + 2 * Smax + 4
    b = G.carrier_to_b(g, n, mode, L)
    C = G.columns(col0, b, L, M + Smax)
    s = 0
    while s < Smax:
        c = C[M + s]
        j0 = (c >> s) & 1
        j1 = (c >> (s + 1)) & 1
        if j0 and j1:
            s += 1
        else:
            return s + 0.5 * j0
    return float(s)


def regrow(g, cut, rnd):
    g = g[:cut]
    K = len(g)
    return g


def mutate(g, other, rnd, K):
    kind = rnd.choice(["shift", "swap", "prune"])
    g = list(g)
    if kind == "shift":      # threshold_shift analogue: shift a window by one slot
        i = rnd.randrange(2, K - 2)
        j = min(K, i + rnd.randint(2, 8))
        g[i:j] = [0] + g[i:j - 1]
    elif kind == "swap":     # feature_swap analogue: take a segment from another carrier
        i = rnd.randrange(2, K - 2)
        j = min(K, i + rnd.randint(2, 10))
        g[i:j] = other[i:j]
    else:                    # subtree_prune analogue: cut tail and regrow by grammar
        i = rnd.randrange(2, K - 1)
        g = g[:i]
        while len(g) < K:
            g.append(0 if g[-1] == 1 else (1 if rnd.random() < 0.3 else 0))
    return repair(g)


def breed(col0, n, delta, mode, Smax=20, pop=600, gens=40, seed=0, log_samples=None):
    rnd = random.Random(seed)
    M = 2 * n + delta
    K = (delta + 2 * Smax + 8) if mode == "dense" else (delta + 2 * Smax + 8) // 2 + 4
    f = lambda g: fitness(g, col0, n, delta, mode, Smax)
    P = [grammar_random(K, rnd) for _ in range(pop)]
    best = (-1, None)
    for gen in range(gens):
        sc = sorted(((f(g), g) for g in P), key=lambda x: -x[0])
        if log_samples is not None:
            log_samples.extend(sc[:: max(1, len(sc) // 60)])
        if sc[0][0] > best[0]:
            best = sc[0]
        flood = [g for _, g in sc[: int(0.3 * len(sc))]]            # coherence flood
        rer = []                                                    # error-correction rerank
        for g in flood:
            h = list(g)
            hs = f(h)
            for i in range(2, K):
                h2 = list(h)
                h2[i] ^= 1
                h2 = repair(h2)
                s2 = f(h2)
                if s2 > hs:
                    h, hs = h2, s2
            rer.append((hs, h))
        rer.sort(key=lambda x: -x[0])
        rer = [g for _, g in rer[: max(2, int(0.5 * len(rer)))]]
        mut = list(rer)                                             # mutation flood
        while len(mut) < pop:
            mut.append(mutate(rnd.choice(rer), rnd.choice(rer), rnd, K))
        mut = sorted(mut, key=lambda g: -f(g))[: int(0.6 * len(mut))]
        P = mut[:22] + [grammar_random(K, rnd) for _ in range(pop - 22)]  # final 22 + fresh blood
    return best


if __name__ == "__main__":
    import sys, time
    # SAT truth vs breeder, a few configs (P=2 odd reference + some P, dense)
    cfgs = [([1, 0], "odd", 5, 7), ([1, 0], "odd", 5, 2), ([1, 0], "odd", 8, 5),
            ([1, 1, 0], "dense", 5, 3), ([1, 0, 0, 1], "dense", 8, 4), ([1, 0, 1, 1, 0], "dense", 5, 6)]
    for col0, mode, delta, n in cfgs:
        t = time.time()
        truth = G.max_survival(col0, n, delta, 20, mode)
        b = breed(col0, n, delta, mode, Smax=20, pop=300, gens=25, seed=1)
        print(f"P={len(col0)} {mode} d={delta} n={n}  SAT_truth={truth}  breeder_best={b[0]:.1f}  ({time.time()-t:.0f}s)", flush=True)
