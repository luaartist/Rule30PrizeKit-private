"""Exact cyclic depth dynamics for purely periodic drivers.

For a driver d with time-period P, W_k(t) = recon d k t is P-periodic in t.
State at depth k: (W_k, W_{k+1}) as P-bit ints (bit t = value at time t mod P).
  W_{k+2} = rot(W_{k+1}) xor (W_{k+1} | W_k),   rot(W)(t) = W(t+1 mod P)
Start: W_0 = 0, W_1 = d.
"""
import sys, json, time


def driver_from_word(word, phase=0):
    """v periodic from gap word (v(0)=1 starts block 0); d(2s)=1, d(2s+1)=1-v(s). Returns (d_int, P)."""
    v = []
    for g in word:
        v += [1] + [0] * (g - 1)
    L = len(v)
    P = 2 * L
    d = 0
    for t in range(P):
        bit = 1 if t % 2 == 0 else 1 - v[(t // 2) % L]
        d |= bit << t
    return d, P, v


def make_step(P):
    mask = (1 << P) - 1
    top = P - 1

    def step(a, b):
        return b, (((b >> 1) | ((b & 1) << top)) ^ (b | a)) & mask
    return step


def brent(d, P, cap):
    """Return (mu, lam) for the pair sequence x_k=(W_k,W_{k+1}), x_0=(0,d); or None if cap exceeded."""
    step = make_step(P)
    x0 = (0, d)
    power = lam = 1
    tort = x0
    hare = step(*x0)
    n = 1
    while tort != hare:
        if power == lam:
            tort = hare
            power <<= 1
            lam = 0
        hare = step(*hare)
        lam += 1
        n += 1
        if n > cap:
            return None
    # find mu
    tort = hare = x0
    for _ in range(lam):
        hare = step(*hare)
    mu = 0
    while tort != hare:
        tort = step(*tort)
        hare = step(*hare)
        mu += 1
    return mu, lam


def cycle_010(d, P, mu, lam):
    """OR over the cycle (with wraparound) of the mask of times t where (W_k,W_{k+1},W_{k+2})(t) = 0,1,0,
    plus count of 010 at t=1 within one cycle period of k-starts. Also returns state at mu."""
    step = make_step(P)
    x = (0, d)
    for _ in range(mu):
        x = step(*x)
    mask = (1 << P) - 1
    acc = 0
    cnt_row1 = 0
    first_row1 = None
    a, b = x
    for j in range(lam):
        _, c = step(a, b)
        m = (~a) & b & (~c) & mask
        acc |= m
        if (m >> 1) & 1:
            cnt_row1 += 1
            if first_row1 is None:
                first_row1 = mu + j
        a, b = b, c
    return acc, cnt_row1, first_row1


if __name__ == "__main__":
    for w in [(3,), (5,), (3, 5), (5, 5, 3), (3, 3, 5), (3, 5, 5), (3, 5, 5, 5), (5, 5, 5, 5, 3)]:
        d, P, v = driver_from_word(w)
        t0 = time.time()
        r = brent(d, P, 10 ** 7)
        if r is None:
            print(w, P, "cap exceeded", round(time.time() - t0, 1)); continue
        mu, lam = r
        acc, c1, f1 = cycle_010(d, P, mu, lam)
        odd_ok = all((acc >> t) & 1 for t in range(1, P, 2))
        print(w, "P", P, "mu", mu, "lam", lam, "row1_010_in_cycle", c1, "all_odd_rows_ok", odd_ok, round(time.time() - t0, 2), flush=True)
