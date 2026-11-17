"""Test eventually periodic v = prefix + tail^infty for exact 010-avoidance via exact FSM cycle detection."""
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib


def check_ev_periodic(prefix, tail, max_steps=100000):
    """Exact cycle detection for v = prefix + tail^infty.
    T0 = 2*len(prefix), P = 2*len(tail).
    For k >= 0, column t >= T0 has period P in t: recon(k, t+P) = recon(k, t) for t >= T0.
    So the FULL exact state at step k is:
      (prefix_bits_k[1..T0-1], prefix_bits_{k+1}[1..T0-1], tail_W_k, tail_W_{k+1})
    Wait: recon(k+2, t) = recon(k+1, t+1) xor (recon(k+1, t) | recon(k, t)).
    For t = T0 - 1, recon(k+1, T0) is bit 0 of tail_W_{k+1}!
    For t >= T0, recon(k+2, t) uses t+1 mod P inside [T0 .. T0+P-1]!
    Hence (pref_k, pref_{k+1}, tail_W_k, tail_W_{k+1}) is a 100% EXACT Markov state of recon!
    """
    S0 = len(prefix)
    T0 = 2 * S0
    M = len(tail)
    P = 2 * M
    pmask = (1 << T0) - 1 if T0 > 0 else 0
    tmask = (1 << P) - 1

    # Build initial W0=0, W1 for prefix [0..T0-1] and tail [T0..T0+P-1]
    pref_0, pref_1 = 0, 0
    for s in range(S0):
        pref_1 |= 1 << (2 * s)
        pref_1 |= (1 - prefix[s]) << (2 * s + 1)

    tail_0, tail_1 = 0, 0
    for s in range(M):
        tail_1 |= 1 << (2 * s)
        tail_1 |= (1 - tail[s]) << (2 * s + 1)

    def step_pair(pk_m1, pk, tk_m1, tk):
        # Next tail word (mod P)
        tk_p1 = (((tk >> 1) | ((tk & 1) << (P - 1))) ^ (tk | tk_m1)) & tmask
        if T0 == 0:
            return 0, 0, tk, tk_p1
        # Next prefix word [0..T0-1]; bit T0-1 reads bit 0 of tk (= recon(k, T0))
        top_bit = (tk & 1) << (T0 - 1)
        pk_shift1 = ((pk >> 1) | top_bit) & pmask
        pk_p1 = (pk_shift1 ^ (pk | pk_m1)) & pmask
        return pk, pk_p1, tk, tk_p1

    seen = {(pref_0, pref_1, tail_0, tail_1): 0}
    row1 = [(pref_0 >> 1) & 1 if T0 >= 2 else (tail_0 >> 1) & 1,
            (pref_1 >> 1) & 1 if T0 >= 2 else (tail_1 >> 1) & 1]
    pk_m1, pk, tk_m1, tk = pref_0, pref_1, tail_0, tail_1
    k0 = k1 = None
    for k in range(1, max_steps + 1):
        pk_m1, pk, tk_m1, tk = step_pair(pk_m1, pk, tk_m1, tk)
        b1 = (pk >> 1) & 1 if T0 >= 2 else (tk >> 1) & 1
        row1.append(b1)
        st = (pk_m1, pk, tk_m1, tk)
        if st in seen:
            k0 = seen[st]
            k1 = k
            break
        seen[st] = k
    if k0 is None:
        return None
    while len(row1) <= k1 + 2:
        pk_m1, pk, tk_m1, tk = step_pair(pk_m1, pk, tk_m1, tk)
        b1 = (pk >> 1) & 1 if T0 >= 2 else (tk >> 1) & 1
        row1.append(b1)
    occ_cyc = [K for K in range(k0, k1) if (row1[K + 1], row1[K + 2], row1[K + 3]) == (0, 1, 0)]
    if occ_cyc:
        return None
    all_occ = [K for K in range(0, k1) if (row1[K + 1], row1[K + 2], row1[K + 3]) == (0, 1, 0)]
    K_avoid = max(all_occ) + 1 if all_occ else 0
    return {"prefix": list(prefix), "tail": list(tail), "k0": k0, "k1": k1, "period": k1 - k0, "K_avoid": K_avoid}


def gen_prefixes(max_len, min_gap=1, allowed_gaps=None):
    """Generate valid v prefixes of lengths 1..max_len."""
    res = []
    def bt(cur, last_one):
        if len(cur) > 0:
            res.append(tuple(cur))
        if len(cur) == max_len:
            return
        s = len(cur)
        if last_one is None:
            for b in (0, 1):
                cur.append(b)
                bt(cur, s if b else None)
                cur.pop()
        else:
            dist = s - last_one
            if allowed_gaps is None:
                # allow 0 always, allow 1 if dist >= min_gap
                cur.append(0)
                bt(cur, last_one)
                cur.pop()
                if dist >= min_gap:
                    cur.append(1)
                    bt(cur, s)
                    cur.pop()
            else:
                if dist < max(allowed_gaps):
                    cur.append(0)
                    bt(cur, last_one)
                    cur.pop()
                if dist in allowed_gaps:
                    cur.append(1)
                    bt(cur, s)
                    cur.pop()
    bt([], None)
    return res


def valid_join(prefix, tail, min_gap=1, allowed_gaps=None):
    # Check transition across prefix -> tail*2
    seq = list(prefix) + list(tail) * 3
    ones = [i for i, b in enumerate(seq) if b]
    if not ones:
        return allowed_gaps is None
    for a, b in zip(ones, ones[1:]):
        g = b - a
        if allowed_gaps is None:
            if g < min_gap:
                return False
        else:
            if g not in allowed_gaps:
                return False
    # Also check initial zeros before first 1 if allowed_gaps is specified? Keep general (S = first_one)
    return True


def main():
    # Tails with known small lattice cycles
    tails = [
        ("all0", (0,), 3, None),
        ("g2", (1, 0), 2, {2, 3, 5}),
        ("g3", (1, 0, 0), 3, {3, 4, 5}),
        ("g4", (1, 0, 0, 0), 3, {3, 4, 5}),
        ("g5", (1, 0, 0, 0, 0), 3, {3, 4, 5}),
        ("g23", (1, 0, 1, 0, 0), 2, {2, 3, 5}),
    ]
    for tname, tail, mg, ag in tails:
        prefs = gen_prefixes(8, min_gap=mg, allowed_gaps=ag if tname not in ("all0",) else None)
        t0 = time.time()
        hits = []
        tested = 0
        for p in prefs:
            if not valid_join(p, tail, min_gap=mg, allowed_gaps=ag if tname not in ("all0",) else None):
                continue
            tested += 1
            r = check_ev_periodic(p, tail, max_steps=40000)
            if r:
                hits.append(r)
                print(f"[{tname}] HIT k0={r['k0']} L={r['period']} K_avoid={r['K_avoid']} pref={''.join(map(str,p))} tail={''.join(map(str,tail))}", flush=True)
                if len(hits) >= 5:
                    break
        print(f"DONE {tname}: tested={tested} hits={len(hits)} t={round(time.time()-t0,2)}s", flush=True)


if __name__ == "__main__":
    main()
