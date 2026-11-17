"""Task 1+2: validate cyclic dynamics vs direct packed recon, then enumerate primitive necklaces over {3,5}
by total length L (v-period), time period P = 2L, deciding 3A exactly via Brent cycle detection.

Output: enum_results.json (incremental), enum.log.
For each necklace (canonical = lexicographically least rotation): mu, lam, and for EVERY odd row t=2j+1
(i.e. every phase j of v within the period) whether a 010 occurs in row t within the cycle; plus
row-1 count of 010 per cycle (windows starting at state index k in [mu, mu+lam), wrapping).
"""
import sys, json, time
from cyc import driver_from_word

CAP = int(sys.argv[1]) if len(sys.argv) > 1 else 5_000_000
LMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 30
BUDGET = float(sys.argv[3]) if len(sys.argv) > 3 else 900.0


def brent_fast(d, P, cap):
    mask = (1 << P) - 1
    top = P - 1
    ta, tb = 0, d
    ha, hb = d, (((d >> 1) | ((d & 1) << top)) ^ d) & mask
    power = lam = 1
    n = 1
    while ta != ha or tb != hb:
        if power == lam:
            ta, tb = ha, hb
            power <<= 1
            lam = 0
        ha, hb = hb, (((hb >> 1) | ((hb & 1) << top)) ^ (hb | ha)) & mask
        lam += 1
        n += 1
        if n > cap:
            return None
    ta, tb = 0, d
    ha, hb = 0, d
    for _ in range(lam):
        ha, hb = hb, (((hb >> 1) | ((hb & 1) << top)) ^ (hb | ha)) & mask
    mu = 0
    while ta != ha or tb != hb:
        ta, tb = tb, (((tb >> 1) | ((tb & 1) << top)) ^ (tb | ta)) & mask
        ha, hb = hb, (((hb >> 1) | ((hb & 1) << top)) ^ (hb | ha)) & mask
        mu += 1
    return mu, lam


def cycle_scan(d, P, mu, lam):
    mask = (1 << P) - 1
    top = P - 1
    a, b = 0, d
    for _ in range(mu):
        a, b = b, (((b >> 1) | ((b & 1) << top)) ^ (b | a)) & mask
    acc = 0
    cnt1 = 0
    first1 = None
    for j in range(lam):
        c = (((b >> 1) | ((b & 1) << top)) ^ (b | a)) & mask
        m = ~a & b & ~c & mask
        acc |= m
        if m & 2:
            cnt1 += 1
            if first1 is None:
                first1 = mu + j
        a, b = b, c
    return acc, cnt1, first1


def packed_row(d_bits_fn, K, T):
    """direct non-cyclic packed recon (as in data/probe_gap_periodic_3A.py): returns list of W_k ints, k<=K."""
    a = 0
    for t in range(T):
        a |= d_bits_fn(t) << t
    Ws = [0, a]
    for k in range(2, K + 1):
        Ws.append((Ws[-1] >> 1) ^ (Ws[-1] | Ws[-2]))
    return Ws


def validate(word, K=600):
    d, P, v = driver_from_word(word)
    T = K + P + 4
    Ws = packed_row(lambda t: (d >> (t % P)) & 1, K, T)
    mask = (1 << P) - 1
    top = P - 1
    a, b = 0, d
    mism = 0
    checked = 0
    for k in range(K + 1):
        # compare W_k(t) for t in [0, P) (valid while t + k <= T)
        for t in range(P):
            if t + k <= T - 1:
                checked += 1
                if ((Ws[k] >> t) & 1) != ((a >> t) & 1):
                    mism += 1
        a, b = b, (((b >> 1) | ((b & 1) << top)) ^ (b | a)) & mask
    return mism, checked


def necklaces_by_L(L):
    out = []
    def rec(prefix, s):
        if s == L:
            w = tuple(prefix)
            n = len(w)
            rots = [w[i:] + w[:i] for i in range(n)]
            if w == min(rots) and len(set(rots)) == n:  # canonical and primitive
                out.append(w)
            return
        for g in (3, 5):
            if s + g <= L:
                prefix.append(g); rec(prefix, s + g); prefix.pop()
    rec([], 0)
    return out


if __name__ == "__main__":
    log = open("enum.log", "a", encoding="utf-8")
    def say(*x):
        s = " ".join(str(y) for y in x)
        print(s, flush=True); log.write(s + "\n"); log.flush()

    say(f"=== run CAP={CAP} LMAX={LMAX} BUDGET={BUDGET}")
    for w in [(3,), (5,), (3, 5), (3, 3, 5), (3, 5, 5), (3, 5, 5, 5), (3, 3, 3, 5, 5)]:
        mism, checked = validate(w)
        say("VALIDATE", w, "mismatches", mism, "checked_bits", checked)
        assert mism == 0

    results = []
    t_start = time.time()
    for L in range(3, LMAX + 1):
        ws = necklaces_by_L(L)
        for w in ws:
            if time.time() - t_start > BUDGET:
                break
            d, P, v = driver_from_word(w)
            t0 = time.time()
            r = brent_fast(d, P, CAP)
            rec = {"word": list(w), "blocks": len(w), "L": L, "P": P}
            if r is None:
                rec.update({"status": "CAP_EXCEEDED", "cap": CAP})
            else:
                mu, lam = r
                acc, cnt1, first1 = cycle_scan(d, P, mu, lam)
                odd_rows_missing = [t for t in range(1, P, 2) if not (acc >> t) & 1]
                rec.update({"status": "DECIDED", "transient_mu": mu, "cycle_lam": lam,
                            "row1_010_per_cycle": cnt1, "row1_first_010_in_cycle_K": first1,
                            "odd_rows_without_010_in_cycle": odd_rows_missing,
                            "all_phases_3A": not odd_rows_missing,
                            "rows_with_010_mask_hex": hex(acc)})
            rec["sec"] = round(time.time() - t0, 2)
            results.append(rec)
            say(json.dumps(rec))
        json.dump(results, open("enum_results.json", "w"), indent=1)
        if time.time() - t_start > BUDGET:
            say("BUDGET reached during L =", L)
            break
    say("=== done", len(results), "words", round(time.time() - t_start, 1), "s")
