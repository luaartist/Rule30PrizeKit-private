"""Task 3: exact 3A decision for EVENTUALLY periodic drivers with the ACTUAL survivor prefix.

v(s) = u_empty(s) for s <= b (b an actual black, b >= 146), then a periodic {3,5}-gap tail:
v(b + g1) = 1, v(b + g1 + g2) = 1, ...  (tail word w, repeated).  d = alt(!v).
Driver is P-periodic (P = 2L) on t >= T0 := 2(b+1).

Exact method (column cascade):
 * column c_t[k] := recon d k t.  For t >= T0, recon_local => c_t depends only on d(t..t+k-1), all in the
   periodic region, so c_{T0}[k] = W^e_k(0) for the purely periodic driver e(tau) = d(T0+tau); this is
   eventually periodic, obtained exactly from cyclic cycle detection (mu, lam).
 * for t < T0:  c_t[0]=0, c_t[1]=d(t), c_t[k+2] = c_{t+1}[k+1] xor (c_t[k+1] or c_t[k])   (recon def).
   This is a 4-state transducer driven by c_{t+1}.  Given c_{t+1} as exact (pre, per), c_t is computed
   exactly by detecting a repeat of (state, input phase); period of c_t <= 4 * period of c_{t+1}.
 * c_1 = row 1.  3A holds iff `010` occurs in per (cyclic windows).
"""
import sys, json, time
from enum_periodic import brent_fast, necklaces_by_L

U = open("../data/u_empty_S20000.txt").read().strip()


def minimize(pre, per):
    p = len(per)
    for q in range(1, p + 1):
        if p % q == 0 and all(per[i] == per[i % q] for i in range(p)):
            per = per[:q]
            break
    pre = list(pre)
    while pre and pre[-1] == per[-1]:
        pre.pop()
        per = [per[-1]] + per[:-1]
    return pre, per


def next_col(pre, per, dt):
    out = [0, dt]
    seen = {}
    lp, pp = len(pre), len(per)
    k = 0
    while True:
        j = k + 1
        if j >= lp:
            ph = (j - lp) % pp
            key = (out[k], out[k + 1], ph)
            k0 = seen.get(key)
            if k0 is not None:
                break
            seen[key] = k
            x = per[ph]
        else:
            x = pre[j]
        out.append(x ^ (out[k + 1] | out[k]))
        k += 1
    return minimize(out[:k0], out[k0:k])


def build_driver(b, w):
    tail = []
    for g in w:
        tail += [0] * (g - 1) + [1]
    L = len(tail)
    def v(s):
        return int(U[s]) if s <= b else tail[(s - b - 1) % L]
    def d(t):
        return 1 if t % 2 == 0 else 1 - v(t // 2)
    return d, L


def periodic_column0(e_bits, P, cap):
    r = brent_fast(e_bits, P, cap)
    if r is None:
        return None
    mu, lam = r
    mask = (1 << P) - 1
    top = P - 1
    a, b = 0, e_bits
    col = []
    for _ in range(mu + lam):
        col.append(a & 1)
        a, b = b, (((b >> 1) | ((b & 1) << top)) ^ (b | a)) & mask
    pre, per = minimize(col[:mu], col[mu:])
    return pre, per, mu, lam


def row1_exact(b, w, cap=3_000_000):
    d, L = build_driver(b, w)
    P = 2 * L
    T0 = 2 * (b + 1)
    e_bits = 0
    for tau in range(P):
        e_bits |= d(T0 + tau) << tau
    r = periodic_column0(e_bits, P, cap)
    if r is None:
        return None
    pre, per, mu, lam = r
    maxper = len(per)
    for t in range(T0 - 1, 0, -1):
        pre, per = next_col(pre, per, d(t))
        maxper = max(maxper, len(per))
    return {"pre": pre, "per": per, "tail_mu": mu, "tail_lam": lam, "T0": T0, "max_col_period": maxper}


def has010_cyclic(per):
    p = len(per)
    return [i for i in range(p) if (per[i], per[(i + 1) % p], per[(i + 2) % p]) == (0, 1, 0)]


def direct_row1(d, K):
    T = K + 4
    a = 0
    for t in range(T):
        a |= d(t) << t
    Wp, Wc = 0, a
    r = [0, (a >> 1) & 1]
    for k in range(2, K + 1):
        Wp, Wc = Wc, (Wc >> 1) ^ (Wc | Wp)
        r.append((Wc >> 1) & 1)
    return r


def expand(pre, per, n):
    lp = len(pre)
    return [pre[k] if k < lp else per[(k - lp) % len(per)] for k in range(n)]


if __name__ == "__main__":
    LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    BUDGET = float(sys.argv[2]) if len(sys.argv) > 2 else 600
    blacks = [i for i, c in enumerate(U) if c == '1' and i >= 146]
    bsel = [blacks[0], blacks[1], blacks[2]] + [min(blacks, key=lambda x: abs(x - y)) for y in (300, 1000, 3000)]
    log = open("tails.log", "a", encoding="utf-8")
    def say(*x):
        s = " ".join(str(y) for y in x)
        print(s, flush=True); log.write(s + "\n"); log.flush()
    say("=== tails run LMAX", LMAX, "b set", bsel)
    # validation against direct recon
    for b, w in [(bsel[0], (3,)), (bsel[0], (5, 3)), (bsel[1], (3, 3, 5)), (bsel[3], (5,))]:
        res = row1_exact(b, w)
        d, L = build_driver(b, w)
        K = 2 * (b + 1) + 2500
        r_dir = direct_row1(d, K)
        r_cas = expand(res["pre"], res["per"], K + 1)
        mism = sum(1 for k in range(K + 1) if r_dir[k] != r_cas[k])
        say("VALIDATE b", b, "w", w, "depths 0..", K, "mismatches", mism)
        assert mism == 0
    results = []
    t_start = time.time()
    tails = []
    for L in range(3, LMAX + 1):
        for nk in necklaces_by_L(L):
            rots = sorted({nk[i:] + nk[:i] for i in range(len(nk))})
            tails += rots
    for w in tails:
        for b in bsel:
            if time.time() - t_start > BUDGET:
                break
            t0 = time.time()
            res = row1_exact(b, w)
            rec = {"b": b, "tail_word": list(w), "L": sum(w)}
            if res is None:
                rec["status"] = "CAP_EXCEEDED"
            else:
                occ = has010_cyclic(res["per"])
                rec.update({"status": "DECIDED", "T0": res["T0"], "tail_mu": res["tail_mu"], "tail_lam": res["tail_lam"],
                            "row1_preperiod": len(res["pre"]), "row1_period": len(res["per"]),
                            "row1_010_per_period": len(occ), "3A": bool(occ),
                            "max_col_period": res["max_col_period"]})
            rec["sec"] = round(time.time() - t0, 2)
            results.append(rec)
            say(json.dumps(rec))
        if time.time() - t_start > BUDGET:
            say("BUDGET reached"); break
    json.dump(results, open("tails_results.json", "w"), indent=1)
    say("=== done", len(results), round(time.time() - t_start, 1))
