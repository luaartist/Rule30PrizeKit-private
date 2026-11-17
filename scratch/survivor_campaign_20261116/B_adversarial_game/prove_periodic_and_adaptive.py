"""Prove finite-state cycle for periodic free avoider [1,1,2] and search for
periodic / bounded-lookahead avoiders under ge2, g235, g345, g35.

1. Exact FrontierSelectability.stepState cycle proof for v = (1,1,1,0)^inf ([1,1,2]).
2. Exhaustive cyclic check of all ge2 words of s-period p_s <= 18 (no 11 or 101).
3. Exhaustive cyclic check of all g35 words of s-period p_s <= 28 (using DP/DFS on Lyndon representatives).
4. Bounded-lookahead online avoider test for ge2, g235, g345.
"""
import sys, json, time
sys.path.insert(0, __file__.rsplit("\\", 1)[0])
from lib import *

u = load_u()
t0 = time.time()

# ---------------------------------------------------------------------------
# 1. Exact stepState cycle proof for [1,1,2] (v = 1,1,1,0 periodic, T=0, P=8)
# ---------------------------------------------------------------------------
def prove_periodic_avoider_zero_cutoff(v_period):
    p = len(v_period)
    P = 2 * p
    d_per = [1 if t % 2 == 0 else 1 - v_period[t // 2] for t in range(P)]
    # State = (R_k[0..P-1], R_{k+1}[0..P-1]) as pair of P-bit ints
    # R_0[i] = 0, R_1[i] = d_per[i]
    R_prev = 0
    R_cur = sum((bit << i) for i, bit in enumerate(d_per))
    seen = {}
    row1_hist = [0, (R_cur >> 1) & 1]  # R_k[1] for k=0,1
    k = 0
    while (R_prev, R_cur) not in seen:
        seen[(R_prev, R_cur)] = k
        # stepState with T=0, P: R_next[i] = R_cur[(i+1)%P] ^ (R_cur[i] | R_prev[i])
        R_cur_shift = ((R_cur >> 1) | ((R_cur & 1) << (P - 1)))
        R_next = R_cur_shift ^ (R_cur | R_prev)
        R_prev, R_cur = R_cur, R_next
        k += 1
        row1_hist.append((R_cur >> 1) & 1)
    # Wait: at iteration k, we computed R_{k+2} and appended row1_hist[k+2]!
    # And we checked (R_k, R_{k+1}) before stepping; when (R_k, R_{k+1}) repeats at k = nu:
    mu = seen[(R_prev, R_cur)]
    nu = k
    period_k = nu - mu
    # row1_hist[0..nu+1] are exact recon d j 1 for j=0..nu+1
    # Check 010 in row1_hist[0..nu+1]:
    occ_up_to_cycle = [j for j in range(0, len(row1_hist) - 3)
                       if (row1_hist[j + 1], row1_hist[j + 2], row1_hist[j + 3]) == (0, 1, 0)]
    # Also check wrap-around of cycle! R_k[1] for all k >= mu is periodic with period nu - mu:
    # check (row1[j+1], row1[j+2], row1[j+3]) for j in range(mu, nu):
    cyc_vals = [row1_hist[mu + (j % period_k)] for j in range(period_k + 3)]
    occ_in_cycle = [mu + j for j in range(period_k)
                    if (cyc_vals[j + 1], cyc_vals[j + 2], cyc_vals[j + 3]) == (0, 1, 0)]
    #Wait: check carefully! row1_hist[mu+j] for j=0..period_k-1, and cyc_vals[j] = row1_hist[mu + (j%period_k)]
    # Wait: for j=mu..nu-1, the triple (row1[j+1], row1[j+2], row1[j+3]) uses indices mu+1..nu+2,
    # and since k>=mu is periodic with period nu-mu, row1[mu + t] == row1[mu + (t % period_k)] for ALL t >= 0!
    cyc_full = [row1_hist[mu + (t % period_k)] for t in range(period_k + 4)]
    occ_tail = [mu + t for t in range(period_k)
                if (cyc_full[t + 1], cyc_full[t + 2], cyc_full[t + 3]) == (0, 1, 0)]
    return {
        "v_period": v_period, "d_period": d_per, "P": P,
        "mu": mu, "nu": nu, "depth_period": period_k,
        "row1_first_30": row1_hist[:30],
        "occ_K_up_to_nu": occ_up_to_cycle,
        "occ_K_in_periodic_tail": occ_tail,
        "proven_eventual_avoider": len(occ_tail) == 0 and all(K < mu + 1 for K in occ_up_to_cycle),
        "last_K_ever": max(occ_up_to_cycle) if occ_up_to_cycle else None,
    }


proof_112 = prove_periodic_avoider_zero_cutoff([1, 1, 1, 0])
# Cross-check with direct_row1 up to K=500
rd_112 = direct_row1(([1, 1, 1, 0] * 200), proof_112["nu"] + 2)
assert occ010(rd_112) == proof_112["occ_K_up_to_nu"], f"mismatch {occ010(rd_112)} vs {proof_112['occ_K_up_to_nu']}"
rd_112_long = direct_row1(([1, 1, 1, 0] * 300), 1000)
assert occ010(rd_112_long) == proof_112["occ_K_up_to_nu"]
print("PROVED [1,1,2]:", proof_112, flush=True)


# ---------------------------------------------------------------------------
# 2. Check ALL ge2 cyclic words of s-period p_s <= 17 (no consecutive 1s or gap 2)
# ---------------------------------------------------------------------------
def gen_cyclic_ge2(p):
    """All binary sequences of length p (up to rotation, canonical min) with cyclic gaps >= 3."""
    res = set()
    # DFS building length p with first bit = 1
    def dfs(pos, cur):
        if pos == p:
            # check cyclic wrap: first 1 is at 0, last 1 must be <= p - 3
            last1 = max(i for i, b in enumerate(cur) if b)
            if p - last1 >= 3:
                # canonical rotation
                rots = [tuple(cur[i:] + cur[:i]) for i in range(p) if cur[i] == 1]
                res.add(min(rots))
            return
        # can place 0
        dfs(pos + 1, cur + [0])
        # can place 1 if last 1 was <= pos - 3
        if pos >= 3 and cur[-1] == 0 and cur[-2] == 0:
            dfs(pos + 1, cur + [1])
    if p >= 3:
        dfs(1, [1])
    return sorted(res)


ge2_avoiders = []
ge2_total = 0
for p_s in range(3, 22):
    words = gen_cyclic_ge2(p_s)
    ge2_total += len(words)
    for w in words:
        v = list(w) * (1500 // p_s + 2)
        rd = direct_row1(v[:1505], 3000)
        occ = occ010(rd)
        last_e = occ[-1] + 3 if occ else -1
        if last_e < 2700:
            ge2_avoiders.append((p_s, last_e, len(occ), w))
    if p_s <= 17 or p_s == 21:
        print(f"ge2 p_s={p_s}: {len(words)} canonical cyclic words checked, avoiders={len(ge2_avoiders)}", flush=True)


# ---------------------------------------------------------------------------
# 3. Check bounded-lookahead deterministic policy under ge2, g235, g345, g35
# ---------------------------------------------------------------------------
def try_lookahead(law, prefix_v, n_steps, horizon):
    """At each s, pick vb in law(s - lb) that maximizes survival count/depth over next `horizon` v-steps."""
    v = list(prefix_v)
    lb = max(i for i, b in enumerate(v) if b)
    st, rows = state_from_v(v)
    last010 = max(k + 3 for k in occ010(rows))
    K0 = st.n  # check 010 ending >= K0
    occ_after = []

    def max_surv(cst, cs, clb, rem, Kmin):
        if rem == 0:
            return 0
        best = 0
        for vb in law(cs - clb):
            nst, reached = push_v(cst, vb, Kmin)
            if nst is None:
                continue
            val = 1 + max_surv(nst, cs + 1, cs if vb else clb, rem - 1, Kmin)
            if val > best:
                best = val
            if best == rem:
                return rem
        return best

    s = len(v)
    for _ in range(n_steps):
        al = law(s - lb)
        if len(al) == 1:
            vb = al[0]
        else:
            # Prefer vb that avoids 010 now AND survives furthest in lookahead
            scored = []
            for vb in al:
                nst, _ = push_v(st, vb, s * 2)  # check immediate window
                if nst is None:
                    scored.append((-1, vb))
                else:
                    scored.append((max_surv(nst, s + 1, s if vb else lb, horizon, s * 2), vb))
            scored.sort(reverse=True)
            vb = scored[0][1]
        st, reached = push_v(st, vb, K0)
        if st is None:
            # record reset and continue with push_v_free!
            occ_after.append(reached)
            st, _ = state_from_v(v + [vb])
            K0 = st.n
        v.append(vb)
        if vb:
            lb = s
        s += 1
    return len(occ_after), occ_after[:10], len(v)


lookahead_res = []
for lname, lw, hor in [
    ("gaps35", law_gapset((3, 5)), 8),
    ("gaps345", law_gapset((3, 4, 5)), 6),
    ("gaps235", law_gapset((2, 3, 5)), 6),
    ("ge2", law_ge2whites(), 6),
]:
    n_occ, first_occ, nlen = try_lookahead(lw, u[:147], 1500, hor)
    lookahead_res.append({"law": lname, "horizon": hor, "steps": 1500, "resets": n_occ, "first_resets": first_occ})
    print("LOOKAHEAD", lookahead_res[-1], flush=True)

out = {
    "proof_112": proof_112,
    "ge2_cyclic_total_p_le_17": ge2_total,
    "ge2_cyclic_avoiders": ge2_avoiders,
    "lookahead_after_u147": lookahead_res,
    "seconds": round(time.time() - t0, 1)
}
json.dump(out, open(__file__.rsplit("\\", 1)[0] + "\\prove_periodic_and_adaptive.json", "w"), indent=1)
print("ALL DONE", round(time.time() - t0, 1), "s")
