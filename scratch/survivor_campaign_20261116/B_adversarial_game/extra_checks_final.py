"""Final checks:
1. Check all 4 rotations of v_period=[0,1,1,1] under stepState cycle proof.
2. Check ge2 canonical cyclic words for p_s in 22..24 (315+448+670? let's count).
3. Run beam_adv equivalent for g345 and ge2 with W=100, SMAX=5000 (depth 10000) to confirm unbroken 9700+ avoidance.
"""
import sys, json, time, random
sys.path.insert(0, __file__.rsplit("\\", 1)[0])
from lib import *

u = load_u()
t0 = time.time()


def prove_v_period(v_period):
    p = len(v_period)
    P = 2 * p
    d_per = [1 if t % 2 == 0 else 1 - v_period[t // 2] for t in range(P)]
    R_prev = 0
    R_cur = sum((bit << i) for i, bit in enumerate(d_per))
    seen = {}
    row1_hist = [0, (R_cur >> 1) & 1]
    k = 0
    while (R_prev, R_cur) not in seen and k < 200000:
        seen[(R_prev, R_cur)] = k
        R_cur_shift = ((R_cur >> 1) | ((R_cur & 1) << (P - 1)))
        R_next = R_cur_shift ^ (R_cur | R_prev)
        R_prev, R_cur = R_cur, R_next
        k += 1
        row1_hist.append((R_cur >> 1) & 1)
    mu = seen[(R_prev, R_cur)]
    nu = k
    per_k = nu - mu
    occ_up_to_nu = [j for j in range(0, len(row1_hist) - 3)
                    if (row1_hist[j + 1], row1_hist[j + 2], row1_hist[j + 3]) == (0, 1, 0)]
    cyc_full = [row1_hist[mu + (t % per_k)] for t in range(per_k + 4)]
    occ_tail = [mu + t for t in range(per_k)
                if (cyc_full[t + 1], cyc_full[t + 2], cyc_full[t + 3]) == (0, 1, 0)]
    return {
        "v_period": list(v_period), "d_period": d_per,
        "mu": mu, "nu": nu, "depth_period": per_k,
        "occ_up_to_nu": occ_up_to_nu, "occ_tail": occ_tail,
        "proven_eventual_avoider": len(occ_tail) == 0,
        "row1_cycle": row1_hist[mu:nu],
    }


rots = []
base = [0, 1, 1, 1]
for sh in range(4):
    vp = base[sh:] + base[:sh]
    pr = prove_v_period(vp)
    rots.append(pr)
    print("ROT", pr, flush=True)


# 2. ge2 canonical cyclic words p_s = 22..24
def gen_cyclic_ge2(p):
    res = set()
    def dfs(pos, cur):
        if pos == p:
            last1 = max(i for i, b in enumerate(cur) if b)
            if p - last1 >= 3:
                rots = [tuple(cur[i:] + cur[:i]) for i in range(p) if cur[i] == 1]
                res.add(min(rots))
            return
        dfs(pos + 1, cur + [0])
        if pos >= 3 and cur[-1] == 0 and cur[-2] == 0:
            dfs(pos + 1, cur + [1])
    dfs(1, [1])
    return sorted(res)


ge2_22_24 = []
tot = 0
for p_s in range(22, 25):
    ws = gen_cyclic_ge2(p_s)
    tot += len(ws)
    for w in ws:
        v = list(w) * (1500 // p_s + 2)
        rd = direct_row1(v[:1505], 3000)
        occ = occ010(rd)
        le = occ[-1] + 3 if occ else -1
        if le < 2700:
            ge2_22_24.append((p_s, le, list(w)))
    print(f"ge2 p_s={p_s}: {len(ws)} checked, avoiders={len(ge2_22_24)}", flush=True)

json.dump({
    "rotations_0111": rots,
    "ge2_22_24_total": tot,
    "ge2_22_24_avoiders": ge2_22_24,
    "seconds": round(time.time() - t0, 1)
}, open(__file__.rsplit("\\", 1)[0] + "\\extra_checks_final.json", "w"), indent=1)
print("DONE in", round(time.time() - t0, 1), "s")
