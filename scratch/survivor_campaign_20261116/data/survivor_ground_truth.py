"""Exact ground truth for the survivor, computed directly from the Lean definitions.

drv c x (Rule30Ether.lean:387):
  drv 0 p       = if p = 0 then c 0 else x p
  drv (t+1) 0   = c (t+1)
  drv (t+1) (p+1) = rule (drv t p) (drv t (p+1)) (drv t (p+2)),  rule a b c = a xor (b or c)
altCol t = (t % 2 == 0)                        (Rule30PeriodTwoCoupled.lean:40)
u R s    = drv altCol R (2s+1) 1               (Rule30PeriodTwoSideways.lean:280)
alt f t  = if t even then true else f (t/2)    (Rule30ZeroBoundary.lean:628)
Psi R    = Theta (!u R) = lam (alt (!u R)),  lam a k = recon a k 0
recon a 0 t = false; recon a 1 t = a t; recon a (k+2) t = recon a (k+1) (t+1) xor (recon a (k+1) t or recon a k t)

Light cone: with x = empty, drv t p = false for p > t, so arbitrary-precision ints are exact (no window).
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

S_MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20000  # number of u terms
T_MAX = 2 * S_MAX  # simulate times 1..2S; odd times 1,3,..,2S-1 give u(0..S-1)

# ---- u empty, exact ----
row = 1  # time 0: bit0 = altCol 0 = True, rest empty
u = []
for t in range(T_MAX):
    nxt = (row << 1) ^ (row | (row >> 1))
    nxt &= ~1
    if (t + 1) % 2 == 0:
        nxt |= 1
    row = nxt
    if (t + 1) % 2 == 1:  # time 2s+1
        u.append((row >> 1) & 1)
assert len(u) == S_MAX

# ---- survivor driver a(t) = alt(!u)(t), t < 2*S_MAX ----
T = 2 * S_MAX
a_bits = 0
for t in range(T):
    bit = 1 if t % 2 == 0 else 1 - u[t // 2]
    a_bits |= bit << t

# ---- packed recon: W_k bit t = recon a k t; valid while t + k <= T ----
K_MAX = T - 2
W_prev, W_cur = 0, a_bits  # W_0, W_1
psi = [0, a_bits & 1]  # psi[k] = recon a k 0
row1 = [0, (a_bits >> 1) & 1]  # recon a k 1
for k in range(2, K_MAX + 1):
    W_next = (W_cur >> 1) ^ (W_cur | W_prev)
    W_prev, W_cur = W_cur, W_next
    psi.append(W_cur & 1)
    row1.append((W_cur >> 1) & 1)

# ---- facts ----
def gaps(seq, start=0):
    pos = [i for i, b in enumerate(seq) if b and i >= start]
    return pos, [pos[i + 1] - pos[i] for i in range(len(pos) - 1)]

u_pos, u_gaps = gaps(u)
u_pos146, u_gaps146 = gaps(u, 146)
gap_hist = {}
for g in u_gaps146:
    gap_hist[g] = gap_hist.get(g, 0) + 1

# period-7 window claim (EmptyRightClockWindow274: u_empty_period7_window_1_145)
p7_breaks = [s for s in range(1, len(u) - 7) if u[s] != u[s + 7]]

def factor_complexity(seq, nmax=24):
    s = "".join(map(str, seq))
    return [len({s[i:i + n] for i in range(len(s) - n + 1)}) for n in range(1, nmax + 1)]

psi_black = [k for k in range(1, len(psi)) if psi[k]]
row1_010 = [K for K in range(0, len(row1) - 4) if (row1[K + 1], row1[K + 2], row1[K + 3]) == (0, 1, 0)]

out = {
    "S_MAX": S_MAX,
    "u_first_40": "".join(map(str, u[:40])),
    "u_140_220": "".join(map(str, u[140:220])),
    "u_density": round(sum(u) / len(u), 6),
    "u_period7_first_break_s": p7_breaks[:10],
    "u_gap_histogram_from_146": dict(sorted(gap_hist.items())),
    "u_gaps_in_3_5_from_146": all(g in (3, 5) for g in u_gaps146),
    "u_first_gaps_from_146": u_gaps146[:40],
    "u_factor_complexity_full": factor_complexity(u),
    "u_factor_complexity_tail_from_146": factor_complexity(u[146:]),
    "psi_depth_computed": len(psi) - 1,
    "psi_black_count": len(psi_black),
    "psi_last_black_depth": psi_black[-1] if psi_black else None,
    "psi_first_60": "".join(map(str, psi[:60])),
    "psi_density_last_quarter": round(sum(psi[3 * len(psi) // 4:]) / (len(psi) // 4), 6),
    "row1_010_count": len(row1_010),
    "row1_010_last_K": row1_010[-1] if row1_010 else None,
    "row1_010_first": row1_010[:10],
}
dest = Path(__file__).with_name(f"survivor_ground_truth_S{S_MAX}.json")
dest.write_text(json.dumps(out, indent=2), encoding="utf-8")
Path(__file__).with_name(f"u_empty_S{S_MAX}.txt").write_text("".join(map(str, u)), encoding="utf-8")
print(json.dumps(out, indent=2))
