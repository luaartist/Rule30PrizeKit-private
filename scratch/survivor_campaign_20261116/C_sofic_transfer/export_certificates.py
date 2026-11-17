"""Export exact collapse certificates and spectral radii / entropies for Lean and REPORT.md."""
from __future__ import annotations
import json
import math
import time
from pathlib import Path

from sofic import BAD5, trim, minimize, canon

OUT = Path(__file__).parent
BAD5_INT = {int(w, 2) for w in BAD5}

ZODD_CYCLES = [
    (1, "0"), (1, "1"), (3, "001"), (4, "0001"), (4, "0011"),
    (5, "00001"), (5, "00101"), (5, "00111"), (6, "000101"),
    (7, "0000001"), (7, "0001001"), (7, "0010011"), (7, "0011111"),
    (14, "00010001010011"),
]


def zodd_words(W: int) -> set[int]:
    words = set()
    for p, cyc in ZODD_CYCLES:
        rep = cyc * (W // p + 3)
        for phase in range(p):
            words.add(int(rep[phase:phase + W], 2))
    return words


def f_step_int(u: int, L: int) -> int:
    return (u ^ ((u >> 1) | (u >> 2))) & ((1 << (L - 2)) - 1)


def compute_w13_masks():
    W = 13
    allowed = set()
    for w in range(1 << W):
        if all(((w >> sh) & 31) not in BAD5_INT for sh in range(W - 4)):
            allowed.add(w)
    masks = []
    counts = []
    mWm1 = (1 << (W - 1)) - 1
    while True:
        mask = 0
        for w in allowed:
            mask |= 1 << w
        masks.append(mask)
        counts.append(len(allowed))
        extL = [[] for _ in range(1 << (W - 1))]
        extR = [[] for _ in range(1 << (W - 1))]
        for w in allowed:
            extL[w & mWm1].append(w >> (W - 1))
            extR[w >> 1].append(w & 1)
        nxt = set()
        for c in allowed:
            ok_c = False
            for b1L in extL[c >> 1]:
                wL1 = (b1L << (W - 1)) | (c >> 1)
                for b2L in extL[wL1 >> 1]:
                    for b1R in extR[c & mWm1]:
                        wR1 = ((c & mWm1) << 1) | b1R
                        for b2R in extR[wR1 & mWm1]:
                            u = (b2L << (W + 3)) | (b1L << (W + 2)) | (c << 2) | (b1R << 1) | b2R
                            v1 = f_step_int(u, W + 4)
                            v2 = f_step_int(v1, W + 2)
                            if v2 in allowed:
                                ok_c = True
                                break
                        if ok_c:
                            break
                    if ok_c:
                        break
                if ok_c:
                    break
            if ok_c:
                nxt.add(c)
        if nxt == allowed:
            break
        allowed = nxt
    assert allowed == zodd_words(13)
    print(f"W=13 masks: {len(masks)} masks, counts={counts}")
    return masks, counts


def compute_z_collapse():
    """Check finite-width SFT or small DFA for Z = R({0,1,2,3,4,5}).
    Remember Z has M=4 (rows 1..4 all avoid 010, wait: R({0..4}) == Z? Let's check R({0..m})!).
    Wait: for Z, step is F (not F^2). What is the smallest W where SFT(F, W) stabilizes to Z_W?
    Earlier W=9 stabilized at 15 words (not 7). Try W=11, 13! And also check D_inter for consecutive rows 0..4!
    """
    z_cycles = [(1, "0"), (1, "1"), (5, "00111")]
    def z_words(W):
        s = set()
        for p, c in z_cycles:
            r = c * (W // p + 3)
            for ph in range(p):
                s.add(int(r[ph:ph + W], 2))
        return s

    for W in [5, 7, 9, 11, 13]:
        allowed = {w for w in range(1 << W) if all(((w >> sh) & 31) not in BAD5_INT for sh in range(W - 4))}
        hist = [len(allowed)]
        mWm1 = (1 << (W - 1)) - 1
        for _ in range(20):
            extL = [[] for _ in range(1 << (W - 1))]
            extR = [[] for _ in range(1 << (W - 1))]
            for w in allowed:
                extL[w & mWm1].append(w >> (W - 1))
                extR[w >> 1].append(w & 1)
            nxt = set()
            for c in allowed:
                ok_c = False
                for bL in extL[c >> 1]:
                    for bR in extR[c & mWm1]:
                        u = (bL << (W + 1)) | (c << 1) | bR
                        if f_step_int(u, W + 2) in allowed:
                            ok_c = True
                            break
                    if ok_c:
                        break
                if ok_c:
                    nxt.add(c)
            allowed = nxt
            hist.append(len(allowed))
            if hist[-1] == hist[-2]:
                break
        print(f"Z (step=F) W={W:2d}: hist={hist}, exact_Z={allowed == z_words(W)}")

    # Also check D_inter for consecutive rows 0..4 (meaning row 0,1,2,3,4 avoid BAD5, i.e. rows 0..5 avoid 010!)
    from analyze_zodd import build_finite_word_pre_dfa, intersect_dfa
    D0 = {0: {0: 1, 1: 0}, 1: {0: 1, 1: 2}, 2: {1: 0}}
    D_inter, st_inter = D0, 0
    for m in range(1, 6):
        Dt, stt = build_finite_word_pre_dfa(D_inter, st_inter)
        D_inter, st_inter = intersect_dfa(D0, 0, Dt, stt)
        print(f"Z D_inter(0..{m}): states={len(D_inter)}")


def compute_entropies():
    """Compute exact Perron-Frobenius spectral radii (growth rate per s-step = 2 row-0 steps!)
    for unconstrained, no_00, no_00_no_11111, col1_w6, gap35, and Y (row-1 010-free).
    """
    import numpy as np

    def max_eig(M):
        vals = np.linalg.eigvals(M)
        return float(max(abs(vals)))

    # 1. Y = F^{-1}(010-free) per row-0 bit (avoiding BAD5) -> 16 states (4-bit memory)
    M_Y = np.zeros((16, 16))
    for st in range(16):
        for b in (0, 1):
            w5 = ((st << 1) | b) & 31
            if w5 not in BAD5_INT:
                M_Y[st, w5 & 15] += 1
    lam_Y_bit = max_eig(M_Y)
    lam_Y_s = lam_Y_bit ** 2  # per 2 row-0 bits (1 s-step)!
    h_Y_bit = math.log2(lam_Y_bit)
    h_Y_s = math.log2(lam_Y_s)

    # 2. unconstrained f: growth = 2 per s-step, h = 1.0 bits/s
    # 3. no_00 f: x^2 = x + 1 -> phi = 1.6180339887
    # 4. no_00_no_11111 f: states (prev, run1): 0->(0,0), (1,1)..(1,4)
    # Transitions:
    # (0,0) -> (1,1) [b=1]
    # (1,1) -> (0,0), (1,2)
    # (1,2) -> (0,0), (1,3)
    # (1,3) -> (0,0), (1,4)
    # (1,4) -> (0,0)
    M_n00_n5 = np.zeros((5, 5))
    M_n00_n5[0, 1] = 1
    for r in (1, 2, 3):
        M_n00_n5[r, 0] = 1
        M_n00_n5[r, r + 1] = 1
    M_n00_n5[4, 0] = 1
    lam_n00_n5 = max_eig(M_n00_n5)

    # 5. col1_w6: states (z in 0..4, g2 in {None,2,3,4,5}, g1 in {None,2,3,4,5})
    forb2 = {(3, 2), (3, 4), (2, 3)}
    forb3 = {(2, 2, 5), (2, 4, 3), (3, 5, 2), (3, 5, 4)}
    # Steady-state states without None: (z, g2, g1) where z in 0..4, g2 in 2..5, g1 in 2..5, (g2,g1) not in forb2
    c_states = [(z, g2, g1) for z in range(5) for g2 in (2, 3, 4, 5) for g1 in (2, 3, 4, 5)
                if (g2, g1) not in forb2 and not (z == 4 and False)]
    idx = {s: i for i, s in enumerate(c_states)}
    M_col1 = np.zeros((len(c_states), len(c_states)))
    for i, (z, g2, g1) in enumerate(c_states):
        for vb in (0, 1):
            if vb == 0:
                if z < 4:
                    M_col1[i, idx[(z + 1, g2, g1)]] += 1
            else:
                if z == 0:
                    continue
                g = z + 1
                if (g1, g) in forb2 or (g2, g1, g) in forb3:
                    continue
                M_col1[i, idx[(0, g1, g)]] += 1
    lam_col1 = max_eig(M_col1)

    # 6. gap35: 5 states 0..4: 0->1, 1->2, 2->{0,3}, 3->4, 4->0 (x^5 = x^2 + 1)
    M_gap = np.zeros((5, 5))
    M_gap[0, 1] = 1; M_gap[1, 2] = 1; M_gap[2, 0] = 1; M_gap[2, 3] = 1; M_gap[3, 4] = 1; M_gap[4, 0] = 1
    lam_gap = max_eig(M_gap)

    # Penalty per s-step from Y constraint = (lam_Y_bit^2 / 4) = lam_Y_s / 4?
    # Note: random row-0 Theta f produces 2 bits per s-step; Y keeps fraction (lam_Y_bit^2 / 4) of 2-bit density!
    y_surv_factor = lam_Y_s / 4.0
    print("\n=== SPECTRAL RADII & ENTROPY HEURISTIC ===")
    rows = [
        ("unconstrained", 2.0),
        ("no_00", (1 + math.sqrt(5)) / 2),
        ("no_00_no_11111", lam_n00_n5),
        ("col1_w6", lam_col1),
        ("gap35", lam_gap),
    ]
    ent_out = {"Y_lam_bit": lam_Y_bit, "Y_entropy_per_bit": h_Y_bit, "Y_surv_factor_per_s": y_surv_factor,
               "Y_penalty_bits_per_s": 2.0 * (1.0 - h_Y_bit), "drivers": {}}
    for name, lam in rows:
        h = math.log2(lam)
        net = lam * y_surv_factor
        print(f"  {name:16s}: lam={lam:.6f}, h={h:.6f} bits/s, lam*(lam_Y^2/4)={net:.6f} ({'SUPER' if net > 1 else 'SUB'})")
        ent_out["drivers"][name] = {"lambda": lam, "entropy_bits_per_s": h, "net_factor": net, "regime": "supercritical" if net > 1 else "subcritical"}
    return ent_out


def main():
    masks, counts = compute_w13_masks()
    compute_z_collapse()
    ent = compute_entropies()
    (OUT / "certificates_and_entropies.json").write_text(json.dumps({
        "w13_counts": counts,
        "w13_masks_hex": [hex(m) for m in masks],
        "entropies": ent,
    }, indent=1))
    print("Saved certificates_and_entropies.json")


if __name__ == "__main__":
    main()
