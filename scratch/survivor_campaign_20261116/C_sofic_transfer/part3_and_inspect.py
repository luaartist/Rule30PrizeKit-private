"""Inspect Boundary m=16/18 survivors on Z_odd cycles, and run Lean Collapse Certificate Discovery."""
from __future__ import annotations
import json
import time
from pathlib import Path

from sofic import BAD5, trim, minimize, canon, factor_dfa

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


def inspect_boundary():
    print("=== BOUNDARY m=16 on 0000001 (inspecting survivors) + m=18 check ===")
    t0 = time.time()
    # Inspect m=16 on 0000001
    m = 16
    T_sim = 80
    cyc = "0000001"
    p = len(cyc)
    cbits = [int(c) for c in cyc]
    surv16 = []
    for phase in range(p):
        tail_int = 0
        for k in range(m, m + 2 * T_sim + 6):
            if cbits[(phase + k) % p]:
                tail_int |= 1 << k
        for pre in range(1 << (m - 2)):
            cur = 2 | (pre << 2) | tail_int
            ok = True
            f_out = []
            for s in range(T_sim):
                if ((cur >> 1) & 1) == 0:
                    ok = False
                    break
                cur = ((cur >> 1) ^ (cur | (cur << 1))) & ~1
                f_out.append((cur >> 1) & 1)
                cur = ((cur >> 1) ^ (cur | (cur << 1))) & ~1
            if ok:
                L_pref = "01" + "".join(str((pre >> i) & 1) for i in range(m - 2))
                f_str = "".join(map(str, f_out))
                surv16.append({"phase": phase, "L_0_15": L_pref, "f_0_40": f_str[:40], "f_40_80": f_str[40:80]})
    print(f"m=16 on 0000001: {len(surv16)} survivors:")
    for item in surv16:
        print(" ", item)

    # m=18 on all 4 attractors
    m18 = 18
    res18 = {}
    for cyc in ["0", "00111", "0001", "0000001"]:
        p = len(cyc)
        cbits = [int(c) for c in cyc]
        max_s = 0
        scnt = 0
        sex = []
        for phase in range(p):
            tail_int = 0
            for k in range(m18, m18 + 2 * T_sim + 6):
                if cbits[(phase + k) % p]:
                    tail_int |= 1 << k
            for pre in range(1 << (m18 - 2)):
                cur = 2 | (pre << 2) | tail_int
                died_s = None
                f_out = []
                for s in range(T_sim):
                    if ((cur >> 1) & 1) == 0:
                        died_s = s
                        break
                    cur = ((cur >> 1) ^ (cur | (cur << 1))) & ~1
                    f_out.append((cur >> 1) & 1)
                    cur = ((cur >> 1) ^ (cur | (cur << 1))) & ~1
                if died_s is None:
                    scnt += 1
                    if len(sex) < 10:
                        sex.append({"phase": phase, "f_0_40": "".join(map(str, f_out[:40]))})
                    max_s = T_sim
                elif died_s > max_s:
                    max_s = died_s
        res18[cyc] = {"m": m18, "max_InX_s": max_s, "survivors": scnt, "examples": sex}
        print(f"  m=18 cyc={cyc:7s}: max_InX_s={max_s:2d}, survivors={scnt}")
    print(f"Boundary inspection done in {time.time()-t0:.2f}s")
    return {"m16_0000001_survivors": surv16, "m18": res18}


def f_step_int(u: int, L: int) -> int:
    return (u ^ ((u >> 1) | (u >> 2))) & ((1 << (L - 2)) - 1)


def lean_collapse_discovery():
    print("\n=== LEAN COLLAPSE CERTIFICATE DISCOVERY ===")
    t0 = time.time()
    zodd_11 = zodd_words(11)
    assert len(zodd_11) == 76
    # Cross-check against zodd_analysis.json
    zdata = json.loads((OUT / "zodd_analysis.json").read_text())
    print("zodd_analysis.json top keys:", list(zdata.keys()))

    # 1) Test iterative finite-width SFT elimination under F^2!
    # Also test ONE-ROW (F, not F^2) elimination for Z = R(all rows)!
    def sft_collapse(step_pow: int, W: int, max_iter: int = 12):
        # Allowed_0 = all W-bit words with no BAD5 5-subword.
        allowed = set()
        for w in range(1 << W):
            if all(((w >> sh) & 31) not in BAD5_INT for sh in range(W - 4)):
                allowed.add(w)
        hist = [len(allowed)]
        mWm1 = (1 << (W - 1)) - 1
        delta = 2 * step_pow  # 2 for F, 4 for F^2
        for it in range(max_iter):
            extL = [set() for _ in range(1 << (W - 1))]
            extR = [set() for _ in range(1 << (W - 1))]
            for w in allowed:
                extL[w & mWm1].add(w >> (W - 1))
                extR[w >> 1].add(w & 1)
            # Extend `c in allowed` by `step_pow` bits left and `step_pow` bits right (all (W)-subwords in allowed)
            # For step_pow=2 (F^2): 2 bits left, 2 bits right
            # For step_pow=1 (F): 1 bit left, 1 bit right
            nxt = set()
            if step_pow == 1:
                for c in allowed:
                    ok_c = False
                    for bL in extL[c >> 1]:
                        for bR in extR[c & mWm1]:
                            u = (bL << (W + 1)) | (c << 1) | bR
                            v1 = f_step_int(u, W + 2)
                            if v1 in allowed:
                                ok_c = True
                                break
                        if ok_c:
                            break
                    if ok_c:
                        nxt.add(c)
            elif step_pow == 2:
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
            allowed = nxt
            hist.append(len(allowed))
            if hist[-1] == hist[-2]:
                break
        return hist, allowed

    # First check Z (step_pow=1) for W = 5, 7, 9
    print("--- SFT elimination for Z (F, step=1) ---")
    z_cycles = [(1, "0"), (1, "1"), (5, "00111")]
    z_res = {}
    for W in [5, 7, 9]:
        hist, alw = sft_collapse(1, W)
        zw = set()
        for p, cyc in z_cycles:
            rep = cyc * (W // p + 3)
            for ph in range(p):
                zw.add(int(rep[ph:ph + W], 2))
        z_res[W] = {"hist": hist, "final": len(alw), "expected_Z_W": len(zw), "exact": (alw == zw)}
        print(f"  Z (step=F) W={W:2d}: hist={hist}, exact_match={alw == zw} ({len(alw)} vs {len(zw)})")

    print("--- SFT elimination for Z_odd (F^2, step=2) ---")
    zodd_sft = {}
    for W in [5, 7, 9, 11, 13, 15]:
        t1 = time.time()
        hist, alw = sft_collapse(2, W, max_iter=15)
        zw = zodd_words(W)
        # Also if W >= 11, check how many distinct 11-subwords exist in `alw`!
        sub11 = None
        if W >= 11:
            sub11 = set()
            for w in alw:
                for sh in range(W - 11 + 1):
                    sub11.add((w >> sh) & 2047)
        zodd_sft[W] = {
            "hist": hist, "final": len(alw), "expected_Zodd_W": len(zw),
            "exact": (alw == zw),
            "sub11_count": len(sub11) if sub11 is not None else None,
            "sub11_exact": (sub11 == zodd_11) if sub11 is not None else None,
            "time": round(time.time() - t1, 2),
        }
        print(f"  Z_odd (step=F^2) W={W:2d}: hist={hist}, final={len(alw)} vs {len(zw)}, "
              f"exact={alw == zw}, sub11={len(sub11) if sub11 is not None else None} ({time.time()-t1:.2f}s)", flush=True)

    # 2) ALSO test if checking FULL rows 0, 2, 4, 6, 8, 10, 12, 14 (i.e. BAD5 in row 2n for n=0..7)
    # on a finite window of width W_init = 11 + 4*7 = 39? NO, 2^39 is huge,
    # Wait: WHY did W=11 or W=13 above either converge OR not? Wait: let's see its output first!
    # Wait: ALSO what about using a SMALL RIGHT-INFINITE AUTOMATON (or bounded-memory invariant)?
    # Let's see how big variants_results.json's R({1..2k+1}) factor DFA states are!
    vdata = json.loads((OUT / "variants_results.json").read_text())
    print("variants_results.json keys:", list(vdata.keys()))
    for k, val in vdata.items():
        if isinstance(val, dict) and "rr_states" in val:
            print(f"  variant {k}: rr_states={val.get('rr_states')}, min_dfa={val.get('min_dfa_states')}, stab={val.get('stab_len')}")

    return {"Z_sft": z_res, "Z_odd_sft": zodd_sft}


def main():
    b = inspect_boundary()
    c = lean_collapse_discovery()
    (OUT / "part3_results.json").write_text(json.dumps({"boundary": b, "collapse": c}, indent=1))
    print("\nSaved part3_results.json")


if __name__ == "__main__":
    main()
