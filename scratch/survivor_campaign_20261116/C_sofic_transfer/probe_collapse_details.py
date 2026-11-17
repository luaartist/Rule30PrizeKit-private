"""Check min_dfa sizes of D_inter_1..m, R({1..m}) sizes, and deeper W=15/17 SFT collapse."""
from __future__ import annotations
import json
import time
from collections import deque
from pathlib import Path

from sofic import BAD5, trim, minimize, canon, factor_dfa, min_dfa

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


def main():
    t0 = time.time()
    # 1. Run SFT collapse for W=15, 17 with max_iter=35!
    print("=== 1. SFT collapse W=15, 17 with max_iter=35 ===")
    zodd_11 = zodd_words(11)
    for W in [13, 15, 17]:
        t1 = time.time()
        allowed = set()
        for w in range(1 << W):
            if all(((w >> sh) & 31) not in BAD5_INT for sh in range(W - 4)):
                allowed.add(w)
        hist = [len(allowed)]
        mWm1 = (1 << (W - 1)) - 1
        for it in range(35):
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
            allowed = nxt
            hist.append(len(allowed))
            if hist[-1] == hist[-2]:
                break
        sub11 = {(w >> sh) & 2047 for w in allowed for sh in range(W - 10)}
        zw = zodd_words(W)
        print(f"  W={W}: iters={len(hist)-1}, hist={hist}, exact_W={allowed == zw}, sub11={len(sub11)} ({time.time()-t1:.2f}s)")

    # 2. Check variants_results.json (list!) to print R({1..m}) sizes, AND check min_dfa of D_inter_1..m!
    print("\n=== 2. variants_results.json summary ===")
    vdata = json.loads((OUT / "variants_results.json").read_text())
    for item in vdata:
        print(" ", item.get("name"), "S=", item.get("S"), "rr=", item.get("rr_states"),
              "min_dfa=", item.get("min_dfa_states"), "stab_len=", item.get("stab_len"), "stab_cnt=", item.get("stab_count"))

    # 3. Build D_inter_1..m and minimize each!
    from analyze_zodd import build_finite_word_pre_dfa, intersect_dfa
    D0 = {0: {0: 1, 1: 0}, 1: {0: 1, 1: 2}, 2: {1: 0}}
    D1, st1 = build_finite_word_pre_dfa(D0, 0)
    D_inter, st_inter = D1, st1
    Dm, stm = min_dfa(D_inter, st_inter)
    print(f"\n=== 3. D_inter_1..m sizes (raw vs min_dfa) ===")
    print(f"  m=1: raw={len(D_inter)}, min={len(Dm)}")
    for m in range(3, 17, 2):
        Dt, stt = build_finite_word_pre_dfa(D_inter, st_inter)
        Dt2, stt2 = build_finite_word_pre_dfa(Dt, stt)
        D_inter, st_inter = intersect_dfa(D1, st1, Dt2, stt2)
        Dm, stm = min_dfa(D_inter, st_inter)
        print(f"  m={m:2d}: raw={len(D_inter):4d}, min={len(Dm):4d}", flush=True)

    # 4. Also check Z_odd factor_dfa and min_dfa and forbidden words of Z_odd!
    # Wait: how many minimal forbidden words does Z_odd have? (Since Z_odd is SFT of order <= 12!)
    print("\n=== 4. Minimal forbidden words of Z_odd ===")
    z_all = {0: set([0, 1])}
    # Check lengths 1..12: forbidden words that don't contain any shorter forbidden word
    forb = []
    for L in range(1, 14):
        zw = zodd_words(L)
        new_forb = []
        for w in range(1 << L):
            if w in zw:
                continue
            # check if w contains any shorter forbidden word
            has_shorter = False
            for lf, fset in forb:
                mask = (1 << lf) - 1
                for sh in range(L - lf + 1):
                    if ((w >> sh) & mask) in fset:
                        has_shorter = True
                        break
                if has_shorter:
                    break
            if not has_shorter:
                new_forb.append(w)
        if new_forb:
            forb.append((L, set(new_forb)))
            print(f"  len {L:2d}: {len(new_forb)} new minimal forbidden words (e.g. {[format(x, f'0{L}b') for x in new_forb[:6]]})")
        else:
            print(f"  len {L:2d}: 0 new minimal forbidden words")
    print(f"Total elapsed: {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
