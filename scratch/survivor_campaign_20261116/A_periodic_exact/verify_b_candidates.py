"""Independently verify all 6 exact 010-avoiding drivers C1..C6 from B_adversarial_game/candidates_for_A.json
via:
  (1) Direct anti-diagonal recurrence (D_n[k] = recon a k (n-k)) up to K = 1500
  (2) Column cascade / exact packed recon
  (3) Actual survivor prefix u_empty[0..b] + periodic tails [2] and [4] (for C3, C4, C5, C6)
Also tests the g35_beam_longest_subwords_not_avoiding word as a periodic tail.
"""
import ctypes
import json
from pathlib import Path
from verify_candidate_112 import antidiag_row1, c_tail
from tails_exact import U

HERE = Path(__file__).resolve().parent


def build_ep_driver(prefix_v, tail_v):
    lp = len(prefix_v)
    lt = len(tail_v)
    def v(s):
        return prefix_v[s] if s < lp else tail_v[(s - lp) % lt]
    def d(t):
        return 1 if t % 2 == 0 else 1 - v(t // 2)
    return v, d


def direct_packed_row1(d_fn, K_max):
    T = K_max + 4
    a = 0
    for t in range(T):
        a |= d_fn(t) << t
    Wp, Wc = 0, a
    r = [0, (a >> 1) & 1]
    for _ in range(2, K_max + 1):
        Wp, Wc = Wc, (Wc >> 1) ^ (Wc | Wp)
        r.append((Wc >> 1) & 1)
    return r


def main():
    b_data = json.loads((HERE.parent / "B_adversarial_game" / "candidates_for_A.json").read_text(encoding="utf-8"))
    K_check = 1500
    verified = []
    for c in b_data["exact_010_avoiding_drivers"]:
        cid = c["id"]
        v_fn, d_fn = build_ep_driver(c["prefix_v"], c["periodic_tail_v"])
        r_anti = antidiag_row1(d_fn, K_check)
        r_pack = direct_packed_row1(d_fn, K_check)
        mism = sum(1 for k in range(K_check + 1) if r_anti[k] != r_pack[k])
        occ = [k for k in range(K_check - 3) if (r_anti[k + 1], r_anti[k + 2], r_anti[k + 3]) == (0, 1, 0)]
        # Verify claimed periodic tail in row1 from k0 onward
        k0 = c["k0"]
        pat = [int(ch) for ch in c["row1_cycle_pattern"]]
        L_r = len(pat)
        pat_mism = sum(1 for k in range(k0, K_check + 1) if r_anti[k] != pat[(k - k0) % L_r])
        # Verify gap sequence from first_black_s
        blacks = [s for s in range(200) if v_fn(s) == 1]
        gaps = sorted({blacks[i + 1] - blacks[i] for i in range(len(blacks) - 1)})
        rec = {
            "id": cid,
            "K_check": K_check,
            "antidiag_vs_packed_mismatches": mism,
            "pattern_mismatches_from_k0": pat_mism,
            "all_010_K_up_to_1500": occ,
            "max_010_K": max(occ) if occ else None,
            "K_avoid_from_verified": (max(occ) + 1) if occ else 0,
            "first_black_s": blacks[0],
            "gaps_observed": gaps,
            "satisfies_35_gap_law": set(gaps).issubset({3, 5}),
        }
        verified.append(rec)
        assert mism == 0 and pat_mism == 0
        print(f"VERIFIED {cid}: mism={mism} pat_mism={pat_mism} occ={occ} K_avoid_from={rec['K_avoid_from_verified']} gaps={gaps}")

    # Test actual survivor prefix u_empty[0..b] + periodic tails [2] and [4] (and [3,4], [4,5])
    blacks_u = [i for i, ch in enumerate(U) if ch == '1' and i >= 146]
    bsel = [blacks_u[0], blacks_u[1], blacks_u[2]] + [min(blacks_u, key=lambda x: abs(x - y)) for y in (300, 1000, 3001)]
    tail_checks = []
    for tw in [(2,), (4,), (3, 4), (4, 3), (4, 5), (5, 4)]:
        for bv in bsel:
            cres = c_tail(bv, tw)
            tail_checks.append({
                "b": bv, "tail_word": list(tw),
                "row1_preperiod": cres["row1_preperiod"],
                "row1_period": cres["row1_period"],
                "row1_010_per_period": cres["row1_010_per_period"],
                "3A": bool(cres["row1_010_per_period"]),
            })
        p_set = {x["row1_period"] for x in tail_checks[-len(bsel):]}
        a3 = all(x["3A"] for x in tail_checks[-len(bsel):])
        print(f"Actual prefix + tail {list(tw)}: periods={sorted(p_set)}, all_3A={a3}")

    # Also test every g35_beam_longest_subwords_not_avoiding word periodically & with U[0..146] prefix
    beam_checks = []
    u_pref = [int(ch) for ch in U[:147]]
    for idx, rec in enumerate(b_data.get("g35_beam_longest_subwords_not_avoiding", [])):
        w = rec["record_gap_word_tail"]
        v_bits = []
        for g in w:
            v_bits.extend([0] * (g - 1) + [1])
        L = len(v_bits)
        P = 2 * L
        mask = (1 << P) - 1
        d = 0
        for t in range(P):
            bit = 1 if (t % 2 == 0) else (1 - v_bits[(t // 2) % L])
            d |= bit << t
        top = P - 1
        a, b = 0, d
        K_max = 100_000
        r = [0, (b >> 1) & 1]
        occ = []
        for k in range(2, K_max + 1):
            c = ((b >> 1) | ((b & 1) << top)) ^ (b | a)
            a, b = b, c & mask
            r.append((b >> 1) & 1)
            if k >= 3 and r[k - 2] == 0 and r[k - 1] == 1 and r[k] == 0:
                occ.append(k - 3)
        K_ep = 30_000
        T = K_ep + 4
        d_ep = 0
        for t in range(T):
            bit = 1 if (t % 2 == 0) else (1 - (u_pref[t // 2] if (t // 2) < len(u_pref) else v_bits[((t // 2) - len(u_pref)) % L]))
            d_ep |= bit << t
        wp, wc = 0, d_ep
        rep = [0, (wc >> 1) & 1]
        occ_ep = []
        for k in range(2, K_ep + 1):
            wp, wc = wc, (wc >> 1) ^ (wc | wp)
            rep.append((wc >> 1) & 1)
            if k >= 3 and rep[k - 2] == 0 and rep[k - 1] == 1 and rep[k] == 0:
                occ_ep.append(k - 3)
        brec = {
            "idx": idx,
            "record_run_claimed": rec.get("record_run"),
            "word_len_gaps": len(w),
            "L": L,
            "P": P,
            "periodic_K_max": K_max,
            "periodic_010_count": len(occ),
            "periodic_first_010_K": occ[0] if occ else None,
            "periodic_max_gap_between_010": max((occ[i + 1] - occ[i] for i in range(len(occ) - 1)), default=None),
            "u147_prefix_K_max": K_ep,
            "u147_prefix_010_count": len(occ_ep),
            "u147_prefix_first_010_K": occ_ep[0] if occ_ep else None,
            "u147_prefix_max_gap_between_010": max((occ_ep[i + 1] - occ_ep[i] for i in range(len(occ_ep) - 1)), default=None),
        }
        beam_checks.append(brec)
        print(f"BEAM[{idx}] L={L} P={P} per_010={brec['periodic_010_count']} (first={brec['periodic_first_010_K']}) u147_010={brec['u147_prefix_010_count']} (first={brec['u147_prefix_first_010_K']})")

    out = {"verified_C1_to_C6_and_shifts": verified, "actual_prefix_relaxed_tails": tail_checks, "beam_subwords": beam_checks}
    (HERE / "b_candidates_verified.json").write_text(json.dumps(out, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
