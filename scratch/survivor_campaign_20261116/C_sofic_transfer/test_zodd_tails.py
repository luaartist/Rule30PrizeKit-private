"""Investigate:
1. Exact finite-horizon collar (cL, cR) for D_inter_1..15 -> L_11(Z_odd).
2. Which of the 14 cycles in Z_odd can appear as tails of Theta f (for unconstrained f,
   for no-00 f, and for {3,5}-gap f).
3. Check Z_even = R({0,2,...,14}) structure too for completeness.
"""
from __future__ import annotations
import json
from collections import deque
from pathlib import Path

from sofic import Fout, trim, minimize, relabel, factor_dfa, min_dfa, count_words
from variants import R
from analyze_zodd import (
    analyze_graph, build_finite_word_pre_dfa, intersect_dfa, min_rotation
)

OUT = Path(__file__).parent


def compute_exact_collar():
    G_odd = R(list(range(1, 16, 2)))
    # 11-factors of Z_odd
    cur = {(s, "") for s in G_odd}
    for _ in range(11):
        cur = {(t, w + str(l)) for s, w in cur for l, t in G_odd[s].items()}
    zodd_11 = {w for _, w in cur}

    # Build D_inter_1..15
    D0 = {0: {0: 1, 1: 0}, 1: {0: 1, 1: 2}, 2: {1: 0}}
    D1, st1 = build_finite_word_pre_dfa(D0, 0)
    D_inter, st_inter = D1, st1
    for m in range(3, 16, 2):
        Dt, stt = build_finite_word_pre_dfa(D_inter, st_inter)
        Dt2, stt2 = build_finite_word_pre_dfa(Dt, stt)
        D_inter, st_inter = intersect_dfa(D1, st1, Dt2, stt2)

    # First check: which states of D_inter lie on infinite right-paths vs dead ends?
    # And which states lie on bi-infinite paths?
    # Note: states that CANNOT extend right by k steps:
    can_ext_R = [set(D_inter)]
    for k in range(1, 100):
        prev = can_ext_R[-1]
        nxt = {s for s in D_inter if any(t in prev for t in D_inter[s].values())}
        can_ext_R.append(nxt)
        if nxt == can_ext_R[-2]:
            R_inf = nxt
            R_stabilize = k - 1
            break
    else:
        R_inf = can_ext_R[-1]
        R_stabilize = None

    # Reachable at step cL:
    reach = [{st_inter}]
    for k in range(1, 120):
        nxt = {D_inter[s][b] for s in reach[-1] for b in D_inter[s]}
        reach.append(nxt)

    # For cL = 0..70, compute min cR (even if > 49) AND check if any bad state is in R_inf!
    collar_rows = []
    first_zero_cL = None
    for cL in range(0, 80):
        frontier = {(s, "") for s in reach[cL]}
        for _ in range(11):
            frontier = {(D_inter[s][b], w + str(b)) for s, w in frontier for b in D_inter[s]}
        bad_states = {s for s, w in frontier if w not in zodd_11}
        if not bad_states:
            collar_rows.append({"cL": cL, "bad_states": 0, "min_cR": 0, "in_R_inf": 0})
            first_zero_cL = cL
            break
        in_Rinf = len(bad_states & R_inf)
        min_cR = None
        if in_Rinf == 0:
            for cR in range(len(can_ext_R)):
                if not (bad_states & can_ext_R[cR]):
                    min_cR = cR
                    break
        collar_rows.append({"cL": cL, "bad_states": len(bad_states), "min_cR": min_cR, "in_R_inf": in_Rinf})

    # Also test: what if we ONLY require right-infinite paths (like Theta f from K_0 onward,
    # where cL >= 0, cR = infinity)?
    # Check for which cL >= 0 there is NO bad_state in R_inf!
    min_cL_for_Rinf = None
    for row in collar_rows:
        if row["in_R_inf"] == 0:
            min_cL_for_Rinf = row["cL"]
            break

    return {
        "D_inter_states": len(D_inter),
        "R_inf_states": len(R_inf),
        "R_stabilize_steps": R_stabilize,
        "min_cL_for_Rinf": min_cL_for_Rinf,
        "first_zero_cL": first_zero_cL,
        "collar_rows": collar_rows,
    }


def recon_from_f_and_check_tail(f_prefix: list[int], target_word: str, phase: int, K1: int, check_len: int):
    """Given prefix f[0..s0-1], extend f uniquely by forcing Theta f[k] == target[k] for k >= K1
    using tri_odd (check) and tri_even (force f[j]).
    Uses packed anti-diagonal or standard recon W_k:
    Wait: since we extend f one bit f[j] at a time, anti-diagonal D_n is O(n) per bit!
    Let's use packed anti-diagonal or simple row-by-row DP:
    Actually, let's verify exactness: a[2s]=1, a[2s+1]=1-f[s]?
    WAIT: in Theta f = lam(alt f), alt f (2s) = 1, alt f (2s+1) = f[s] (NOT 1 - f[s]!).
    Let's double check!
    Rule30ZeroBoundary.lean:628:
      def alt (f : Nat -> Bool) (t : Nat) : Bool := if t % 2 = 0 then true else f (t / 2)
    Yes! Psi R = Theta (fun s => !u R s), so for Theta f itself, a(2s)=1 and a(2s+1)=f(s).
    For survivor, f(s) = 1 - v(s).
    Let's use the exact anti-diagonal recurrence from FACT_SHEET:
      D_n[1] = a(n-1), D_n[k+2] = D_{n-1}[k+1] xor (D_{n-1}[k+1]? wait!)
    Let's check FACT_SHEET line 54 vs recon definition!
    FACT_SHEET: D_n[k] = recon a k (n - k).
    recon a 0 t = 0
    recon a 1 t = a(t)  => D_n[1] = recon a 1 (n-1) = a(n-1)
    recon a (k+2) t = recon a (k+1) (t+1) xor (recon a (k+1) t || recon a k t).
    With t = n - (k+2):
      t + 1 = (n - 1) - (k + 1) => recon a (k+1) (t+1) = D_n[k+1]? NO: n - (k+1) = t + 1!
      So recon a (k+1) (t+1) = D_n[k+1]!
      recon a (k+1) t = recon a (k+1) ((n-1) - (k+1)) = D_{n-1}[k+1]!
      recon a k t = recon a k ((n-2) - k) = D_{n-2}[k]!
    So D_n[k+2] = D_n[k+1] xor (D_{n-1}[k+1] || D_{n-2}[k]).
    And row 0 depth k = recon a k 0 = D_k[k]!!
    Let's double check! For k=1: D_1[1] = a(0) = 1 = Theta f 1.
    For k=2: D_2[1] = a(1) = f(0), D_2[2] = D_2[1] xor (D_1[1] || D_0[0]) = f(0) xor (1 || 0) = 1 - f(0)!
    Check against small_identities (Rule30ZeroBoundary:736): L 2 = !f0, L 3 = f0, L 4 = !f1, L 5 = f0!
    Let's check D_3:
      D_3[1] = a(2) = 1
      D_3[2] = D_3[1] xor (D_2[1] || D_1[0]) = 1 xor (f(0) || 0) = 1 - f(0)
      D_3[3] = D_3[2] xor (D_2[2] || D_1[1]) = (1 - f(0)) xor ((1 - f(0)) || 1) = (1 - f(0)) xor 1 = f(0)!!
    IT MATCHES 100%!
    Even simpler: at n = 2j + 2, D_n[n] = Theta f (2j+2) = f(j) xor (something depending ONLY on a(0..2j) = f(0..j-1))!
    Wait: D_n[1] = a(n-1) = f(j), and D_n[k+2] = D_n[k+1] xor (D_{n-1}[k+1] || D_{n-2}[k]).
    So setting a(2j+1) = 0 gives some value b0 = Theta(f with f(j)=0)(2j+2); then f(j) = b0 ^ target[2j+2]!
    """
    p = len(target_word)
    tgt_bits = [int(c) for c in target_word]

    def target_at(k):
        return tgt_bits[(phase + k) % p]

    # D_{-1} = 0, D_0 = 0
    Dm2 = 0
    Dm1 = 0
    # Compute up to K1 - 1 from f_prefix
    f = list(f_prefix)
    # Wait: to compute Theta f k for k = 1 .. K1 - 1, we need n = 1 .. K1 - 1, i.e. a(0 .. K1 - 2)
    # If K1 is 2*s0 + 1, then K1 - 1 = 2*s0, so we need a(0 .. 2*s0 - 1) => f(0 .. s0 - 1).
    theta_vals = [0]
    n_init = K1 - 1
    for n in range(1, n_init + 1):
        abit = 1 if (n - 1) % 2 == 0 else f[(n - 1) // 2]
        # compute Dn from Dm1, Dm2, abit
        X = ((Dm1 >> 1) | Dm2) & ((1 << (n - 1)) - 1) if n >= 2 else 0
        # prefix xor of X, shifted left by 2, xor with (all 1s if abit else 0)
        # Wait: let's compute Dn[1..n] using prefix xor:
        # Dn[1] = abit; Dn[2] = abit ^ X_1; ... Dn[k] = abit ^ X_1 ^ ... ^ X_{k-1}
        # Let's check: X has bit (k-1) = Dm1[k] | Dm2[k-1] for k=1..n-1?
        # Wait: for k+2 (index k+2, bit k+2): Dn[k+2] = Dn[k+1] ^ (Dm1[k+1] | Dm2[k]).
        # So bit j (for j = 2..n) flips by Dm1[j-1] | Dm2[j-2].
        # In bitboard where bit j holds D[j]:
        # Y = (Dm1 << 1) | (Dm2 << 2) -> bit j of Y (for j >= 2) is Dm1[j-1] | Dm2[j-2]!
        # Let's double check!
        # bit 0 = 0, bit 1 = abit.
        # bit 2: Dm1[1] | Dm2[0] = (Dm1 << 1)[2] | (Dm2 << 2)[2].
        # bit k+2: Dm1[k+1] | Dm2[k] = (Dm1 << 1)[k+2] | (Dm2 << 2)[k+2].
        # YES! And then Dn = prefix_xor( (abit << 1) ^ (Y & ~3) )? Wait: bit 1 of Y is Dm1[0] | Dm2[-1], so mask Y with ~3 (keep bits 2..n)!
        Y = ((Dm1 << 1) | (Dm2 << 2)) & (((1 << (n + 1)) - 1) & ~3)
        Z = (abit << 1) ^ Y
        # prefix xor towards MSB!
        Dn = Z
        shift = 1
        while shift <= n:
            Dn ^= (Dn << shift)
            shift <<= 1
        Dn &= ((1 << (n + 1)) - 1) & ~1
        theta_vals.append((Dn >> n) & 1)
        Dm2, Dm1 = Dm1, Dn

    # Now extend from n = n_init + 1 up to K1 + check_len - 1
    for n in range(n_init + 1, K1 + check_len):
        t_idx = n - 1
        if t_idx % 2 == 0:
            # odd depth n = 2j + 1: abit = 1 is fixed! Must match target_at(n)!
            abit = 1
            Y = ((Dm1 << 1) | (Dm2 << 2)) & (((1 << (n + 1)) - 1) & ~3)
            Z = (abit << 1) ^ Y
            Dn = Z
            shift = 1
            while shift <= n:
                Dn ^= (Dn << shift)
                shift <<= 1
            Dn &= ((1 << (n + 1)) - 1) & ~1
            val = (Dn >> n) & 1
            if val != target_at(n):
                return False, f, theta_vals, n
            theta_vals.append(val)
            Dm2, Dm1 = Dm1, Dn
        else:
            # even depth n = 2j + 2: try abit = 0, then flip abit to match target_at(n)!
            Y = ((Dm1 << 1) | (Dm2 << 2)) & (((1 << (n + 1)) - 1) & ~3)
            Dn0 = Y
            shift = 1
            while shift <= n:
                Dn0 ^= (Dn0 << shift)
                shift <<= 1
            Dn0 &= ((1 << (n + 1)) - 1) & ~1
            val0 = (Dn0 >> n) & 1
            abit = val0 ^ target_at(n)
            f.append(abit)
            if abit == 0:
                Dn = Dn0
            else:
                # flipping abit flips all bits 1..n of Dn0!
                Dn = Dn0 ^ (((1 << (n + 1)) - 1) & ~1)
            assert ((Dn >> n) & 1) == target_at(n)
            theta_vals.append(target_at(n))
            Dm2, Dm1 = Dm1, Dn
    return True, f, theta_vals, None


def verify_bitboard_against_sofic():
    """Sanity check bitboard Theta against sofic.ground_truth / explicit recon."""
    def recon_explicit(f, kmax):
        a = [1 if t % 2 == 0 else f[t // 2] for t in range(kmax + 2)]
        # recon[k][t]
        R0 = [0] * (kmax + 2)
        R1 = a[:]
        res = [0, R1[0]]
        Rp, Rc = R0, R1
        for k in range(2, kmax + 1):
            Rn = [Rc[t + 1] ^ (Rc[t] | Rp[t]) for t in range(len(Rc) - 1)]
            res.append(Rn[0])
            Rp, Rc = Rc, Rn
        return res

    import random
    rng = random.Random(123)
    for _ in range(5):
        f = [rng.randint(0, 1) for _ in range(20)]
        th = recon_explicit(f, 38)
        # run our step-by-step bitboard with K1 = 39 (so all f used!)
        ok, fout, th2, fail = recon_from_f_and_check_tail(f, "0", 0, 39, 0)
        assert ok and th == th2, (th, th2)
    print("Bitboard Theta vs explicit recon: 5/5 exact matches up to depth 38!")


def check_all_cycles_realizability(max_s0: int = 8):
    """For each of the 14 cycles C in Z_odd, search all prefixes f[0..s0-1] (s0 = 0..max_s0)
    and all phases phi in 0..p-1 to see if Theta f can match C^inf from K1 = 2*s0 + 1 onward!
    Wait: can we search WITHOUT fixing s0?
    Use DFS on f[0], f[1], ...: Wait: at depth 2s0+1 we start matching C^inf.
    What if we test s0 = 0, 1, ..., max_s0 (up to s0=10 -> 1024 prefixes each, check_len=200)?
    """
    cycles = [
        "0", "1", "001", "0001", "0011", "00001", "00101", "00111",
        "000101", "0000001", "0001001", "0010011", "0011111", "00010001010011"
    ]
    summary = {}
    for cyc in cycles:
        p = len(cyc)
        hits = []
        for s0 in range(0, max_s0 + 1):
            K1 = 2 * s0 + 1
            for bits_int in range(1 << s0):
                f_pre = [(bits_int >> i) & 1 for i in range(s0)]
                for phase in range(p):
                    ok, f_full, th, fail_n = recon_from_f_and_check_tail(f_pre, cyc, phase, K1, 200)
                    if ok:
                        # Check if f_full is eventually periodic!
                        tail_f = f_full[s0:]
                        per_found = None
                        for per in range(1, 50):
                            if all(tail_f[i] == tail_f[i + per] for i in range(len(tail_f) - per - 20)):
                                # check tail from offset 20
                                if all(tail_f[i] == tail_f[i + per] for i in range(20, len(tail_f) - per)):
                                    per_found = per
                                    break
                        hits.append({
                            "s0": s0, "K1": K1, "phase": phase,
                            "f_prefix": "".join(map(str, f_pre)),
                            "f_tail_first40": "".join(map(str, tail_f[:40])),
                            "f_tail_period": per_found,
                            "f_full_first60": "".join(map(str, f_full[:60])),
                        })
        summary[cyc] = {
            "num_hits_s0_le_max": len(hits),
            "sample_hits": hits[:10],
            "min_s0": min((h["s0"] for h in hits), default=None),
        }
        print(f"Cycle ({cyc})^\infty: hits(s0<={max_s0}) = {len(hits)}, min_s0={summary[cyc]['min_s0']}")
        for h in hits[:3]:
            print("  ", h)
    return summary


def main():
    verify_bitboard_against_sofic()
    print("\n=== COLLAR ANALYSIS FOR D_inter_1..15 -> L_11(Z_odd) ===")
    collar = compute_exact_collar()
    print(json.dumps({k: v for k, v in collar.items() if k != "collar_rows"}, indent=1))
    print("Collar rows (first 10 and last 15):")
    for r in collar["collar_rows"][:10]:
        print(" ", r)
    if len(collar["collar_rows"]) > 10:
        print("  ...")
        for r in collar["collar_rows"][-15:]:
            print(" ", r)

    print("\n=== CYCLE TAIL REALIZABILITY BY Theta f (s0 <= 9) ===")
    real = check_all_cycles_realizability(max_s0=9)

    # Also print Z_even cycles from zodd_analysis.json
    za = json.loads((OUT / "zodd_analysis.json").read_text())
    print("\n=== Z_even = R({0,2,...,14}) SUMMARY ===")
    print("rr_states:", za["Z_even"]["rr_states"], "num_sccs:", za["Z_even"]["num_sccs"],
          "stab_len:", za["Z_even"]["stabilized_word_length"], "stab_count:", za["Z_even"]["stabilized_word_count"])
    print("Z_even cycles:", [(c["size"], c["min_rotation"]) for c in za["Z_even"]["cyclic_sccs"]])
    print("Z_even connecting_word_count:", za["Z_even"]["connecting_word_count"])

    (OUT / "zodd_tails_results.json").write_text(json.dumps({
        "collar": collar,
        "cycle_realizability_s0_le_9": real,
    }, indent=1))


if __name__ == "__main__":
    main()
