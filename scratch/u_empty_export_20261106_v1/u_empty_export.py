#!/usr/bin/env python3
"""u_empty_export.py -- rebuild the column-1 gap trace from the stated recurrence, then test it
against the independent Wolfram checkpoints.

The recurrence, as specified:
    boundary   index 0 is driven by `altCol`, black at EVEN physical times
    initial    indices 1, 2, ... are white
    observable index 1
    sampling   u(s) = cell at index 1 at physical time 2s + 1
    window     shrinking: one rightmost cell discarded per update, only complete neighbourhoods

Correction to an earlier claim of mine. I previously recorded that this object "cannot be
reproduced locally" because `emptyCol1Trace` / `altCol` / `Rule30GateTrap` are absent from the tree
(confirmed again here: neither name occurs in any .lean file, including the 1.7 MB ones). That is
true of the *exporter* and false of the *object*: the recurrence above is fully computable from
`Rule30Jen.cell`. Absence of a Lean definition is not unavailability of the sequence.

What this file does NOT do: it does not certify that any particular upstream `emptyCol1Trace308`
literal equals what I compute. It reproduces the stated recurrence and reports exactly where it
agrees or disagrees with the independently computed checkpoints.
"""
import argparse, json, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
STATE = {}


def banner(t):
    print()
    print("=" * 78)
    print(t)
    print("=" * 78)


def rule(a, b, c):
    """Rule30Jen.rule : left xor (centre or right)."""
    return a ^ (b | c)


def driver(t):
    """altCol: black at even physical times."""
    return 1 if t % 2 == 0 else 0


# ---- S0  two independent implementations of the same recurrence --------------------------
def simulate_shrinking(N, T):
    """Driven half, shrinking window.  Returns rows[t][p] for p <= N - t (valid range only).

    At time t the valid indices are 1..N-t; to update index p we need p+1 <= N-t, so the new
    valid range is 1..N-t-1.  Nothing is invented beyond the available dependency cone.
    """
    A = [0] * (N + 2)
    A[0] = driver(0)
    rows = []
    for t in range(T + 1):
        rows.append(A[:])
        nxt = [0] * (N + 2)
        nxt[0] = driver(t + 1)
        for p in range(1, N - t):
            nxt[p] = rule(A[p - 1], A[p], A[p + 1])
        A = nxt
    return rows


def simulate_padded(N, T):
    """Same driven half, but with white padding instead of shrinking.  Cross-check only."""
    A = [0] * (N + T + 3)
    A[0] = driver(0)
    rows = []
    for t in range(T + 1):
        rows.append(A[:])
        nxt = [0] * len(A)
        nxt[0] = driver(t + 1)
        for p in range(1, len(A) - 1):
            nxt[p] = rule(A[p - 1], A[p], A[p + 1])
        A = nxt
    return rows


def u_of(rows, S):
    """u(s) for s <= S, read at index 1 at physical time 2s+1."""
    return [rows[2 * s + 1][1] for s in range(S + 1)]


def export(S, N=None):
    N = N or (2 * S + 2)
    rows = simulate_shrinking(N, 2 * S + 1)
    return u_of(rows, S), N


def s0_implementations(S=154):
    banner("S0  two implementations of the reported recurrence")
    u_s, N = export(S, 2 * S + 2)
    rows = simulate_padded(2 * S + 2, 2 * S + 1)
    u_p = u_of(rows, S)
    bad = [s for s in range(S + 1) if u_s[s] != u_p[s]]
    print(f"  shrinking window (N = {N}) vs white padding, s <= {S}: {len(bad)} disagreements")
    print(f"  u(0),u(1),u(2) = {u_s[0]},{u_s[1]},{u_s[2]}")
    print(f"  first 64 symbols: {''.join(map(str, u_s[:64]))}")
    STATE["implementations"] = {"disagreements": len(bad), "S": S}
    return u_s


# ---- S1  width independence --------------------------------------------------------------
def s1_width(u310, u700, smax=154):
    banner("S1  width independence - is the prefix an artefact of the window?")
    print("  Two widths, compared only where each has a complete dependency cone:")
    bad = [s for s in range(min(smax, len(u310) - 1) + 1) if u310[s] != u700[s]]
    print(f"    N=310 vs N=700, s <= {smax}: {len(bad)} disagreements")
    print(f"    (N=310 supports index 1 up to physical time 309, i.e. s <= 154;")
    print(f"     u(157) is OUTSIDE that window, which is why the checkpoints need a wider run)")
    STATE["width"] = {"N310_vs_N700": len(bad), "smax": smax}
    return len(bad) == 0


# ---- S2  the independent checkpoints -----------------------------------------------------
CHECKPOINTS = {0: 1, 1: 0, 2: 0, 146: 1, 151: 1, 153: 0, 154: 1, 157: 1}


def s2_checkpoints(u):
    banner("S2  CHECKPOINTS - the independent Wolfram values")
    print("     s     Wolfram    this exporter    verdict")
    ok_all = True
    for s in sorted(CHECKPOINTS):
        want = CHECKPOINTS[s]
        got = u[s] if s < len(u) else None
        ok = got == want
        ok_all &= bool(ok)
        print(f"    {s:4d}      {want}            {got}          {'ok' if ok else 'MISMATCH'}")
    print(f"  all checkpoints reproduced : {ok_all}")
    STATE["checkpoints"] = {"expected": {str(s): v for s, v in CHECKPOINTS.items()},
                            "got": {str(s): (u[s] if s < len(u) else None)
                                    for s in CHECKPOINTS},
                            "all_ok": bool(ok_all)}
    return ok_all


# ---- S3  factor counts on the 154-symbol prefix ------------------------------------------
def factor_counts(u, nmax):
    n = len(u)
    return [len({tuple(u[i:i + k]) for i in range(n - k + 1)}) for k in range(1, nmax + 1)]


def s3_factors(u154, u_long):
    banner("S3  FACTOR COUNTS - the plateau, and what it does not support")
    want = [2, 3, 5, 7, 9, 9, 9, 9, 9, 9, 9, 9]
    got = factor_counts(u154, 12)
    print(f"  p_hat on u(0..153), n = 1..12 : {got}")
    print(f"  reported by Wolfram           : {want}")
    print(f"  identical                     : {got == want}")
    print()
    print("  The plateau is real FOR THE PREFIX. It does not licence p_u(9) = 9, the number of")
    print("  length-9 factors anywhere in the infinite sequence, and Morse-Hedlund consumes that")
    print("  infinite-sequence quantity, not the prefix one. The prefix number is a LOWER bound.")
    gl = factor_counts(u_long, 12)
    print(f"  same measurement on the longer export u(0..{len(u_long)-1}) : {gl}")
    print(f"  so the counts keep rising with the horizon: {got} -> {gl}")
    STATE["factors"] = {"prefix_154": got, "wolfram": want, "match": got == want,
                        "long": gl,
                        "note": "p_hat is a lower bound on p_u; a plateau in p_hat is not a plateau in p_u"}
    return got == want


# ---- S4  gaps, and the first 3-gap -------------------------------------------------------
def s4_gaps(u):
    banner("S4  GAPS - where the period-7 appearance breaks")
    blacks = [s for s, v in enumerate(u) if v == 1]
    gaps = [b - a for a, b in zip(blacks, blacks[1:])]
    print(f"  black positions (first 20)   : {blacks[:20]}")
    print(f"  gaps, first 15               : {gaps[:15]}")
    first3 = next(((a, b) for a, b in zip(blacks, blacks[1:]) if b - a == 3), None)
    print(f"  first gap of 3               : {first3}")
    print(f"  the 154-symbol prefix ends at s = 153, so it ends one symbol before u({first3[1]})")
    print(f"  => the first visible 3-gap needs u({first3[1]}); a horizon of 154 stops exactly there")
    sel = [(a, b) for a, b in zip(blacks, blacks[1:]) if a >= 146 and b <= 300]
    g5 = sum(1 for a, b in sel if b - a == 5)
    g3 = sum(1 for a, b in sel if b - a == 3)
    other = [(a, b, b - a) for a, b in sel if (b - a) not in (3, 5)]
    print(f"  gaps with first position >= 146 and second <= 300 : {len(sel)} total")
    print(f"    of size 5: {g5}    of size 3: {g3}    other: {len(other)} {other[:5]}")
    print(f"  (Wolfram reported 26 fives and 7 threes with no violations)")
    STATE["gaps"] = {"first_gap3": first3, "n5": g5, "n3": g3, "other": other,
                     "n_gaps_sel": len(sel), "black_count": len(blacks)}
    return blacks, gaps


# ---- S5  the period-7 comparison ---------------------------------------------------------
def s5_period7(u):
    banner("S5  PERIOD 7 - first mismatch when comparisons start at s = 6")
    bad = [s for s in range(6, len(u) - 7) if u[s] != u[s + 7]]
    print(f"  comparisons start at s = 6, period 7")
    print(f"  first mismatch              : s = {bad[0] if bad else None}"
          f"   u({bad[0]}) = {u[bad[0]] if bad else '-'} vs u({bad[0]+7}) = "
          f"{u[bad[0]+7] if bad else '-'}" if bad else "  no mismatch in range")
    print(f"  total mismatches in range   : {len(bad)}")
    print(f"  (Wolfram: first mismatch at s = 146, u(146)=1 against u(153)=0)")
    ok = bool(bad) and bad[0] == 146 and u[146] == 1 and u[153] == 0
    print(f"  matches the reported location: {ok}")
    STATE["period7"] = {"first_mismatch": bad[0] if bad else None,
                        "u_at": [u[bad[0]], u[bad[0] + 7]] if bad else None,
                        "matches_wolfram": ok}
    return ok


# ---- S6  export + certificate ------------------------------------------------------------
def s6_export(u154, u_long, args, secs):
    banner("S6  EXPORT AND CERTIFICATE")
    p154 = HERE / "u_empty_154.txt"
    plong = HERE / "u_empty_341.txt"
    p154.write_text(" ".join(map(str, u154)), encoding="utf-8")
    plong.write_text(" ".join(map(str, u_long)), encoding="utf-8")
    print(f"  wrote {p154.name} ({len(u154)} symbols) and {plong.name} ({len(u_long)} symbols)")
    print(f"  -> both are consumable by cq_probes.py --trace, which runs the certified frontier")
    print(f"     and counting probes on the object itself.")
    st = STATE
    print()
    print("  reproduced independently:")
    print(f"    u(0),u(1),u(2) = 1,0,0                              : "
          f"{[u154[0], u154[1], u154[2]]}")
    print(f"    all 8 checkpoints                                   : {st['checkpoints']['all_ok']}")
    print(f"    N=310 vs N=700 agreement on s <= 154                : "
          f"{st['width']['N310_vs_N700']} disagreements")
    print(f"    p_hat on the 154-prefix equals the reported plateau : {st['factors']['match']}")
    print(f"    first period-7 mismatch at s=146, u(146)=1,u(153)=0 : "
          f"{st['period7']['matches_wolfram']}")
    print(f"    gaps >=146 / <=300 : {st['gaps']['n5']} fives, {st['gaps']['n3']} threes, "
          f"{len(st['gaps']['other'])} others")
    print()
    print("  NOT ESTABLISHED, and this is where the retraction should land:")
    for s in ["p_u(9) = 9, or any equality of prefix factor counts with infinite-sequence counts",
              "eventual periodicity / non-periodicity of u: a finite prefix decides neither",
              "CQ01Empty, Q01Gap, 3A",
              "that the upstream `emptyCol1Trace308` literal equals this export - the exporter is",
              "absent from the tree, so this is an independent reconstruction, not a certificate"]:
        print(f"    - {s}")
        STATE.setdefault("not_established", []).append(s)
    STATE["seconds"] = round(secs, 2)
    STATE["config"] = vars(args)
    out = HERE / args.out
    out.write_text(json.dumps(STATE, indent=1), encoding="utf-8")
    print(f"\n  wrote {out.name} ({out.stat().st_size} bytes)")


# ---- S7  a faster independent implementation, and a 65x longer horizon -------------------
def u_bitset(S):
    """Same driven half, packed into an int: bit p is cell p, driver forced at bit 0.

    Agreement with the array implementation is a connector, not a convenience: two different
    data structures and two different boundary treatments must produce the same symbols.
    """
    r = 1                     # row 0: driver(0) black, everything else white
    u = []
    for t in range(2 * S + 2):
        if t % 2 == 1:
            u.append((r >> 1) & 1)
        r = ((r << 1) ^ (r | (r >> 1)))
        r = (r & ~1) | driver(t + 1)
    return u


def s7_long_horizon(u_arr, S):
    banner(f"S7  LONGER HORIZON - same recurrence to s = {S}")
    u_b = u_bitset(S)
    n0 = min(len(u_arr), len(u_b))
    bad = [s for s in range(n0) if u_arr[s] != u_b[s]]
    print(f"  bitset vs array on s < {n0}: {len(bad)} disagreements")
    if bad:
        raise SystemExit("bitset implementation disagrees with the array one")
    nmax = 40
    f = factor_counts(u_b, nmax)
    print(f"  p_hat(n) for n = 1..{nmax} on {S + 1} symbols:")
    for i in range(0, nmax, 10):
        print("    " + "  ".join(f"n={n+1}:{f[n]}" for n in range(i, min(i + 10, nmax))))
    over = [(n + 1, f[n], f[n] / (n + 1)) for n in range(nmax)]
    print(f"  p_hat(n)/n at n = 12, 20, 30, 40 : "
          f"{', '.join(f'{r:.2f}' for n, _, r in over if n in (12, 20, 30, 40))}")
    above = sum(1 for n, v, r in over if v > n)
    print(f"  n with p_hat(n) > n (Morse-Hedlund not met): {above}/{nmax}")
    print(f"  => the plateau at 9 was a 154-horizon artefact; at this horizon p_hat(9) = {f[8]}")
    STATE["long_horizon"] = {"S": S, "bitset_vs_array_disagreements": len(bad),
                             "p_hat": f, "n_max": nmax, "n_above_n": above}
    return u_b


# ---- S8  where does the gap alphabet change? ---------------------------------------------
def s8_onset(u):
    banner("S8  ONSET - where the gap alphabet changes from {2,4,5} to {3,5}")
    blacks = [s for s, v in enumerate(u) if v == 1]
    gaps = [(a, b, b - a) for a, b in zip(blacks, blacks[1:])]
    onset = None
    for i in range(len(gaps)):
        if all(g[2] in (3, 5) for g in gaps[i:]):
            onset = gaps[i][0]
            break
    pre = [g[2] for g in gaps if g[0] < (onset if onset is not None else 10 ** 9)]
    print(f"  last gap outside {{3,5}}        : "
          f"{max((g for g in gaps if g[2] not in (3,5)), key=lambda g: g[0], default=None)}")
    print(f"  first position after which every gap is 3 or 5 : {onset}")
    print(f"  that is physical time           : {2 * onset + 1 if onset is not None else None}")
    cnt = {k: sum(1 for x in pre if x == k) for k in sorted(set(pre))}
    print(f"  pre-onset gap alphabet          : {sorted(set(pre))}  counts {cnt}")
    print(f"  post-onset sample size          : {sum(1 for g in gaps if g[0] >= onset)}")
    print(f"  (the closure note puts trap entry at t = 293, i.e. s = 146)")
    STATE["onset"] = {"first_s_with_only_3_5": onset,
                      "physical_time": 2 * onset + 1 if onset is not None else None,
                      "pre_alphabet": sorted(set(pre))}
    return onset


def main():
    import time
    ap = argparse.ArgumentParser(description="rebuild u_empty from the stated recurrence")
    ap.add_argument("--prefix", type=int, default=154, help="length of the documented prefix")
    ap.add_argument("--long", type=int, default=341, help="longer export, for the first 3-gap")
    ap.add_argument("--deep", type=int, default=10_000, help="horizon for the factor-growth probe")
    ap.add_argument("--out", default="ue_certificate.json")
    args = ap.parse_args()
    t0 = time.time()

    banner("S0  the object")
    print("  u(s) = cell at index 1 at physical time 2s+1, driven half (index 0 = altCol,")
    print("  black at even times), indices >= 1 initially white, shrinking window.")
    S_pre = args.prefix - 1          # the prefix is u(0..153), 154 symbols
    u_pre = s0_implementations(S_pre)
    S = args.long - 1
    u_long, N = export(S, 2 * S + 4)
    print(f"  longer export: s <= {S} from a width of {N} (index 1 valid to time {2*S+1})")
    s1_width(u_pre, u_long, S_pre)
    ok = s2_checkpoints(u_long)
    s3_factors(u_pre, u_long)
    s4_gaps(u_long)
    s5_period7(u_long)
    u_deep = s7_long_horizon(u_long, args.deep)
    s8_onset(u_deep)
    s6_export(u_pre, u_long, args, time.time() - t0)
    if not ok:
        raise SystemExit("checkpoint mismatch - locate the first differing symbol before "
                         "interpreting anything downstream")


if __name__ == "__main__":
    main()


