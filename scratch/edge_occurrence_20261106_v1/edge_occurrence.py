#!/usr/bin/env python3
"""edge_occurrence.py -- from the local four-cell identity to an unbounded occurrence theorem.

THE IDENTITY (verified exhaustively in oracle.py, 0 mismatches over 801 rows):
    Y_t := 1{c_t = 0, c_{t+1} = 1, c_{t+2} = 0}  <=>  (x_t(-2), x_t(-1), x_t(0), x_t(+1)) in {0100, 1001}
so the event is a predicate on a four-cell window of the CURRENT row.  A statement that it returns
infinitely often is therefore a statement about rows, not about forecasting.

THE ROUTE.  Rule30Jen already proves the left edge is rigid:
    cell_eq_false_of_lt : p < -(t : Int) -> cell t p = false
    cell_left_edge      : cell t (-(t : Int)) = true
Anchor the frame at the edge:  D_t(d) := cell t (d - t)  for d >= 0, and 0 for d < 0.  Then
    cell (t+1) p = rule (cell t (p-1)) (cell t p) (cell t (p+1))   with p = d - (t+1)
gives the autonomous recursion
    D_{t+1}(d) = rule (D_t(d-2)) (D_t(d-1)) (D_t(d)),
with no t on the right-hand side.  The edge window s_t := (D_t(0), ..., D_t(D)) is therefore a
deterministic orbit in the finite set {0,1}^(D+1), so it is eventually periodic in t (pigeonhole;
the same finite-state step as `Rule30Jen.pigeonhole` / `between_periodic`).

COROLLARY.  For a word W of length L and a fixed offset d, the predicate
"row t has W at offsets d..d+L-1" is eventually periodic in t.  If it holds at any t past the
preperiod, it holds infinitely often.  That is an unbounded occurrence theorem for the pattern,
derived from the local identity.

WHAT IT DOES NOT GIVE.  d must be FIXED.  The centre column is at offset d = t, which grows with t,
so no fixed-D argument reaches it.  The theorem gives infinitely many rows containing the word; it
does not give infinitely many t with Y_t = 1.  That second statement is a density claim about the
centre column and is not obtained here.  T_D -- the preperiod -- is what decides how deep the edge
argument reaches per unit of data, so it is measured rather than assumed small.
"""
import argparse, json, sys, time
from pathlib import Path

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent
STATE = {}


def banner(t):
    print()
    print("=" * 78)
    print(t)
    print("=" * 78)


# ---- the rule, exactly as Rule30Jen.rule -------------------------------------------------
def rule(a, b, c):
    """Rule30Jen.rule: left xor (centre or right)."""
    return a ^ (b | c)


# ---- S0  edge-anchored recursion ---------------------------------------------------------
def edge_rows(T, D):
    """E[t][d] = D_t(d) for t < T, d <= D, by the autonomous recursion.

    D_0(d) = (d == 0); D_t(d) = 0 for d < 0; D_{t+1}(d) = rule(D_t(d-2), D_t(d-1), D_t(d)).
    """
    prev = [0] * (D + 1)
    prev[0] = 1
    out = [prev[:]]
    for _ in range(T - 1):
        nxt = [0] * (D + 1)
        for d in range(D + 1):
            x2 = prev[d - 2] if d >= 2 else 0
            x1 = prev[d - 1] if d >= 1 else 0
            nxt[d] = rule(x2, x1, prev[d])
        prev = nxt
        out.append(prev[:])
    return out


# ---- S0b connector: is this the same object as the full lattice? -------------------------
def lattice_column_diag(T, D, K=None):
    """cell t (d - t) for t < T, d <= D, straight from the packed-row simulation."""
    K = T + 1 if K is None else K
    r = 1 << K
    out = []
    for t in range(T):
        out.append([(r >> (K + d - t)) & 1 for d in range(D + 1)])
        r = ((r << 1) ^ (r | (r >> 1)))
    return out


def s0_connector(T=400, D=300):
    banner("S0  CONNECTOR - edge-anchored recursion vs the full lattice")
    a = edge_rows(T, D)
    b = lattice_column_diag(T, D)
    bad = [(t, d) for t in range(T) for d in range(D + 1) if a[t][d] != b[t][d]]
    print(f"  compared {T} x {D + 1} cells of  D_t(d) = cell t (d - t)")
    print(f"  disagreements                        : {len(bad)}"
          f"{'' if not bad else '   first ' + str(bad[0])}")
    print(f"  D_t(0) = cell t (-t) is 1 for all t  : {all(a[t][0] == 1 for t in range(T))}"
          f"   (Rule30Jen.cell_left_edge)")
    print(f"  D_t(d) = 0 for d < 0                 : by construction"
          f"   (Rule30Jen.cell_eq_false_of_lt)")
    print(f"  row t = 0..12, offsets d = 0..20:")
    for t in range(13):
        print(f"    t={t:2d}  {''.join(str(a[t][d]) for d in range(21))}")
    STATE["connector"] = {"disagreements": len(bad), "T": T, "D": D}
    return not bad


# ---- S1  the edge window is eventually periodic ------------------------------------------
def window_cycle(rows, D, cap=4_000_000):
    """Preperiod T_D and period P_D of t -> (D_t(0),...,D_t(D)), by pigeonhole."""
    seen = {}
    for t, row in enumerate(rows):
        if t > cap:
            return None, None
        key = tuple(row[:D + 1])
        if key in seen:
            return seen[key], t - seen[key]
        seen[key] = t
    return None, None


def s1_periodicity(Ds, Tmax):
    banner("S1  THEOREM - the edge window is eventually periodic in t")
    print("  s_t = (D_t(0),...,D_t(D)) satisfies s_{t+1} = F(s_t) with F autonomous, so the orbit")
    print("  is eventually periodic inside a finite set. Computed (T_D, P_D):")
    print("       D    T_D (preperiod)    P_D (period)    T_D + P_D")
    rows = edge_rows(Tmax, max(Ds))
    tab = {}
    for D in Ds:
        TD, PD = window_cycle(rows, D)
        tab[D] = (TD, PD)
        print(f"    {D:4d}    {str(TD):>10}       {str(PD):>10}      "
              f"{(TD + PD) if TD is not None else 'unreached':>10}")
    STATE["periodicity"] = {str(D): {"T_D": tab[D][0], "P_D": tab[D][1]} for D in Ds}

    # stronger than the first repeat point: check the cycle EQUATION across several periods,
    # for the widest D computed, over every offset in the window.
    DW = max(Ds)
    TD, PD = tab[DW]
    if TD is not None:
        bad = 0
        span = min(len(rows), TD + 4 * PD)
        for t in range(TD, span - PD):
            for d in range(DW + 1):
                if rows[t][d] != rows[t + PD][d]:
                    bad += 1
        print(f"  cycle equation D_(t+{PD})(d) = D_t(d) for t in [{TD},{span - PD}] and "
              f"d <= {DW}: {bad} violations")
        STATE["cycle_check"] = {"D": DW, "T": TD, "P": PD, "violations": bad,
                                "t_range": [TD, span - PD]}
        if bad:
            raise SystemExit("cycle equation fails - the periodicity claim is not supported")
    return tab, rows


# ---- S2  which four-cell words occur in the eventual edge cycle ---------------------------
WORDS = [format(i, "04b") for i in range(16)]


def s2_words(tab, rows, dmax):
    banner("S2  COROLLARY - which four-cell words occur infinitely often in rows")
    print("  One full-width cycle serves every offset: if s_{t+P*} = s_t for all t >= T* (width dmax),")
    print("  then any projection is also periodic with period P* for t >= T*, so each offset below")
    print("  is certified by the same computation. A word in an offset's cycle occurs in")
    print("  infinitely many rows AT THAT OFFSET from the left edge.")
    TW, PW = window_cycle(rows, dmax)
    print(f"  full-width cycle: T* = {TW}, P* = {PW} (width {dmax})")
    if TW is None:
        print("  full width did not close within the horizon; raise --tmax")
        return {}
    print()
    cyc = {}
    for d in range(0, dmax - 2):
        cyc[d] = {"".join(str(rows[t][d + k]) for k in range(4))
                  for t in range(TW, TW + PW)}
    found = {}
    for W in WORDS:
        hits = [d for d in cyc if W in cyc[d]]
        found[W] = hits
        tag = "   <- the local identity's word" if W in ("0100", "1001") else ""
        shown = f"{hits[:10]}{' ...' if len(hits) > 10 else ''}" if hits else "NONE"
        print(f"    {W}   offsets with infinite occurrences: {shown}   (n={len(hits)}){tag}")
    print()
    print("  Read against ORACLE.md: Y_t at the CENTRE is this same four-cell word, but the")
    print("  centre sits at offset d = t, which grows. Fixed-offset periodicity says nothing")
    print("  about it. Established here: 0100/1001 occur in infinitely many ROWS near the left")
    print("  edge, periodically. NOT established: Y_t = 1 infinitely often.")
    print("  Note the occurrences MARCH LEFT: offset d is position d - t, so a repeat one period")
    print("  later sits P* cells further left. The supply is a wave leaving the centre, not")
    print("  approaching it, which is exactly why it cannot bear on the centre column.")
    STATE["words"] = found
    STATE["full_cycle"] = {"T_star": TW, "P_star": PW, "width": dmax}
    return found


# ---- S3  how deep does the edge argument reach? ------------------------------------------
def s3_reach(tab):
    banner("S3  ERROR PROBE - how far into the row does the argument reach?")
    print("  The centre sits at offset d = t. The edge argument certifies offset D only once the")
    print("  width-D window has reached its cycle, i.e. once t >= T_D + P_D. So compare T_D with D:")
    print("       D    T_D + P_D    (T_D+P_D)/D     centre at that cost sits at offset t = T_D+P_D")
    ratios = {}
    for D in sorted(tab):
        TD, PD = tab[D]
        if TD is None:
            continue
        cost = TD + PD
        ratios[D] = cost / D
        print(f"    {D:4d}    {cost:7d}      {cost / D:8.3f}       {cost:7d}")
    dmax = max(ratios)
    r = ratios[dmax]
    print()
    print(f"  deepest D computed = {dmax}; beyond it nothing is claimed (censored, not infinite).")
    print(f"  measured cost ratio at D = {dmax}: {r:.3f}. If that ratio stays >= r for all D, then")
    print(f"  certifying offset D costs ~{r:.2f}*D time, while the centre at time t needs offset D = t,")
    print(f"  i.e. cost ~{r:.2f}*t > t. The budget is t, so the requirement is never met: the fixed-D")
    print(f"  argument cannot be diagonalised to the centre column at this measured growth.")
    print(f"  The ratio is measured, not proved monotone; that is the remaining gap in this step.")
    STATE["reach"] = {"cost_ratio": {str(D): ratios[D] for D in ratios},
                      "deepest_computed": dmax, "ratio_at_deepest": r}


# ---- S4  end-to-end check: the corollary against real rows --------------------------------
def s4_verify(tab, found, word="0100"):
    banner(f"S4  VERIFICATION - does the corollary show up in actual rows? ({word})")
    ds = found.get(word) or []
    if not ds:
        print(f"  {word} was not found at any fixed offset; nothing to verify.")
        STATE["verify"] = {"word": word, "offsets": [], "ok": None}
        return None
    d = min(ds)
    TD, PD = STATE["full_cycle"]["T_star"], STATE["full_cycle"]["P_star"]
    print(f"  minimal offset d = {d}; using the full-width cycle T* = {TD}, P* = {PD}")
    print("  the occurrence marches LEFT: offset d means position d - t, so each repeat sits one")
    print("  cell further left in the next row. Checked against lattice rows, not the recursion:")
    K = TD + 8 * PD + 10
    r = 1 << K
    ok, shown = True, 0
    for t in range(0, TD + 8 * PD + 1):
        if t >= TD and (t - TD) % PD == 0:
            pos = d - t
            block = "".join(str((r >> (K + pos + j)) & 1) for j in range(4))
            ok &= (block == word)
            if shown < 10:
                print(f"    t={t:4d}  position {pos:6d}  block {block}  "
                      f"{'ok' if block == word else 'MISMATCH'}")
                shown += 1
        r = ((r << 1) ^ (r | (r >> 1)))
    print(f"  every predicted repeat holds : {ok}")
    print("  (a MISMATCH would falsify the corollary, not just the arithmetic)")
    STATE["verify"] = {"word": word, "offset": d, "T_D": TD, "P_D": PD, "ok": bool(ok)}
    return ok


# ---- S5  theorem + certificate -----------------------------------------------------------
THEOREM = """\
THEOREM (edge windows are eventually periodic).
  Let D_t(d) = cell t (d - t) for d >= 0, and 0 for d < 0.  Then
    (i)  D_t(d) = 0 for d < 0                                [Rule30Jen.cell_eq_false_of_lt]
    (ii) D_{t+1}(d) = rule (D_t(d-2)) (D_t(d-1)) (D_t(d))    [Rule30Jen.rule, reindexed]
  so for every D the sequence t -> (D_t(0),...,D_t(D)) is an orbit of one fixed map on the finite
  set {0,1}^(D+1) and is therefore eventually periodic: there are T_D, P_D with P_D > 0 and
    D_{t+P_D}(d) = D_t(d)   for all t >= T_D and all d <= D.
  (The finite-state step is the same one Rule30Jen.pigeonhole / between_periodic use.)

COROLLARY (unbounded occurrence).
  Let W be a word of length L and d >= 0.  If for some t0 >= T_(d+L-1) the block
  (D_t0(d),...,D_t0(d+L-1)) equals W, then {t : that block equals W} is infinite.
  In particular the four-cell words 0100 and 1001 -- the words of the local identity -- occur in
  infinitely many rows.

WHAT THIS DOES NOT SAY.
  It does not say Y_t = 1 infinitely often.  Y_t is the same four-cell word read at the CENTRE,
  at offset d = t, and a fixed-D argument never reaches a moving offset.  Passing from
  "infinitely many rows contain the word" to "infinitely many rows contain it at the centre" is
  precisely the density statement about the centre column, and it is not obtained here.
"""


def s5_certificate(args, secs):
    banner("S5  CERTIFICATE")
    print(THEOREM)
    st = STATE
    w = st["words"]
    print("  measured:")
    print(f"    connector disagreements          : {st['connector']['disagreements']} over "
          f"{st['connector']['T']}x{st['connector']['D'] + 1} cells")
    top = sorted(st["periodicity"].items(), key=lambda kv: int(kv[0]))[-4:]
    for D, v in top:
        print(f"    D = {D:4s}: T_D = {v['T_D']:6}, P_D = {v['P_D']}")
    print(f"    0100 offsets (infinite occurrences): {w['0100'][:8]}"
          f"{' ...' if len(w['0100']) > 8 else ''}  (n={len(w['0100'])})")
    print(f"    1001 offsets (infinite occurrences): {w['1001'][:8]}"
          f"{' ...' if len(w['1001']) > 8 else ''}  (n={len(w['1001'])})")
    print(f"    end-to-end repeats in lattice rows: {st['verify']['ok']}")
    print("  NOT ESTABLISHED:")
    for s in ["Y_t = 1 infinitely often (the centre is at offset t; unreachable by fixed D)",
              "bounded gaps in the centre column, 3A, CQ01Empty, Q01Gap",
              "Problem1 - nothing here bears on eventual periodicity of the centre column",
              "any claim about how often these occurrences are: only that they are infinite"]:
        print(f"    - {s}")
        STATE.setdefault("not_established", []).append(s)
    STATE["theorem"] = THEOREM
    STATE["seconds"] = round(secs, 2)
    STATE["config"] = vars(args)
    out = HERE / args.out
    out.write_text(json.dumps(STATE, indent=1), encoding="utf-8")
    print(f"\n  wrote {out.name} ({out.stat().st_size} bytes)")


def main():
    ap = argparse.ArgumentParser(description="edge periodicity -> unbounded occurrence")
    ap.add_argument("--tmax", type=int, default=3000, help="time horizon for the edge recursion")
    ap.add_argument("--dmax", type=int, default=512, help="largest window width D")
    ap.add_argument("--out", default="eo_certificate.json")
    args = ap.parse_args()
    t0 = time.time()

    banner("S0  the object: D_t(d) = cell t (d - t)")
    print("  Rule30Jen: cell 0 p = (p = 0); cell (t+1) p = rule (cell t (p-1)) (cell t p) (cell t (p+1))")
    print("  the frame is anchored at the left edge, which moves left one cell per step")
    if not s0_connector(min(args.tmax, 400), min(args.dmax, 300)):
        raise SystemExit("edge recursion does not match the lattice - instrument not anchored")

    Ds = sorted({D for D in (1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 32, 40, 48, 64, 96, 128,
                             args.dmax) if D <= args.dmax})
    tab, rows = s1_periodicity(Ds, args.tmax)
    found = s2_words(tab, rows, args.dmax)
    s3_reach(tab)
    s4_verify(tab, found, "0100")
    s5_certificate(args, time.time() - t0)


if __name__ == "__main__":
    main()



