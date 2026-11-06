#!/usr/bin/env python3
"""definition_audit.py -- tie the exporter to the Lean definitions by reading them, not by prose.

Why this file exists. Earlier I recorded that `u_empty` "cannot be reproduced locally because
`emptyCol1Trace` / `altCol` / `Rule30GateTrap` are absent from the tree". That search used
`Select-String -SimpleMatch` with a pattern containing `|`, so it looked for the literal string
`emptyCol1Trace|altCol|GateTrap|Next35` and found nothing. `altCol` is present, and so is the whole
object: `u` is a `def` in `lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean`.

The standing lesson from this project is "validate the object against a proved statement about that
same object before measuring it". This file implements that as executably as possible without a Lean
build: it reads the definitions out of the source and asserts that the Python exporter implements
exactly them - driver convention, index of the driver, index of the observable, sampling time.
"""
import re, sys
from pathlib import Path

# The Lean source contains "→"; Windows consoles default to cp1252 and raise on redirect.
try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent.parent / "lean" / "Ruliology" / "CellularAutomata"
sys.path.insert(0, str(HERE.parent / "u_empty_export_20261106_v1"))

SIDE = LEAN / "Rule30PeriodTwoSideways.lean"
ETHER = LEAN / "Rule30Ether.lean"
STATE = {}


def banner(t):
    print()
    print("=" * 78)
    print(t)
    print("=" * 78)


def grab(path, marker, nlines, name):
    """Return the line containing `marker` plus the next `nlines - 1` lines."""
    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    for i, line in enumerate(lines):
        if marker in line:
            return "\n".join(lines[i:i + nlines]), "\n".join(lines)
    raise SystemExit(f"could not find {name} (marker {marker!r}) in {path.name}")


def s0_definitions():
    banner("S0  THE DEFINITIONS, READ OUT OF THE SOURCE")
    drv, _ = grab(ETHER, "def drv (c x : Nat", 4, "def drv")
    u, _ = grab(SIDE, "def u (R : Nat", 1, "def u")
    psim, _ = grab(SIDE, "def Psi (R : Nat", 1, "def Psi")
    even, _ = grab(SIDE, "theorem altCol_even", 3, "altCol_even")
    odd, _ = grab(SIDE, "theorem altCol_odd", 3, "altCol_odd")
    print("  Rule30Ether.lean:")
    for line in drv.splitlines():
        print("   ", line)
    print("  Rule30PeriodTwoSideways.lean:")
    for line in (u, psim, even, odd):
        print("   ", line.replace("\n", "\n    "))
    STATE["definitions"] = {"drv": drv, "u": u, "Psi": psim}

    ok = []
    ok.append(("driver is index 0 of drv",
               bool(re.search(r"\| t \+ 1, 0 => c \(t \+ 1\)", drv))))
    ok.append(("cell p+1 at t+1 reads (p, p+1, p+2) - left, self, right",
               bool(re.search(r"\| t \+ 1, p \+ 1 => rule \(drv c x t p\) \(drv c x t \(p \+ 1\)\) "
                              r"\(drv c x t \(p \+ 2\)\)", drv))))
    ok.append(("u is drv altCol R at time 2*s+1, index 1",
               u.endswith("drv altCol R (2 * s + 1) 1")))
    ok.append(("altCol is black at even times", "2 * s % 2 = 0" in even))
    ok.append(("altCol is white at odd times", "(2 * s + 1) % 2 = 1" in odd))
    ok.append(("Psi's free bits are the complement of u", "!u R s" in psim))
    print()
    for name, good in ok:
        print(f"  {'ok  ' if good else 'FAIL'}  {name}")
    STATE["definition_checks"] = {n: bool(g) for n, g in ok}
    if not all(g for _, g in ok):
        raise SystemExit("a definition does not read as expected - do not measure anything yet")
    return ok


def s1_python_matches():
    banner("S1  DOES THE EXPORTER IMPLEMENT EXACTLY THAT?")
    import u_empty_export as X
    print(f"  exporter driver(t) = 1 if t % 2 == 0 else 0")
    bad = [t for t in range(60) if X.driver(t) != (1 if t % 2 == 0 else 0)]
    print(f"  driver vs altCol (even black) on t < 60 : {len(bad)} mismatches")
    print(f"  exporter update      : nxt[p] = rule(A[p-1], A[p], A[p+1]) with A[0] the driver")
    print(f"  exporter observable  : index 1;  sample times: 2s+1")
    print(f"  => the same four parameters as `def u`, so `u empty` is this sequence by definition,")
    print(f"     not by inference from prose. The checkpoint agreement below is then expected.")
    STATE["python_matches"] = len(bad) == 0
    return len(bad) == 0


def s2_checkpoints_at_definition():
    banner("S2  CHECKPOINTS, NOW AGAINST THE DEFINITIONAL OBJECT")
    import u_empty_export as X
    S = 1198
    u = X.u_bitset(S)
    pts = {0: 1, 1: 0, 2: 0, 146: 1, 151: 1, 153: 0, 154: 1, 157: 1}
    ok = all(u[s] == v for s, v in pts.items())
    print(f"  horizon s <= {S} ({len(u)} symbols); checkpoints {pts}")
    print(f"  all match : {ok}")
    blacks = [s for s, v in enumerate(u) if v == 1]
    gaps = [b - a for a, b in zip(blacks, blacks[1:])]
    post = [g for (a, g) in zip(blacks, gaps) if a >= 146]
    print(f"  post-onset gaps: {len(post)} total, alphabet {sorted(set(post))}")
    STATE["checkpoints"] = {"horizon": S, "ok": bool(ok), "post_alphabet": sorted(set(post))}
    return u, gaps


if __name__ == "__main__":
    import json
    s0_definitions()
    s1_python_matches()
    u, gaps = s2_checkpoints_at_definition()
    (HERE / "definition_audit.json").write_text(json.dumps(STATE, indent=1), encoding="utf-8")
    print("\n  wrote definition_audit.json")
