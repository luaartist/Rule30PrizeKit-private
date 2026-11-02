#!/usr/bin/env python3
"""Build Delta7Debug.lean: main scratch file truncated after checkLeafSemD7_sound,
plus generated trees and per-leaf diagnostics (first-failing-path data).
No files outside scratch are touched."""
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent
MAIN = HERE / "Delta7PortScratch.lean"
GEN = HERE / "delta7_generated_fragment.lean.txt"
CSV = HERE.parent / "delta7_delta8_bfs_probe_20261028_v1" / "delta7_bfs_rows.csv"
OUT = HERE / "Delta7Debug.lean"

REASON = {"eliminated_odd_probe": ".oddProbe", "eliminated_GM_collision": ".gmCollision"}

DIAG_DEFS = r'''
/-- Per-leaf diagnostic: runner outcome + terminal-check components. -/
def dbgLeaf (b : Bool) (s M r : Nat) (reason : TerminalReason) : String :=
  match runStagesToLeaf7 M r s 0 (initD7Full b) with
  | none => s!"RUN_NONE stage={s} M={M} r={r} reason={repr reason}"
  | some st =>
      let dBase := 2 * r + 7 + s
      match reason with
      | .oddProbe =>
          let baseOk := decide (7 + 2 * s ≤ dBase)
          let divOk := ((2 * M) % st.1.1 == 0)
          let ev := evalPairCol1 (7 + 2 * s) st.1 dBase
          s!"SOME stage={s} M={M} r={r} oddProbe baseOk={baseOk} divOk={divOk} eval={ev} period={st.1.1} st2={st.2} term={checkTerminalStageStatePair7 s M r reason st}"
      | .gmCollision =>
          let sEF := stepPair (8 + 2 * s) false st.1
          let baseOk := decide (8 + 2 * s ≤ dBase)
          let divOk := ((2 * M) % sEF.1 == 0)
          let bNext := !(evalPairCol1 (8 + 2 * s) sEF dBase)
          s!"SOME stage={s} M={M} r={r} gmCollision baseOk={baseOk} divOk={divOk} st2={st.2} bNext={bNext} periodEF={sEF.1} term={checkTerminalStageStatePair7 s M r reason st}"

def dbgAdvance (b : Bool) (k M r : Nat) : String :=
  match runStagesToLeaf7 M r k 0 (initD7Full b) with
  | none => s!"advance-chain FAILS at or before stage {k} (M={M} r={r})"
  | some st => s!"advance-chain OK to stage {k} (M={M} r={r}) period={st.1.1} st2={st.2}"
'''


def main():
    lines = MAIN.read_text(encoding="utf-8").splitlines()
    # keep up to end of checkLeafSemD7_sound (line 3020, 1-indexed)
    head = "\n".join(lines[:3020])
    gen = GEN.read_text(encoding="utf-8")
    rows = list(csv.DictReader(CSV.open(newline="")))
    out = [head, gen, DIAG_DEFS]
    out.append("-- structural forest checks (table vs tree)")
    out.append("#eval checkMod16Forest delta7LeafOkF delta7TreeF0 delta7TreeF1 delta7TreeF2 delta7TreeF3 delta7TreeF4 delta7TreeF5 delta7TreeF6 delta7TreeF7 delta7TreeF8 delta7TreeF9 delta7TreeF10 delta7TreeF11 delta7TreeF12 delta7TreeF13 delta7TreeF14 delta7TreeF15")
    out.append("#eval checkMod16Forest delta7LeafOkT delta7TreeT0 delta7TreeT1 delta7TreeT2 delta7TreeT3 delta7TreeT4 delta7TreeT5 delta7TreeT6 delta7TreeT7 delta7TreeT8 delta7TreeT9 delta7TreeT10 delta7TreeT11 delta7TreeT12 delta7TreeT13 delta7TreeT14 delta7TreeT15")
    for bit, tag in (("0", "false"), ("1", "true")):
        leaves = sorted(
            (r for r in rows if r["u_prefix"][2] == bit and r["status"] != "survives"),
            key=lambda x: (int(x["stage"]), int(x["n_modulus"]), int(x["n_residue"])),
        )
        out.append(f"-- branch u3={bit}: {len(leaves)} leaves")
        for r in leaves:
            s, m, res = r["stage"], r["n_modulus"], r["n_residue"]
            reason = REASON[r["status"]]
            out.append(f'#eval dbgLeaf {tag} {s} {m} {res} {reason}')
    out.append("")
    out.append("end WolframRule30CertificateSoundness")
    OUT.write_text("\n".join(out) + "\n", encoding="utf-8")
    print(f"wrote {OUT}")


if __name__ == "__main__":
    main()
