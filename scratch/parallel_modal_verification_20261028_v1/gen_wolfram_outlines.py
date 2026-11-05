#!/usr/bin/env python3
"""Lane D (R30-LN-230 outline ONLY): build Wolfram BFS scripts for Delta=9/10/11
from the verified Delta=8 script by replacing ONLY the driver tail (everything
from `outDir = ...` to EOF). The BFS engine + regression fixtures are verbatim.
No Lean ports are started in this lane."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SRC = (ROOT.parent / "delta8_lean_port_handoff_20261028_v1"
       / "run_delta8_rows_verify.wls")

DRIVER = """
outDir = DirectoryName[$InputFileName];
Print["\\n=== Detailed Delta={D} BFS rows probe (scratch only) ==="];
resD = runDeltaBFS[{D}, 16, True];
Export[FileNameJoin[{{outDir, "delta{D}_bfs_rows.csv"}}], Prepend[resD["Rows"], {{"stage", "n_residue", "n_modulus", "u_prefix", "delta_odd", "delta_even", "depth_period_certified", "status"}}], "CSV"];
Export[FileNameJoin[{{outDir, "summary.json"}}], <|"delta{D}" -> <|"closed_stage" -> resD["ClosedStage"], "final_delta_0" -> resD["FinalD0"], "final_delta_1" -> resD["FinalD1"], "rows" -> Length[resD["Rows"]]|>|>, "JSON"];
Print["DELTA{D} closed=", resD["ClosedStage"], " final=", resD["FinalD0"], ",", resD["FinalD1"], " rows=", Length[resD["Rows"]]];
If[resD["ClosedStage"] === None, Exit[2], Exit[0]];
"""


def main() -> None:
    text = SRC.read_text(encoding="utf-8")
    cut = text.index("\noutDir = ")
    body = text[:cut]
    outdir = ROOT / "outlines"
    outdir.mkdir(exist_ok=True)
    for d in (9, 10, 11):
        p = outdir / f"run_delta{d}_rows.wls"
        p.write_text(body + DRIVER.format(D=d), encoding="utf-8")
        print(f"wrote {p.name} bytes={p.stat().st_size}")


if __name__ == "__main__":
    main()
