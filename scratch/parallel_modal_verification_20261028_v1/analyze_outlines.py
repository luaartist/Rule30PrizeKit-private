#!/usr/bin/env python3
"""Lane D analysis: reconcile a delta BFS rows CSV into an outline record.
Forest-size estimate = total rows (in the Delta=8 accounting, 222 CSV rows
equal 222 CertTree nodes across both branch forests). Outline ONLY."""
import csv
import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def closed_info(delta: int):
    log = ROOT / "outlines" / f"wolfram_delta{delta}.log"
    if not log.exists():
        return None
    m = re.search(rf"DELTA{delta} closed=(\S+) final=(\S+),(\S+) rows=(\d+)",
                  log.read_text(encoding="utf-8", errors="replace"))
    if not m:
        return None
    return {"closed_stage": m.group(1), "final_d0": m.group(2),
            "final_d1": m.group(3), "rows_reported": int(m.group(4))}


def analyze(delta: int) -> dict:
    csv_path = ROOT / "outlines" / f"delta{delta}_bfs_rows.csv"
    rec: dict = {"delta": delta, "csv": csv_path.name, "status": "missing"}
    if not csv_path.exists():
        return rec
    rows = list(csv.DictReader(csv_path.open(newline="", encoding="utf-8")))
    stage0 = [r for r in rows if int(r["stage"]) == 0]
    terminal = [r for r in rows if r["status"] != "survives"]

    def branch(r):
        return r["u_prefix"][-1]

    keys = [(int(r["stage"]), int(r["n_modulus"]), int(r["n_residue"])) for r in terminal]
    key_branch = {}
    for r, k in zip(terminal, keys):
        key_branch.setdefault(k, set()).add(branch(r))
    dup_cross = sorted(k for k, v in key_branch.items() if len(v) > 1)
    rec.update({
        "status": "rows_present",
        "closed_stage_final": closed_info(delta),
        "total_rows_nodes_est": len(rows),
        "stage0_modulus": Counter(int(r["n_modulus"]) for r in stage0).most_common(1)[0][0],
        "stage0_rows": len(stage0),
        "branch_split_rows": dict(Counter(branch(r) for r in rows)),
        "branch_split_stage0": dict(Counter(branch(r) for r in stage0)),
        "terminal_rows": len(terminal),
        "terminal_status_counts": dict(Counter(r["status"] for r in terminal)),
        "unique_terminal_keys": len(set(keys)),
        "cross_branch_duplicate_keys": [list(k) for k in dup_cross],
        "max_stage": max(int(r["stage"]) for r in rows),
        "max_modulus": max(int(r["n_modulus"]) for r in rows),
        "estimated_forest_nodes_total": len(rows),
        "estimated_forest_nodes_by_branch": dict(Counter(branch(r) for r in rows)),
        "note": "Outline only (R30-LN-230 in this task). No Lean port started. "
                "Gate for any future port: R30-VM-030 + R30-VM-040 + count reconciliation.",
    })
    return rec


def main() -> None:
    for d in (9, 10, 11):
        rec = analyze(d)
        out = ROOT / "outlines" / f"delta{d}_outline.json"
        out.write_text(json.dumps(rec, indent=2), encoding="utf-8")
        print(f"delta{d}: {rec['status']} rows={rec.get('total_rows_nodes_est')} "
              f"stage0M={rec.get('stage0_modulus')} terminal={rec.get('terminal_rows')} "
              f"unique={rec.get('unique_terminal_keys')} dup={len(rec.get('cross_branch_duplicate_keys', []))}")


if __name__ == "__main__":
    sys.exit(main())
