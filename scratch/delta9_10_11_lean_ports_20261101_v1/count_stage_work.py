import csv
from pathlib import Path
from test_leaf_semantics import (
    OUTLINES, init_d9_pair, init_d11_pair, step_pair, flip_pair_col1, eval_pair_col1
)

for D, k_init in [(9, 4), (10, 4), (11, 5)]:
    csv_path = OUTLINES / f"delta{D}_bfs_rows.csv"
    rows = list(csv.DictReader(csv_path.open("r", encoding="utf-8")))
    prefixes = sorted({r["u_prefix"][:k_init] for r in rows})
    for key in prefixes:
        leaves = [r for r in rows if r["u_prefix"][:k_init] == key and r["status"] != "survives"]
        total_stage_steps = sum(int(r["stage"]) for r in leaves)
        max_s = max(int(r["stage"]) for r in leaves)
        print(f"D={D} branch={key}: leaves={len(leaves)}, sum(stage)={total_stage_steps}, max_stage={max_s}")
