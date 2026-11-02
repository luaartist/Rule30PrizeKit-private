import csv
from collections import Counter
from pathlib import Path
from test_leaf_semantics import OUTLINES

for D, k_init in [(9, 4), (10, 4), (11, 5)]:
    csv_path = OUTLINES / f"delta{D}_bfs_rows.csv"
    rows = list(csv.DictReader(csv_path.open("r", encoding="utf-8")))
    prefixes = sorted({r["u_prefix"][:k_init] for r in rows})
    print(f"=== D={D} stage distribution of leaves ===")
    for key in prefixes:
        leaves = [r for r in rows if r["u_prefix"][:k_init] == key and r["status"] != "survives"]
        dist = Counter(int(r["stage"]) for r in leaves)
        print(f"  {key}: {dict(sorted(dist.items()))}")
