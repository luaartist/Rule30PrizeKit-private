import csv
from pathlib import Path

OUTLINES = Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\parallel_modal_verification_20261028_v1\outlines")

for delta, k_init in [(9, 4), (10, 4), (11, 5)]:
    csv_path = OUTLINES / f"delta{delta}_bfs_rows.csv"
    rows = list(csv.DictReader(csv_path.open(encoding="utf-8", newline="")))
    print(f"=== Base-depth guard check for DELTA = {delta} ===")
    for r in rows:
        s = int(r["stage"])
        res = int(r["n_residue"])
        mod = int(r["n_modulus"])
        status = r["status"]
        br = r["u_prefix"][:k_init]
        if s + 1 > 2 * res:
            print(f"  [s+1 > 2*r] branch={br} stage={s} M={mod} r={res} status={status} (2*r={2*res}, s+1={s+1})")
