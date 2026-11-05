import csv
from collections import Counter
from pathlib import Path

OUTLINES = Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\parallel_modal_verification_20261028_v1\outlines")

for delta, k_init, root_mod in [(9, 4, 32), (10, 4, 32), (11, 5, 64)]:
    csv_path = OUTLINES / f"delta{delta}_bfs_rows.csv"
    rows = list(csv.DictReader(csv_path.open(encoding="utf-8", newline="")))
    prefixes = sorted({r["u_prefix"][:k_init] for r in rows})
    print(f"=== DELTA = {delta} (total rows = {len(rows)}, init prefix len = {k_init}, root_mod = {root_mod}) ===")
    for p in prefixes:
        br = [r for r in rows if r["u_prefix"][:k_init] == p]
        by_key = {(int(r["stage"]), int(r["n_modulus"]), int(r["n_residue"])): r for r in br}
        assert len(by_key) == len(br), f"duplicate key in {p}"
        child_counts = set()
        visited = set()

        def walk(stage, mod, res):
            assert (stage, mod, res) in by_key, f"missing {(stage, mod, res)}"
            visited.add((stage, mod, res))
            row = by_key[(stage, mod, res)]
            if row["status"] != "survives":
                return 1
            children = sorted(
                (c for c in br if int(c["stage"]) == stage + 1 and int(c["n_residue"]) % mod == res),
                key=lambda c: int(c["n_residue"])
            )
            child_counts.add(len(children))
            k = len(children)
            assert k in (1, 2, 4), f"unexpected child count {k} at {row}"
            assert [int(c["n_modulus"]) for c in children] == [k * mod] * k
            assert [int(c["n_residue"]) for c in children] == [res + j * mod for j in range(k)]
            return 1 + sum(walk(stage + 1, k * mod, res + j * mod) for j in range(k))

        total_walked = sum(walk(0, root_mod, r0) for r0 in range(root_mod))
        assert total_walked == len(br) and len(visited) == len(br)
        max_s = max(int(r["stage"]) for r in br)
        max_m = max(int(r["n_modulus"]) for r in br)
        leaves = [r for r in br if r["status"] != "survives"]
        print(f"  branch {p}: rows={len(br)} (walked={total_walked}), leaves={len(leaves)}, child_counts={sorted(child_counts)}, max_s={max_s}, max_m={max_m}")
