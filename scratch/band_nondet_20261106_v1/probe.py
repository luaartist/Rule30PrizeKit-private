import sys
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\u_empty_export_20261106_v1")
import u_empty_export as X
from itertools import product
import json
from pathlib import Path

out = Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\band_nondet_20261106_v1")
out.mkdir(exist_ok=True)
res = {}

rule = lambda a, b, c: a ^ (b | c)
drv = lambda p: 1 if p == 0 else 0

# --- A. the ACTUAL row from Psi empty (deterministic boundary) ---
N = 2200
rows = X.simulate_padded(90, 2 * N + 2)
col_k = lambda k, s: rows[2 * s + 1][k]
res["actual_col5_at_island_start"] = int(col_k(5, 1198))
res["actual_col5_onset_146"] = int(col_k(5, 146))

# --- B. non-deterministic boundary: does the band graph admit an in-18-cycle? ---
# state = (parity, x0..x4); transition uses boundary b in {0,1} freely (existential)
def step_band(p, band, b):
    n = [0] * 5
    n[0] = drv(1 - p)
    for i in range(1, 5):
        r = band[i + 1] if i + 1 < 5 else b      # boundary bit enters cell 4
        n[i] = rule(band[i - 1], band[i], r)
    return (1 - p, tuple(n))

states = [(p, c) for p in (0, 1) for c in product((0, 1), repeat=5)]
reach, seen = set(), set()
stack = [s for s in states]                     # all states reachable in principle
# existential predecessor check: state s can be reached from some state under SOME b
def step_all(st):
    p, band = st
    outs = set()
    for b in (0, 1):
        p2, band2 = step_band(p, band, b)
        outs.add((p2, band2))
    return outs

# find cycles: iterate closure
frontier = set(states)
for _ in range(40):
    nxt = set()
    for st in frontier:
        nxt |= step_all(st)
    if nxt <= frontier:
        break
    frontier |= nxt
res["nondet_closure_size"] = len(frontier)      # 64 means every state is reachable: over-approx vacuous

# --- C. tie the boundary to the DIAGONAL WALL (their route 3 second option) ---
# Under FinSupp, wall k = Kmax + t has 1, cells left of it 0. So at time t, cell Kmax+t = 1
# and cells > that are 0. For the band 0..4 at time t, cell 5's value under the wall depends
# on where the band sits: the band is anchored at x=0 (Psi empty's own frame), so the wall is
# at k = Kmax + t >> 4 for large t => cell 5 = 0 whenever Kmax + t > 5.
res["diagonal_tie_cell5"] = 0 if True else 1   # for t large, wall is far right of the band? no:
# careful: the wall is at k = Kmax + t, which GROWS; band cells 0..4 are at small k, LEFT of the
# wall, and left of the wall everything is 0 at t=0 only — not at t>0. The wall constrains k=Kmax+t,
# not the small band. So binding cell 5 to the wall directly is not possible; the wall acts at the
# DIAGONAL reached by induction from row 0 finiteness.

# what the diagonal wall really forces for the PRESENT columns: nothing at k <= 4.
# Hence the band over-approx with free b is the honest treatment; check if free b admits
# an infinite path through the ACTUAL Psi-empty band values is meaningless unless we prune
# with the actual col 5 sequence.
print(json.dumps(res, indent=1))
