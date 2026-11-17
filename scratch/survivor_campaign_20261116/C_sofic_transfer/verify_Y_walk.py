"""Verify Y automaton walk on Psi empty (0 mismatches) and decode exact 4-bit state meanings of Y."""
import json
from pathlib import Path
from sofic import ground_truth, BAD5, Fout, trim, minimize, relabel

OUT = Path(__file__).parent

# Build Y with explicit 4-bit tuple states BEFORE minimize so we see the equivalence classes!
# A = 010-free with 2-bit states (a, b)
A = {(a, b): {c: (b, c) for c in (0, 1) if (a, b, c) != (0, 1, 0)} for a in (0, 1) for b in (0, 1)}
# F^{-1}(A) has states (g, a, b) where g = (o1, o2) is state in A, and (a, b) are last 2 input bits.
# Actually, let's check: the last 4 input bits (x0, x1, x2, x3) determine:
#   g = (Fout(x0, x1, x2), Fout(x1, x2, x3)) and (a, b) = (x2, x3)!
Y4 = {}
for x0 in (0, 1):
    for x1 in (0, 1):
        for x2 in (0, 1):
            for x3 in (0, 1):
                o1 = Fout(x0, x1, x2)
                o2 = Fout(x1, x2, x3)
                d = {}
                for x4 in (0, 1):
                    o3 = Fout(x2, x3, x4)
                    if (o1, o2, o3) != (0, 1, 0):
                        d[x4] = (x1, x2, x3, x4)
                Y4[(x0, x1, x2, x3)] = d

# Compute partition classes of minimize(trim(Y4))
Y4t = trim(Y4)
print("Trimmed 4-bit states count:", len(Y4t), "dropped:", sorted(set(Y4) - set(Y4t)))
states = sorted(Y4t)
part = {s: 0 for s in states}
nparts = 1
while True:
    sig = {}
    newpart = {}
    for s in states:
        key = (part[s], tuple(part[Y4t[s][l]] if l in Y4t[s] else -1 for l in (0, 1)))
        if key not in sig: sig[key] = len(sig)
        newpart[s] = sig[key]
    if len(sig) == nparts:
        part = newpart; break
    part, nparts = newpart, len(sig)

classes = {}
for s, p in part.items():
    classes.setdefault(p, []).append("".join(map(str, s)))
Y_min = {}
for s in states:
    p = part[s]
    if p not in Y_min:
        Y_min[p] = {l: part[t] for l, t in Y4t[s].items()}

print("Y minimized states (7) and their 4-bit suffix equivalence classes:")
for p in sorted(Y_min):
    # Also note what output pair (o1, o2) these suffixes produce
    outs = sorted({(Fout(int(w[0]), int(w[1]), int(w[2])), Fout(int(w[1]), int(w[2]), int(w[3]))) for w in classes[p]})
    print(f"  state {p}: suffixes={classes[p]}, (o1,o2)={outs}, transitions={Y_min[p]}")

# Verify Y_min against Psi empty!
# Wait: at depth k=0, psi[0]=0, psi[1]=1, psi[2], psi[3]:
# A BAD5 failure at K >= 0 checks psi[K..K+4] in BAD5.
# Walk Y4 on psi[0..] starting after psi[0..3] = (psi[0], psi[1], psi[2], psi[3]):
# Check full Y4 (untrimmed) vs Y_min (on reachable valid states):
# Even better: when inside Y, st tracks part[4-bit suffix]; after a BAD5 exit at k, we re-enter Y at the next position where suffix is in Y4t!
# Actually, to test Y_min cleanly on every position K >= 0 without gaps:
# Each 4-bit suffix s in Y4 has a well-defined equivalence class under Y4's future language (even 1101 has a valid future!).
# Let's check equivalence classes on ALL 16 4-bit states of Y4 directly (and compare with Y4t)!
part_all = {s: 0 for s in sorted(Y4)}
nparts_all = 1
while True:
    sig = {}
    newpart = {}
    for s in sorted(Y4):
        key = (part_all[s], tuple(part_all[Y4[s][l]] if l in Y4[s] else -1 for l in (0, 1)))
        if key not in sig: sig[key] = len(sig)
        newpart[s] = sig[key]
    if len(sig) == nparts_all:
        part_all = newpart; break
    part_all, nparts_all = newpart, len(sig)

print("Minimized Y4 (without left-trim) states:", len(set(part_all.values())))
Y_all_min = {}
for s in sorted(Y4):
    p = part_all[s]
    if p not in Y_all_min:
        Y_all_min[p] = {l: part_all[t] for l, t in Y4[s].items()}

u, psi, row1 = ground_truth(20000)
K_max = len(psi) - 1
occ_walk = []
st = part_all[(psi[0], psi[1], psi[2], psi[3])]
for k in range(4, K_max + 1):
    b = psi[k]
    if b not in Y_all_min[st]:
        occ_walk.append(k - 4)
        st = part_all[(psi[k - 3], psi[k - 2], psi[k - 1], psi[k])]
    else:
        st = Y_all_min[st][b]

occ_row1 = [k for k in range(0, K_max - 3) if (row1[k + 1], row1[k + 2], row1[k + 3]) == (0, 1, 0)]
print(f"\nWalk check up to depth {K_max}: occ_walk={len(occ_walk)}, occ_row1={len(occ_row1)}, exact_equal={occ_walk == occ_row1}")

out = {
    "Y_min_trimmed_states": len(Y_min),
    "Y_min_all_states": len(Y_all_min),
    "Y_classes": {str(p): classes[p] for p in sorted(Y_min)},
    "Y_transitions": {str(p): {str(l): t for l, t in Y_min[p].items()} for p in sorted(Y_min)},
    "walk_count": len(occ_walk),
    "row1_010_count": len(occ_row1),
    "exact_equal": (occ_walk == occ_row1),
}
(OUT / "Y_automaton_verified.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
