#!/usr/bin/env python3
"""gapseq2.py -- step 4, run for real. Correct object (the TRACE, not the centre column),
sufficient horizon (N_init = 700 so u reaches s = 348), then measure the GAP LANGUAGE.

Object: u_empty from the trace definition
    row_0 = [altCol 0] ++ [false]*(N-1) ;  step: nxt[0] = altCol(t+1) = ((t+1) even)
                                             nxt[1:] = rule across triples
    u(s) = trace[2s+1] ,  trace[t] = row[1] at step t
Validated against 6 known checkpoints before any measurement is reported.
"""
N_init, T = 2400, 2400
row = [True] + [False]*(N_init - 1)
tr = []
for t in range(T + 1):
    tr.append(row[1] if len(row) > 1 else None)
    if len(row) < 3: break
    nxt = [((t + 1) % 2 == 0)] + [row[i] ^ (1 if (row[i+1] or row[i+2]) else 0)
                                 for i in range(len(row) - 2)]
    row = nxt
u = []
for s in range(1300):
    v = tr[2*s+1] if 2*s+1 < len(tr) else None
    if v is None: break
    u.append(bool(v))
print(f"u_empty horizon: {len(u)} symbols (s = 0..{len(u)-1})")

exp = {0: 1, 1: 0, 2: 0, 146: 1, 151: 1, 153: 0, 154: 1, 157: 1}
ok = [(k, int(u[k]), v) for k, v in exp.items() if k < len(u)]
print("checkpoints:", [f"{k}:{m}{'=' if m==v else '!='}{v}" for k, m, v in ok],
      f"-> {sum(1 for _,m,v in ok if m==v)}/{len(ok)} match")
if any(m != v for _, m, v in ok):
    raise SystemExit("object invalid, not measuring")

pos = [i for i, v in enumerate(u) if v]
gaps = [(pos[i], pos[i+1] - pos[i]) for i in range(len(pos) - 1)]
print(f"\nblack symbols {len(pos)} of {len(u)}  ({len(pos)/len(u):.4f})")
pre = [g for p, g in gaps if p < 146]
post = [(p, g) for p, g in gaps if p >= 146]
print(f"pre-onset  alphabet {sorted(set(pre))}  counts { {g: pre.count(g) for g in sorted(set(pre))} }")
print(f"post-onset alphabet {sorted(set(g for _,g in post))}  "
      f"counts { {g: sum(1 for _,x in post if x==g) for g in sorted(set(g for _,g in post))} }")

gs = [g for _, g in post]
if set(gs) <= {3, 5}:
    print(f"\ngap sequence over {{3,5}}, length {len(gs)}: threes {gs.count(3)}, fives {gs.count(5)}")
    print("  " + "".join('3' if g == 3 else '5' for g in gs))

    print("\nG1  factor complexity of the GAP sequence (the Morse-Hedlund object):")
    prev = None
    for n in range(1, 21):
        f = len({tuple(gs[i:i+n]) for i in range(len(gs) - n + 1)})
        print(f"    n={n:2d}  p(n)={f:3d}   ceiling 2^n={2**n:5d}   p(n)/n={f/n:5.2f}"
              f"   {'<= n' if f <= n else '> n'}")
        prev = f

    print("\nG2  smallest period of the gap sequence:")
    per = None
    for p in range(1, 400):
        if all(gs[i] == gs[i+p] for i in range(len(gs) - p)):
            per = p; break
    print(f"    {per if per else 'none up to 99'}")

    print("\nG3  order-1 transition census over {3,5}^2:")
    from collections import Counter
    c = Counter(zip(gs, gs[1:]))
    tot = sum(c.values())
    for k in [(3,3),(3,5),(5,3),(5,5)]:
        print(f"    {k}: {c.get(k,0):4d}  ({c.get(k,0)/tot:.4f})")
    print(f"    {'finite-type order 1' if len(c)==4 else 'RESTRICTED: ' + str(sorted(c))}")

    print("\nG4  does the gap sequence show the {2,1}-vs-{1,2} alternation? (last 40 gaps)")
    print("    " + "".join('3' if g == 3 else '5' for g in gs[-40:]))

    print("\nG5  same measurement on u's OWN bits after onset, for contrast:")
    ub = [int(v) for v in u[146:]]
    for n in (4, 6, 8, 10):
        f = len({tuple(ub[i:i+n]) for i in range(len(ub) - n + 1)})
        print(f"    u bits n={n:2d}: p(n)={f:3d}  p(n)/n={f/n:.2f}")
else:
    print(f"\nABORT: post-onset alphabet {sorted(set(gs))} is not a subset of {{3,5}}")
