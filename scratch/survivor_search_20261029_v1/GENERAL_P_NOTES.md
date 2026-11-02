# General-period / breeder / killer-invariant experiment (local, 2026-10-29)

Files: `generalp.py` (engine+SAT), `breeder.py`, `sweep_P.py` (-> `sweep_P_results.json`), `killer.py` (-> `killer_report.json`).

## Validation (all pass)
- Bitwise engine == Lean `reconLeft` on 300 random carriers (P=2, odd mode): 0 violations.
- Column recursion == forward Rule 30 on random finite-left rows, P up to 16 style patterns: 0 violations.
- SAT models pass bitwise survival; P=2 general SAT == old `survivor_sat.py` (no lead-zero shortcut used in the new one, so this also re-checks the Lean lead-zero lemma on tested cases).

## Definitions that are MINE, not Lean's
For P != 2 the survival predicate (`C[M+s](s)=C[M+s](s+1)=1`, M=2n+Delta, carrier dense on column +1, Golden-Mean over consecutive times) is a *defined analogue*. Nothing in Lean says it is the right frame for P=3,4,... (ether/wall structure differs). Sweep capped at S=16; many P>=5 sparse-col0 cases hit the cap, so those depths are lower bounds.

## Results
- Breeder (5-stage Mutagen-shaped GA) matched SAT truth on every config tried (9, 4, 0, 0, 2, 1). Survival is prefix-monotone so SAT/DFS is exact; GA adds nothing but is a valid sanity tool.
- UNSAT cores at S*+1: 6-33 stage constraints (median 16): not tiny, so no single local conflict.
- Death cell: 44/75 deaths are stage-j0 cell with triad (p,q,r)=(1,1,0). Exact algebra (0/1085 violations): given stage s-1 holds, q=1 is forced, so cell j0 of stage s = NOT p, p = C[M+s-1](s+1). Uniform across all P, Delta: tautological consequence of the rule + stage definition, not a discovery.
- Trees/forests on a 4x6 window predict survival of +2/+3 more stages at 0.85-1.0 balanced accuracy on held-out P and Delta. CAUTION: the window contains the local light-cone parents of those cells, so this is largely rule-determined and is NOT evidence of a deep uniform invariant. A proper test needs features strictly outside the cone of the predicted cells.
