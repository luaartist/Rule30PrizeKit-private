# From a local identity to an unbounded occurrence theorem — plan

The identity (`ORACLE.md`): with `a,b,c,d = x_t(-2..+1)`,
`Y_t ⟺ c=0 ∧ b=1−a ∧ d=a ⟺ (a,b,c,d) ∈ {0100, 1001}`, `x_t(+2)` cancelling.
It is a *window predicate on row t*, so any "returns" statement about it is a statement about rows.
That is the deflation, and this file takes it seriously instead of around it.

Route: the left edge is rigid. From `Rule30Jen`:
  `cell_eq_false_of_lt : p < -(t:Int) → cell t p = false`
  `cell_left_edge      : cell t (-(t:Int)) = true`
Anchor the frame to the edge: `D_t(d) := cell t (d − t)`, so `d` is the offset from the leftmost
black cell. Then `D_t(d) = false` for `d < 0`, and

  `D_{t+1}(d) = rule (D_t(d−2)) (D_t(d−1)) (D_t(d))`

an autonomous recursion — no `t` on the right. So the edge window `(D_t(0..D))` is a deterministic
orbit in a finite set `{0,1}^{D+1}`. Pigeonhole (the lemma `Rule30Jen.pigeonhole` is already in the
repo, and `between_periodic` uses the same technique) makes it **eventually periodic in t**.

Corollary: for a word `W` and a fixed offset `d`, "row t has W at offset d" is eventually periodic in
t. If it holds once beyond the preperiod, it holds infinitely often. That is an unbounded occurrence
theorem, obtained from the local identity, about the row object.

Limits to state precisely:
- fixed `d` only. The centre column sits at offset `d = t`, which grows, so no fixed-`D` argument
  reaches it. This gives infinitely many rows containing the word, NOT infinitely many `Y_t = 1`.
- the preperiod `T_D` is what decides how deep the argument reaches per unit of data. Measure it.

Steps: (0) edge recursion vs full lattice connector; (1) `T_D`, `P_D` for `D ≤ 256`; (2) which 4-cell
words occur in the eventual edge cycle; (3) growth of `T_D`, `P_D` in `D`; (4) certificate + write-up.
