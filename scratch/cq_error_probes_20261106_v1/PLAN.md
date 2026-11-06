# CQ error probes — plan

Object: `Rule30Prize.center` (`lean/Ruliology/CellularAutomata/Rule30Prize.lean:35`),
`Problem1 := ¬ EventuallyPeriodic center`,
`EventuallyPeriodic f := ∃ T P, 0 < P ∧ ∀ t, T ≤ t → f (t+P) = f t`.

Not attempting a proof. Building probes that (a) certify *finite* statements with explicit
witnesses, (b) measure the *residual* of each proof route as a number with an error bar,
(c) connect to the kernel-checked artifacts already in the repo, and (d) state exactly what
none of them establish.

- S0 generator: bitset rows, `r = (r<<1) ^ (r | (r>>1))`, seed `1<<K`, read bit K.
  Identical to `Rule30Window.stepRow`/`row`/`centerLoop`.
- S1 connector: bit-for-bit equality with the kernel literal `centerBits` (N=16384), and
  reproduce `witnessCheck = true` (the existing theorem's content).
- S2 connector: reproduce the Wolfram-verified [300,500] statistics used by all prior arms.
- S3 probe: period-falsification frontier. Per P, the last mismatch index L(P) refutes every
  transient T <= L(P) with a single witness; report survivors and the exact frontier.
- S3b probe: the same frontier on several columns, read through Jen (at most one column can be
  eventually periodic), so the report bounds where a periodic tail could hide.
- S4 probe: certified lower bound on period+preperiod via factor complexity (p(n) <= P+T).
- S5 probe: longest locally-consistent run per period (the "decoy" length a local argument
  must exceed).
- S6 probe: exact nonlinearity residual. Rule30 = Rule150 xor (a_i and a_{i+1}), so the
  centre recursion's linear-prediction error rate is the density of c_t and x_t(1).
- S7 probe: occurrence gaps for words in the centre column and patterns in rows.
- S8: certificate JSON + explicit list of what is not established.
- S9 adaptor: --trace FILE runs the identical frontier + counting probes on an exported symbol
  sequence, for objects not constructible here (the CQ01Empty / Q01Gap column-1 gap trace).
  Self-checked against the bit-based probe on a shared prefix.

Built as specified; two convention bugs were caught by the checks (row-pattern mask seeded with
the row; bit_string ignoring its length argument) and are now guarded on every run.

