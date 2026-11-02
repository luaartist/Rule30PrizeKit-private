(* Independent Wolfram cross-check of survivor_sat.py.
   reconLeft (Lean def), survival for stages 0..S-1, M = 2n + Delta.
   Prints max surviving stage via SatisfiableQ for a table of (Delta, n). *)
ClearAll[recon, a, survives, maxStage];
recon[aa_, 0, r_] := EvenQ[r];
recon[aa_, 1, r_] := If[EvenQ[r], True, Not[aa[Floor[r/2]]]];
recon[aa_, d_Integer, r_Integer] := recon[aa, d, r] = Module[{p, q, w},
  p = recon[aa, d - 1, r + 1]; q = recon[aa, d - 1, r]; w = recon[aa, d - 2, r];
  Xor[p, Or[q, w]]];
aa[i_Integer] := If[i < nn, False, a[i]];

survives[delta_, n_, S_] := Module[{M = 2 n + delta, cons, vars, gm, fo},
  ClearAll[recon]; (* reset memo *)
  recon[x_, 0, r_] := EvenQ[r];
  recon[x_, 1, r_] := If[EvenQ[r], True, Not[x[Floor[r/2]]]];
  recon[x_, d_Integer, r_Integer] := recon[x, d, r] = Xor[recon[x, d - 1, r + 1], Or[recon[x, d - 1, r], recon[x, d - 2, r]]];
  nn = n;
  cons = Table[recon[aa, M + s, s + j], {s, 0, S - 1}, {j, 0, 1}] // Flatten;
  fo = And[a[n], Not[a[n + 1]]];
  vars = Union@Cases[{cons}, a[_], Infinity];
  hi = If[vars === {}, n, Max[vars[[All, 1]]]];
  gm = And @@ Table[Not[And[aa[i], aa[i + 1]]], {i, n, hi + 1}];
  SatisfiableQ[And[And @@ cons, fo, gm]]
];
maxStage[delta_, n_, Smax_] := Module[{s = 0},
  While[s < Smax && survives[delta, n, s + 1], s++]; s];

tests = {{5, 7}, {5, 2}, {5, 3}, {6, 2}, {7, 10}, {8, 4}, {9, 6}, {10, 16}, {11, 3}, {9, 2}, {8, 7}};
Do[Print["Delta=", t[[1]], " n=", t[[2]], " maxStage=", maxStage[t[[1]], t[[2]], 16]], {t, tests}];
