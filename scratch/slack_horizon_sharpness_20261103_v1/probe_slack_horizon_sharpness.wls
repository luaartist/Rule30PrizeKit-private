(* Exact Wolfram Language cross-verification of Slack-Horizon Sharpness *)
ca = CellularAutomaton[30, {{1}, 0}, 200];
cell[t_, p_] := If[Abs[p] > t, 0, ca[[t + 1, 200 + 1 + p]]];

refineStep[w_, pool_] := Module[{tr, fa},
  tr = Select[pool, cell[#, -(w + 1)] == 1 &];
  fa = Select[pool, cell[#, -(w + 1)] == 0 &];
  If[Length[fa] <= Length[tr], tr, fa]
];

runPool[t0_, p_, k_] := Module[{l0 = Table[t0 + m*p, {m, 0, k - 1}], u, wMax, traj, first1W, jStar, lastPair},
  u = Last[l0];
  wMax = u - 25;
  traj = FoldList[refineStep[#2, #1] &, l0, Range[0, wMax - 1]];
  first1W = FirstPosition[Length /@ traj, 1][[1]] - 1;
  jStar = first1W - 1;
  lastPair = traj[[jStar + 1]];
  <|
    "t0" -> t0, "P" -> p, "K" -> k, "U" -> u, "U_minus_25" -> wMax,
    "j_star" -> jStar, "first_1_W" -> first1W,
    "k_star" -> (wMax - jStar),
    "len_at_k_P" -> Length[traj[[wMax - p + 1]]],
    "last_pair" -> lastPair,
    "u_minus_j_star" -> (Last[lastPair] - jStar)
  |>
];

configs = {{54, 3, 4}, {54, 3, 8}, {54, 3, 16}, {54, 4, 8}, {54, 5, 8}, {54, 6, 8}, {54, 7, 8}, {54, 8, 8}, {54, 10, 8}, {54, 12, 8}};
res = Apply[runPool, configs, {1}];
Do[Print[r], {r, res}];
