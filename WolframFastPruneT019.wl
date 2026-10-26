ClearAll[a, gmReduce, r30InvPoly, colGM];
r30InvPoly[nextX_, currX_, rightX_] := PolynomialMod[Expand[nextX + currX + rightX + currX*rightX], 2];
varsA = Table[a[k], {k, 0, 16}];
fullIdeal = GroebnerBasis[Join[Map[#^2 + # &, varsA], Table[a[k]*a[k + 1], {k, 0, 15}]], varsA, Modulus -> 2];
gmReduce[expr_] := PolynomialMod[Last[PolynomialReduce[Expand[expr], fullIdeal, varsA, Modulus -> 2]], 2];
colGM[0, t_Integer] := If[EvenQ[t], 1, 0];
colGM[-1, t_Integer] := If[EvenQ[t], 1, 1 + a[(t - 1)/2]];
For[m = 2, m <= 26, m++,
  For[t = 0, t <= 35 - m, t++,
    colGM[-m, t] = gmReduce[r30InvPoly[colGM[-(m - 1), t + 1], colGM[-(m - 1), t], colGM[-(m - 2), t]]];
  ];
];

gmNo5Z14 = Select[
  Tuples[{0, 1}, 14],
  FreeQ[Partition[#, 2, 1], {1, 1}] && FreeQ[Partition[#, 5, 1], {0, 0, 0, 0, 0}] &
];
rulesNo5Z14 = Map[Thread[Table[a[k], {k, 1, 14}] -> #] &, gmNo5Z14];

For[mLim = 24, mLim <= 26, mLim++,
  cands = {};
  For[tau = 0, tau <= mLim - 19, tau++,
    pD = gmReduce[1 + colGM[-(19 + tau), tau]];
    If[Max[Cases[Variables[pD], a[j_] :> j, Infinity] /. (-Infinity -> 0)] <= 14,
      AppendTo[cands, {"NOT_DIAG[tau=" <> ToString[tau] <> ", m=" <> ToString[19 + tau] <> "]", pD}];
    ];
    For[m = 19 + tau + 1, m <= mLim, m++,
      pV = gmReduce[colGM[-m, tau]];
      If[Max[Cases[Variables[pV], a[j_] :> j, Infinity] /. (-Infinity -> 0)] <= 14,
        AppendTo[cands, {"VAC[tau=" <> ToString[tau] <> ", m=" <> ToString[m] <> "]", pV}];
      ];
    ];
  ];
  vecs = Map[Mod[#[[2]] /. rulesNo5Z14, 2] &, cands];
  surv = Position[Total[vecs], 0];
  Print["mLim = ", mLim, " (GM + No5Z on a1..a14): cands = ", Length[cands], ", surviving = ", Length[surv]];
  If[Length[surv] == 0,
    (* Greedy set cover: pick literal that kills the most remaining states at each step! *)
    rem = Range[Length[gmNo5Z14]];
    chosen = {};
    While[Length[rem] > 0,
      bestIdx = First[Ordering[Map[Total[vecs[[#, rem]]] &, Range[Length[cands]]], -1]];
      AppendTo[chosen, bestIdx];
      rem = Select[rem, vecs[[bestIdx, #]] == 0 &];
    ];
    Print["  GREEDY COVER (", Length[chosen], " lits, vars=",
          Union[Flatten[Map[Variables, cands[[chosen, 2]]]]], "): ", cands[[chosen, 1]]];
  ,
    Print["  Surviving states count = ", Length[surv], ", first 4 = ", Take[Extract[gmNo5Z14, surv], UpTo[4]]];
  ];
];
