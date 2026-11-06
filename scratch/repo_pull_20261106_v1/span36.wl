(* span36.wl -- is R(36,2s+1) in span{1,u}, span{1,u,q}, or only span{1,u,q,p}? *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];
X = BitXor;

S = 60000; SMAX = S - 25; S0 = 160;
u = buildU[S];
aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
Wr[1] = FromDigits[Reverse[aBits], 2]; Wr[0] = 0;
Do[Wr[k + 2] = X[BitShiftRight[Wr[k + 1], 1], BitOr[Wr[k + 1], Wr[k]]], {k, 0, 40}];

DMAX = 24;
feat[pfx_, s_] := Switch[pfx,
   "one", {1},
   "u", Table[u[[s + d + 1]], {d, 0, DMAX}],
   "q", Table[u[[s + d + 1]] u[[s + d + 4]], {d, 0, DMAX}],
   "p", Table[u[[s + d + 1]] u[[s + d + 12]], {d, 0, DMAX}]];
build[pfxs_, s_] := Join @@ (feat[#, s] & /@ pfxs);
target[s_, k_, par_] := BitGet[Wr[k], If[par == "e", 2 s, 2 s + 1]];

consistentQ[pfxs_, k_, par_, nrows_] := Module[{rows, A, b, aug, rr, nc},
   rows = Range[S0, S0 + nrows - 1];
   A = Table[build[pfxs, s], {s, rows}];
   b = Table[target[s, k, par], {s, rows}];
   aug = Transpose[Join[Transpose[A], {b}]];
   rr = RowReduce[aug, Modulus -> 2];
   nc = Length[First[aug]];
   ! AnyTrue[rr, (#[[nc]] == 1 && Total[Most[#]] == 0) &]];

Print["=== where is R(36,2s+1) ?  (|d| <= ", DMAX, ") ==="];
Scan[(pt[{StringRiffle[#, "+"], If[consistentQ[#, 36, "o", 400], "IN SPAN", "NOT in span"]}]) &,
  {{"one"}, {"one", "u"}, {"one", "u", "q"}, {"one", "u", "q", "p"}}];

Print[""];
Print["=== control: the same spans for R(36,2s) ==="];
Scan[(pt[{StringRiffle[#, "+"], If[consistentQ[#, 36, "e", 400], "IN SPAN", "NOT in span"]}]) &,
  {{"one", "u", "q"}, {"one", "u", "q", "p"}}];

Print[""];
Print["=== and for a few other depths, odd column ==="];
Do[pt[{k, "u+q", If[consistentQ[{"one", "u", "q"}, k, "o", 400], "IN", "NOT"],
    "u+q+p", If[consistentQ[{"one", "u", "q", "p"}, k, "o", 400], "IN", "NOT"]}],
  {k, {30, 34, 35, 36, 37, 38}}];