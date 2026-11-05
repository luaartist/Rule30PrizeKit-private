#!/usr/bin/env wolframscript
(* Independent Wolfram Language verification of:
   1. Two-convention 1-step vacuum shift identity and B = 274 clock window (1 <= s <= 145)
   2. Candidate 5B controlled defect-propagation study:
      - Psi(empty)[599] = 1, 326 black cells in 1..599
      - Single-defect period-7 control uHat and pure period-7 control uPer7
      - First departure at s = 153 (u) and k = 308 (Psi)
      - Sideways coalescence of s = 0 defect: Theta(!uHat)[k] == Theta(!uPer7)[k] for all k >= 7
      - Exact spatial period K = 728 of Theta(!uPer7)[k]
*)

rule30[l_, c_, r_] := BitXor[l, BitOr[c, r]];
altCol[t_] := If[EvenQ[t], 1, 0];

maxS = 800;
maxT = 2 * maxS + 20;

row = ConstantArray[0, maxT + 4];
row[[1]] = altCol[0];
rows = ConstantArray[0, {maxT + 1, maxT + 4}];
rows[[1]] = row;

Do[
  nxt = ConstantArray[0, maxT + 4];
  nxt[[1]] = altCol[t];
  nxt[[2]] = rule30[altCol[t - 1], row[[2]], row[[3]]];
  limit = Min[t + 2, maxT + 2];
  Do[
    nxt[[p + 1]] = rule30[row[[p]], row[[p + 1]], row[[p + 2]]],
    {p, 2, limit}
  ];
  row = nxt;
  rows[[t + 1]] = row,
  {t, 1, maxT}
];

(* u(s) for s = 0..maxS *)
uActual = Table[rows[[2 * s + 2, 2]], {s, 0, maxS}];
uHat = Join[{uActual[[1]]}, Table[uActual[[2 + Mod[s - 1, 7]]], {s, 1, maxS}]];
uPer7 = Table[uActual[[2 + Mod[s - 1, 7]]], {s, 0, maxS}];

mismatches1to145 = Select[Range[1, 145], uActual[[# + 1]] != uActual[[# + 8]] &];
Print["Mismatches in 1<=s<=145 for u(s+7)==u(s): ", mismatches1to145];
Print["s=0 mismatch: u(0)=", uActual[[1]], " vs u(7)=", uActual[[8]]];
Print["s=146 mismatch: u(146)=", uActual[[147]], " vs u(153)=", uActual[[154]]];
Print["Clock margin B = ", 2 * 151 + 2 - 2 * 1 - 4 * 7];

(* Sideways reconstruction Theta(!u) up to depth maxK = 1500 *)
reconstructTheta[uSeq_, maxK_] := Module[{c, maxTime, prevCol, currCol, theta, nxtLen, nxtCol},
  c = Flatten[Table[{1, 1 - uSeq[[s + 1]]}, {s, 0, Length[uSeq] - 1}]];
  maxTime = Length[c];
  prevCol = ConstantArray[0, maxTime];
  currCol = c;
  theta = ConstantArray[0, maxK];
  theta[[1]] = currCol[[1]];
  Do[
    nxtLen = Length[currCol] - 1;
    nxtCol = BitXor[ currCol[[2 ;; nxtLen + 1]], BitOr[currCol[[1 ;; nxtLen]], prevCol[[1 ;; nxtLen]]] ];
    theta[[k]] = nxtCol[[1]];
    prevCol = currCol[[1 ;; nxtLen]];
    currCol = nxtCol,
    {k, 2, maxK}
  ];
  theta
];

maxK = 1500;
psiActual = reconstructTheta[uActual, maxK];
psiHat = reconstructTheta[uHat, maxK];
psiPer7 = reconstructTheta[uPer7, maxK];

Print["Psi(empty)[599] = ", psiActual[[599]]];
Print["Black counts in 1..599 (actual, uHat, uPer7): ",
  {Total[psiActual[[1 ;; 599]]], Total[psiHat[[1 ;; 599]]], Total[psiPer7[[1 ;; 599]]]}];

firstUDiff = First[Select[Range[0, maxS], uActual[[# + 1]] != uHat[[# + 1]] &]];
firstPsiDiff = First[Select[Range[1, maxK], psiActual[[#]] != psiHat[[#]] &]];
Print["First u departure (0-indexed s): ", firstUDiff, " values=", {uActual[[firstUDiff + 1]], uHat[[firstUDiff + 1]]}];
Print["First Psi departure (depth k): ", firstPsiDiff, " values=", {psiActual[[firstPsiDiff]], psiHat[[firstPsiDiff]]}];

hatPer7Diffs = Select[Range[1, maxK], psiHat[[#]] != psiPer7[[#]] &];
Print["Depths k in 1..1500 where Theta(!uHat)[k] != Theta(!uPer7)[k]: ", hatPer7Diffs];

period728Ok = AllTrue[Range[1, maxK - 728], psiPer7[[# + 728]] == psiPer7[[#]] &];
Print["Exact spatial period 728 of Theta(!uPer7) across k in 1..", maxK - 728, ": ", period728Ok];
