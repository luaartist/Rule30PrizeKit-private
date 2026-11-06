(* plusp.wl -- is R(k,2s+1) + p_{s+d} affine in u, for which d and k? *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];
X = BitXor;

S = 60000; SMAX = S - 30; S0 = 160;
u = buildU[S];
aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
Wr[1] = FromDigits[Reverse[aBits], 2]; Wr[0] = 0;
Do[Wr[k + 2] = X[BitShiftRight[Wr[k + 1], 1], BitOr[Wr[k + 1], Wr[k]]], {k, 0, 44}];

DMAX = 26;
V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
Vso[d_] := BitShiftLeft[Vs[d], 1];
Pso[d_] := BitAnd[Vso[d], Vso[d + 11]];
EMa = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;
OMa = BitShiftLeft[EMa, 1];
featRow[s_] := Join[{1}, Table[u[[s + d + 1]], {d, 0, DMAX}]];
nm[Xv_] := StringRiffle[If[# == 1, "1", "u+" <> ToString[# - 2]] & /@
    Select[Range[Length[Xv]], Xv[[#]] == 1 &], " "];

testP[k_, dP_] := Module[{tgt, rows, A, b, aug, rA, rAug, sol, rhs},
   tgt[s_] := X[BitGet[Wr[k], 2 s + 1], If[dP < 0, 0, u[[s + dP + 1]] u[[s + dP + 12]]]];
   rows = Table[S0 + j, {j, 0, SMAX - S0, 61}];
   A = Table[featRow[s], {s, rows}];
   b = Table[tgt[s], {s, rows}];
   aug = Join[A, Transpose[{b}], 2];
   rA = MatrixRank[A, Modulus -> 2]; rAug = MatrixRank[aug, Modulus -> 2];
   If[rAug > rA, Return[{"NOT", "-"}]];
   sol = Mod[Quiet[LinearSolve[A, b, Modulus -> 2]], 2];
   If[Head[sol] === LinearSolve, Return[{"NOT", "-"}]];
   rhs = Fold[X, If[sol[[1]] == 1, OMa, 0],
     Table[If[sol[[d + 2]] == 1, Vso[d], 0], {d, 0, DMAX}]];
   chk = X[BitAnd[Wr[k], OMa], If[dP < 0, 0, Pso[dP]]];
   {DigitCount[BitAnd[X[chk, rhs], OMa], 2, 1], nm[sol]}];

Print["=== R(k,2s+1) + p_{s+d} : is the RESULT affine in u? ==="];
pt[{"k", "dP", "mismatches", "affine form"}];
Do[Module[{r = testP[k, dP]},
    If[r[[1]] === 0, pt[{k, dP, 0, r[[2]]}]]],
  {k, {35, 36, 37, 38}}, {dP, {-1, 0, 1, 2, 3, 4, 5, 6, 7, 8}}];
Print["  (rows shown only where mismatches = 0)"];