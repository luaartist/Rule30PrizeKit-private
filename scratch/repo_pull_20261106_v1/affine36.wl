(* affine36.wl -- exact affine form of R(k, 2s+1) over GF(2) in {1, u_{s+d}}. *)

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
featRow[s_] := Join[{1}, Table[u[[s + d + 1]], {d, 0, DMAX}]];
getX[k_, par_] := Module[{rows, A, b, sol},
   rows = Table[S0 + j, {j, 0, SMAX - S0, 149}];     (* spread over the whole range *)
   A = Table[featRow[s], {s, rows}];
   b = Table[BitGet[Wr[k], If[par == "e", 2 s, 2 s + 1]], {s, rows}];
   sol = Quiet[LinearSolve[A, b, Modulus -> 2]];
   If[Head[sol] === LinearSolve, Missing[], Mod[sol, 2]]];

nm[Xv_] := StringRiffle[If[# == 1, "1", "u_{s+" <> ToString[# - 2] <> "}"] & /@
    Select[Range[Length[Xv]], Xv[[#]] == 1 &], " + "];

V4 = FromDigits[Reverse[u], 4];
Vso[d_] := BitShiftLeft[BitShiftRight[V4, 2 d], 1];
OM = BitShiftLeft[(4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3, 1];
Om[d_] := If[d == -1, OM, Vso[d]];
verify[Xv_, k_] := Fold[X, Om[Xv[[1]] - 2],
   Table[If[Xv[[d + 2]] == 1, Vso[d], 0], {d, 0, DMAX}]] //
   (DigitCount[BitAnd[X[Wr[k], #], OM], 2, 1] &);

Print["=== R(36, 2s+1) affine extraction ==="];
X36 = getX[36, "o"];
If[X36 === Missing[], Print["  not affine at this DMAX"],
  Print["  R(36,2s+1) = ", nm[X36]];
  pt[{"  full-range mismatches (expect 0)", verify[X36, 36]}]];

Print[""];
Print["=== odd-depth affine forms ==="];
Do[Module[{Xk = getX[k, "o"]},
   pt[{k, If[Xk === Missing[], "NOT affine", nm[Xk]],
     If[Xk === Missing[], "-", verify[Xk, k]]}]],
  {k, {20, 24, 30, 34, 35, 36, 37, 38}}];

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
(* RREF over GF(2); returns the solution vector with free vars = 0 *)
gauss[Aug_] := Module[{M = Aug, m, n, r = 1, piv = {}, x},
   m = Length[M]; n = Length[M[[1]]] - 1;
   Do[Module[{row = Select[Range[r, m], M[[#]][[c]] == 1 &]},
      If[row =!= {},
        Module[{rr = First[row], tmp},
          tmp = M[[r]]; M[[r]] = M[[rr]]; M[[rr]] = tmp;
          Do[If[i != r && M[[i]][[c]] == 1, M[[i]] = Mod[M[[i]] + M[[r]], 2]],
            {i, 1, m}];
          AppendTo[piv, {r, c}]; r++]],
      {c, 1, n}];
   x = Table[0, {n}];
   Do[x[[pc[[2]]]] = M[[pc[[1]], n + 1]], {pc, piv}];
   {x, M, piv}];

solveIt[k_, par_] := Module[{rows, A, b, aug, res, xc, rr, M, nc, inconsistent},
   rows = Range[S0, S0 + 399];
   A = Table[Join[{1}, Table[u[[s + d + 1]], {d, 0, DMAX}]], {s, rows}];
   b = Table[BitGet[Wr[k], If[par == "e", 2 s, 2 s + 1]], {s, rows}];
   aug = Join[A, Transpose[{b}], 2];
   res = gauss[aug];
   xc = res[[1]]; M = res[[2]]; nc = DMAX + 2;
   inconsistent = AnyTrue[M, (#[[nc]] == 1 && Total[#[[1 ;; nc - 1]]] == 0) &];
   {xc, inconsistent}];

Print["=== exact affine form of R(36,2s+1) ==="];
{X36, bad36} = solveIt[36, "o"];
pt[{"inconsistent?", bad36}];
terms = Select[Range[Length[X36]], X36[[#]] == 1 &];
names = If[# == 1, "1", "u_{s+" <> ToString[# - 2] <> "}"] & /@ terms;
Print["  R(36,2s+1) = ", StringRiffle[names, " + "]];

(* bit-parallel verification over the full range *)
V4 = FromDigits[Reverse[u], 4];
Vso[d_] := BitShiftLeft[BitShiftRight[V4, 2 d], 1];
OM = BitShiftLeft[(4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3, 1];
rhsOf[xc_] := Fold[X, If[xc[[1]] == 1, OM, 0],
   Table[If[xc[[d + 2]] == 1, Vso[d], 0], {d, 0, DMAX}]];
pt[{"full-range mismatches (expect 0)",
  DigitCount[BitAnd[X[Wr[36], rhsOf[X36]], OM], 2, 1]}];

Print[""];
Print["=== the same extraction for other odd depths ==="];
Do[Module[{Xk, bk, nm},
    {Xk, bk} = solveIt[k, "o"];
    nm = If[# == 1, "1", "u_{s+" <> ToString[# - 2] <> "}"] & /@
      Select[Range[Length[Xk]], Xk[[#]] == 1 &];
    pt[{k, If[bk, "NOT affine", "affine"], StringRiffle[nm, " + "]}],
    {k, {20, 24, 30, 34, 35, 36, 37, 38}}];