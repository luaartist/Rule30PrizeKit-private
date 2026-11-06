(* sec2.wl -- does Span(1, u, q_0, p_0..p_12) clear k = 29..38 ?
   Cheap island-position scan (no Select/AnyTrue); reduced row count.            *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];
X = BitXor;

S = 20000; SMAX = S - 35; S0 = 170;
u = buildU[S];
aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
Wr[1] = FromDigits[Reverse[aBits], 2]; Wr[0] = 0;
Do[Wr[k + 2] = X[BitShiftRight[Wr[k + 1], 1], BitOr[Wr[k + 1], Wr[k]]], {k, 0, 38}];

DMAX = 26; PMAX = 12;
pos = {};
Do[If[u[[s + 1]] == 1 && u[[s + 12]] == 1, AppendTo[pos, s]], {s, S0, SMAX}];
Print["island positions (p_s = 1) in range: ", Length[pos]];
rowP = Flatten[Table[pos - d, {d, 0, PMAX}]];
rowP = Select[rowP, S0 <= # <= SMAX &];
grid = Table[S0 + j, {j, 0, SMAX - S0, 251}];
rows = Union[grid, rowP];
Print["rows used: ", Length[rows], "  rank of A will be printed below"];

V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
Vso[d_] := BitShiftLeft[Vs[d], 1];
EMa = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;
OMa = BitShiftLeft[EMa, 1];
QE = BitAnd[Vs[0], Vs[3]];
QO = BitAnd[Vso[0], Vso[3]];
PE[d_] := BitAnd[BitShiftRight[V4, 2 d], BitShiftRight[V4, 2 (d + 11)]];
PO[d_] := BitShiftLeft[PE[d], 1];

frQP[s_] := Join[{1}, Table[u[[s + d + 1]], {d, 0, DMAX}],
   {u[[s + 1]] u[[s + 4]]},
   Table[u[[s + d + 1]] u[[s + d + 12]], {d, 0, PMAX}]];

testQP[k_, par_] := Module[{A, b, aug, rA, rAug, sol, rhs, mk, ff, pv, qv},
   ff[d_] := If[par === "e", Vs[d], Vso[d]];
   pv[d_] := If[par === "e", PE[d], PO[d]];
   mk = If[par === "e", EMa, OMa];
   qv = If[par === "e", QE, QO];
   A = Table[frQP[s], {s, rows}];
   b = Table[BitGet[Wr[k], If[par === "e", 2 s, 2 s + 1]], {s, rows}];
   aug = Join[A, Transpose[{b}], 2];
   rA = MatrixRank[A, Modulus -> 2]; rAug = MatrixRank[aug, Modulus -> 2];
   If[rAug > rA, Return["NOT"]];
   sol = Quiet[LinearSolve[A, b, Modulus -> 2]];
   If[Head[sol] === LinearSolve, Return["in-span(no-solve)"]];
   sol = Mod[sol, 2];
   rhs = Fold[X, If[sol[[1]] == 1, mk, 0],
     Table[If[sol[[d + 2]] == 1, ff[d], 0], {d, 0, DMAX}]];
   If[sol[[DMAX + 3]] == 1, rhs = X[rhs, qv]];
   Do[If[sol[[DMAX + 4 + d]] == 1, rhs = X[rhs, pv[d]]], {d, 0, PMAX}];
   {rA, Length[First[A]], DigitCount[BitAnd[X[BitAnd[Wr[k], mk], rhs], mk], 2, 1]}];

Print[""];
Print["=== k = 29..38 in Span(1, u_0..26, q_0, p_0..12)  [rank(A) / #cols / mismatches] ==="];
pt[{"k", "even", "odd"}];
Do[pt[{k, testQP[k, "e"], testQP[k, "o"]}], {k, 29, 38}];