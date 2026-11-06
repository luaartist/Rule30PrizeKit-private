(* canonical_audit.wl -- (1) rank(A) vs #columns (canonical uniqueness);
   (2) exact u-span and p-span per (k, parity) for k = 1..46.                        *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];
X = BitXor;

S = 30000; SMAX = S - 40; S0 = 170;
u = buildU[S];
aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
Wr[1] = FromDigits[Reverse[aBits], 2]; Wr[0] = 0;
Do[Wr[k + 2] = X[BitShiftRight[Wr[k + 1], 1], BitOr[Wr[k + 1], Wr[k]]], {k, 0, 46}];

DMAX = 30; NP = 16;
posP = {};
Do[If[u[[s + 1]] == 1 && u[[s + 12]] == 1, AppendTo[posP, s]], {s, S0, SMAX}];
grid = Table[S0 + j, {j, 0, SMAX - S0, 349}];
rowP = Select[Flatten[Table[posP - d, {d, 0, NP}]], S0 <= # <= SMAX &];
rows = Union[grid, rowP];

frow[s_] := Join[{1}, Table[u[[s + d + 1]], {d, 0, DMAX}],
   {u[[s + 1]] u[[s + 4]]}, Table[u[[s + d + 1]] u[[s + d + 12]], {d, 0, NP}]];
A = Table[frow[s], {s, rows}];
nCols = Dimensions[A][[2]];
rkA = MatrixRank[A, Modulus -> 2];

pt[{"rows", Length[rows], "columns", nCols, "rank(A)", rkA,
  "nullspace dim", nCols - rkA}];

V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
Vso[d_] := BitShiftLeft[Vs[d], 1];
EMa = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;
OMa = BitShiftLeft[EMa, 1];

one[k_, par_] := Module[{b, sol, mk, ff, rhs, uIdx, qBit, pIdx, mism, nb},
   ff[d_] := If[par === "e", Vs[d], Vso[d]];
   mk = If[par === "e", EMa, OMa];
   nb = DMAX + 2;
   b = Table[BitGet[Wr[k], If[par === "e", 2 s, 2 s + 1]], {s, rows}];
   sol = Quiet[LinearSolve[A, b, Modulus -> 2]];
   If[Head[sol] === LinearSolve, Return[{"-", "-", "-", "-", "-", "NOT"}]];
   sol = Mod[sol, 2];
   uIdx = Flatten[Position[sol[[2 ;; nb]], 1]] - 1;
   qBit = sol[[nb + 1]];
   pIdx = Flatten[Position[sol[[nb + 2 ;; nCols]], 1]] - 1;
   rhs = Fold[X, If[sol[[1]] == 1, mk, 0],
     Table[If[sol[[d + 2]] == 1, ff[d], 0], {d, 0, DMAX}]];
   If[qBit == 1, rhs = X[rhs, BitAnd[ff[0], ff[3]]]];
   Do[If[sol[[nb + 2 + d]] == 1, rhs = X[rhs, BitAnd[ff[d], ff[d + 11]]]], {d, 0, NP}];
   mism = DigitCount[BitAnd[X[BitAnd[Wr[k], mk], rhs], mk], 2, 1];
   {If[uIdx === {}, "-", Min[uIdx]], If[uIdx === {}, "-", Max[uIdx]],
    If[uIdx === {}, 0, Max[uIdx] - Min[uIdx]], qBit,
    If[pIdx === {}, "-", {Min[pIdx], Max[pIdx]}], mism}];

Print[""];
Print["=== u-span / p-span per (k, parity) ==="];
pt[{"k", "par", "dmin", "dmax", "width_u", "q?", "p-span", "mism"}];
Do[pt[Prepend[one[k, par], par] // (Join[{k}, #] &)], {k, 1, 46}, {par, {"e", "o"}}];