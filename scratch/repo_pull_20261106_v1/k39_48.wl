(* k39_48.wl -- where does Level 3 ({1,u,q,p}) stop clearing, and does Level 4 (+m_{0..12},
   m_s = u_s u_{s+21}) take over?  Sampling includes island and m positions explicitly.      *)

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

DMAX = 30; NP = 16; NM = 12;
posP = {}; posM = {};
Do[If[u[[s + 1]] == 1 && u[[s + 12]] == 1, AppendTo[posP, s]];
   If[u[[s + 1]] == 1 && u[[s + 22]] == 1, AppendTo[posM, s]], {s, S0, SMAX}];
Print["island p hits: ", Length[posP], "   m21 hits: ", Length[posM]];
grid = Table[S0 + j, {j, 0, SMAX - S0, 251}];
rowP = Flatten[Table[posP - d, {d, 0, NP}]];
rowP = Select[rowP, S0 <= # <= SMAX &];
rowM = Select[posM, Mod[#, 41] == 0 &];
rows = Union[grid, rowP, rowM];
Print["rows used: ", Length[rows], "   (grid ", Length[grid], " + p-shifts ",
  Length[rowP], " + m-sample ", Length[rowM], ")"];

V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
Vso[d_] := BitShiftLeft[Vs[d], 1];
EMa = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;
OMa = BitShiftLeft[EMa, 1];

frow[s_, lvl_] := Join[{1}, Table[u[[s + d + 1]], {d, 0, DMAX}],
   If[lvl >= 2, {u[[s + 1]] u[[s + 4]]}, {}],
   If[lvl >= 3, Table[u[[s + d + 1]] u[[s + d + 12]], {d, 0, NP}], {}],
   If[lvl >= 4, Table[u[[s + d + 1]] u[[s + d + 22]], {d, 0, NM}], {}]];

test[k_, par_, lvl_] := Module[{A, b, aug, rA, rAug, sol, rhs, mk, ff, nb},
   ff[d_] := If[par === "e", Vs[d], Vso[d]];
   mk = If[par === "e", EMa, OMa];
   A = Table[frow[s, lvl], {s, rows}];
   b = Table[BitGet[Wr[k], If[par === "e", 2 s, 2 s + 1]], {s, rows}];
   aug = Join[A, Transpose[{b}], 2];
   rA = MatrixRank[A, Modulus -> 2]; rAug = MatrixRank[aug, Modulus -> 2];
   If[rAug > rA, Return["NOT"]];
   sol = Quiet[LinearSolve[A, b, Modulus -> 2]];
   If[Head[sol] === LinearSolve, Return["NOT"]];
   sol = Mod[sol, 2];
   nb = DMAX + 2;                        (* index of q column *)
   rhs = Fold[X, If[sol[[1]] == 1, mk, 0],
     Table[If[sol[[d + 2]] == 1, ff[d], 0], {d, 0, DMAX}]];
   If[lvl >= 2 && sol[[nb + 1]] == 1, rhs = X[rhs, BitAnd[ff[0], ff[3]]]];
   If[lvl >= 3, Do[If[sol[[nb + 1 + d + 1]] == 1,
       rhs = X[rhs, BitAnd[ff[d], ff[d + 11]]]], {d, 0, NP}]];
   If[lvl >= 4, Do[If[sol[[nb + 1 + NP + 1 + d + 1]] == 1,
       rhs = X[rhs, BitAnd[ff[d], ff[d + 21]]]], {d, 0, NM}]];
   DigitCount[BitAnd[X[BitAnd[Wr[k], mk], rhs], mk], 2, 1]];

Print[""];
Print["=== ABLATION: Level 2 (+q, no p) vs Level 3 (+q+p) — is p NECESSARY? ==="];
pt[{"k", "L2 even", "L2 odd", "L3 even", "L3 odd"}];
Do[pt[{k, test[k, "e", 2], test[k, "o", 2], test[k, "e", 3], test[k, "o", 3]}],
  {k, 29, 40}];