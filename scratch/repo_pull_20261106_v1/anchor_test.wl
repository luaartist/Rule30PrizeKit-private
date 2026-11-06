(* anchor_test.wl -- with rank(A)=50 (consecutive block), measure raw spans and then re-anchor
   q_0 -> q_{d*} by XORing the Law-(b) bridge, and report the resulting spans.      *)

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
grid = Table[S0 + j, {j, 0, SMAX - S0, 601}];
rowP = Select[Flatten[Table[posP - d, {d, 0, NP}]], S0 <= # <= SMAX &];
rows = Union[Range[S0, S0 + 480], grid, rowP];
frow[s_] := Join[{1}, Table[u[[s + d + 1]], {d, 0, DMAX}],
   {u[[s + 1]] u[[s + 4]]}, Table[u[[s + d + 1]] u[[s + d + 12]], {d, 0, NP}]];
A = Table[frow[s], {s, rows}];
nCols = DMAX + 3 + NP + 1;
Print["rows ", Length[rows], "  cols ", nCols, "  rank ",
  MatrixRank[A, Modulus -> 2], "  nullspace ", nCols - MatrixRank[A, Modulus -> 2]];

V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
Vso[d_] := BitShiftLeft[Vs[d], 1];
EM = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;
OM = BitShiftLeft[EM, 1];
Qe[d_] := BitAnd[Vs[d], Vs[d + 3]];
Pe[d_] := BitAnd[Vs[d], Vs[d + 11]];

qBridge[d_] := Module[{v = ConstantArray[0, nCols]},
   v[[1]] = Mod[d, 2];
   Do[Do[v[[j + i + 2]] = BitXor[v[[j + i + 2]], 1], {i, 0, 4}], {j, 0, d - 1}];
   v];
qB0 = Table[qBridge[d], {d, 0, DMAX - 4}];

spanS[idx_] := If[idx === {}, "-", ToString[Min[idx]] <> ".." <> ToString[Max[idx]]];
wid[idx_] := If[idx === {}, 0, Max[idx] - Min[idx]];

run[k_, par_] := Module[{b, sol, uIdx, qBit, pIdx, best, bestD, cand, candIdx, cwid, bwid},
   b = Table[BitGet[Wr[k], If[par === "e", 2 s, 2 s + 1]], {s, rows}];
   sol = Quiet[LinearSolve[A, b, Modulus -> 2]];
   If[Head[sol] === LinearSolve, Return[{"-", "-", "-", "-", "-", "NOT"}]];
   sol = Mod[sol, 2];
   uIdx = Flatten[Position[sol[[2 ;; DMAX + 2]], 1]] - 1;
   qBit = sol[[DMAX + 3]];
   pIdx = Flatten[Position[sol[[DMAX + 4 ;; nCols]], 1]] - 1;
   best = uIdx; bestD = 0; bwid = wid[uIdx];
   If[qBit == 1,
     Do[cand = BitXor[sol, qB0[[d + 1]]];
        candIdx = Flatten[Position[cand[[2 ;; DMAX + 2]], 1]] - 1;
        cwid = wid[candIdx];
        If[cwid < bwid || (cwid == bwid && Min[Join[candIdx, {99}]] > Min[Join[best, {99}]]),
          bestD = d; best = candIdx; bwid = cwid],
        {d, 0, DMAX - 4}]];
   {spanS[uIdx], If[qBit == 0, "-", "q_" <> ToString[bestD]], spanS[best], bwid,
    spanS[pIdx], "ok"}];

Print[""];
pt[{"k", "par", "raw u_span", "anchor", "re-anchored u_span", "width", "p_span"}];
Do[pt[Join[{k, par}, run[k, par][[1 ;; 5]]]], {k, 34, 46}, {par, {"e", "o"}}];