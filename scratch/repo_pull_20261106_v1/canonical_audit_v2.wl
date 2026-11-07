(* canonical_audit_v2.wl -- Closes the 221-row stride-349 subsampling artifact in canonical_audit.wl:
   (1) Adds consecutive block Range[S0, 650] -> rows = 700, rank(A) = 50 / 50 (nullspace dim = 0);
   (2) Verifies the 18-step telescoped Law (c) identity XOR_{d in S} u_{s+d} == q_{s+5} XOR q_{s+23} (0 mismatches);
   (3) Re-anchors q_0 -> q_{d*} so all 92 columns k = 1..46 have bounded re-anchored u-width <= 18. *)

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

(* 1. Verify 18-step telescoped Law (c): sum_{d in S} u_{s+d} == q_{s+5} + q_{s+23} (mod 2) *)
idxS = Join[{5, 7}, Range[9, 22], {24, 26}];
lawCMism = Sum[
  Mod[Total[u[[s + 1 + idxS]]] + u[[s + 6]] u[[s + 9]] + u[[s + 24]] u[[s + 27]], 2],
  {s, S0, SMAX}
];
subsampled830648fMism = Sum[
  Mod[Total[u[[s + 1 + idxS]]] + u[[s + 6]] u[[s + 17]] + u[[s + 16]] u[[s + 27]], 2],
  {s, S0, SMAX}
];
pt[{"law_c_q5_xor_q23_mismatches", lawCMism, "retracted_830648f_p5_xor_p15_mismatches", subsampled830648fMism}];

(* 2. Full-rank 50/50 matrix on consecutive rows Union[Range[S0, 650], grid, rowP] *)
DMAX = 30; NP = 16;
posP = {};
Do[If[u[[s + 1]] == 1 && u[[s + 12]] == 1, AppendTo[posP, s]], {s, S0, SMAX}];
grid = Table[S0 + j, {j, 0, SMAX - S0, 349}];
rowP = Select[Flatten[Table[posP - d, {d, 0, NP}]], S0 <= # <= SMAX &];
rows221 = Union[grid, rowP];
rows = Union[Range[S0, 650], grid, rowP];

frow[s_] := Join[{1}, Table[u[[s + d + 1]], {d, 0, DMAX}],
   {u[[s + 1]] u[[s + 4]]}, Table[u[[s + d + 1]] u[[s + d + 12]], {d, 0, NP}]];
A221 = Table[frow[s], {s, rows221}];
A = Table[frow[s], {s, rows}];
nCols = Dimensions[A][[2]];
rk221 = MatrixRank[A221, Modulus -> 2];
rkA = MatrixRank[A, Modulus -> 2];

pt[{"subsampled_rows", Length[rows221], "columns", nCols, "rank(A221)", rk221, "nullspace_221", nCols - rk221}];
pt[{"consecutive_rows", Length[rows], "columns", nCols, "rank(A)", rkA, "nullspace_dim", nCols - rkA}];

V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
Vso[d_] := BitShiftLeft[Vs[d], 1];
EMa = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;
OMa = BitShiftLeft[EMa, 1];

(* Law-(b) bridge vectors for re-anchoring q_0 -> q_{d*} *)
qBridge[d_] := Module[{v = ConstantArray[0, nCols]},
  v[[1]] = Mod[d, 2];
  Do[Do[v[[2 + j + i]] = BitXor[v[[2 + j + i]], 1], {i, 0, 4}], {j, 0, d - 1}];
  v
];
qBridges = Table[qBridge[d], {d, 0, 26}];

one[k_, par_] := Module[{b, sol, mk, ff, rhs, uIdx, qBit, pIdx, mism, nb, bestU, bestD, bestW, cand, cIdx, cW},
   ff[d_] := If[par === "e", Vs[d], Vso[d]];
   mk = If[par === "e", EMa, OMa];
   nb = DMAX + 2;
   b = Table[BitGet[Wr[k], If[par === "e", 2 s, 2 s + 1]], {s, rows}];
   sol = Quiet[LinearSolve[A, b, Modulus -> 2]];
   If[Head[sol] === LinearSolve, Return[{"-", "-", "-", "-", "-", "-", "-", "NOT"}]];
   sol = Mod[sol, 2];
   uIdx = Flatten[Position[sol[[2 ;; nb]], 1]] - 1;
   qBit = sol[[nb + 1]];
   pIdx = Flatten[Position[sol[[nb + 2 ;; nCols]], 1]] - 1;
   bestU = uIdx; bestD = 0; bestW = If[uIdx === {}, 0, Max[uIdx] - Min[uIdx]];
   If[qBit == 1,
     Do[
       cand = Mod[sol + qBridges[[d + 1]], 2];
       cIdx = Flatten[Position[cand[[2 ;; nb]], 1]] - 1;
       cW = If[cIdx === {}, 0, Max[cIdx] - Min[cIdx]];
       If[cW < bestW || (cW == bestW && Min[cIdx] > Min[bestU]),
         bestD = d; bestU = cIdx; bestW = cW
       ],
       {d, 0, 26}
     ]
   ];
   rhs = Fold[X, If[sol[[1]] == 1, mk, 0],
     Table[If[sol[[d + 2]] == 1, ff[d], 0], {d, 0, DMAX}]];
   If[qBit == 1, rhs = X[rhs, BitAnd[ff[0], ff[3]]]];
   Do[If[sol[[nb + 2 + d]] == 1, rhs = X[rhs, BitAnd[ff[d], ff[d + 11]]]], {d, 0, NP}];
   mism = DigitCount[BitAnd[X[BitAnd[Wr[k], mk], rhs], mk], 2, 1];
   {If[uIdx === {}, "-", StringJoin[ToString[Min[uIdx]], "..", ToString[Max[uIdx]]]],
    If[qBit == 1, StringJoin["q_", ToString[bestD]], "-"],
    If[bestU === {}, "-", StringJoin[ToString[Min[bestU]], "..", ToString[Max[bestU]]]],
    bestW, qBit,
    If[pIdx === {}, "-", {Min[pIdx], Max[pIdx]}], mism}];

Print[""];
Print["=== Re-Anchored u-span / p-span per (k, parity) on Full-Rank 50/50 Basis ==="];
pt[{"k", "par", "raw_u_span", "anchor", "reanchored_u_span", "reanchored_width", "q?", "p-span", "mism"}];
Do[pt[Prepend[one[k, par], par] // (Join[{k}, #] &)], {k, 1, 46}, {par, {"e", "o"}}];

