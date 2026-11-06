(* verify_v2.wl -- (1) the telescoped identity XOR_{d in S} u_{s+d} = q_{s+5} + q_{s+23}
   on CONSECUTIVE rows;  (2) rank of A with a consecutive block added;  (3) q_0-anchor test. *)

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
V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
EM = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;
Qd[d_] := BitAnd[Vs[d], Vs[d + 3]];

(* ---- (1) the telescoped identity ---- *)
idxset = Join[{5, 7}, Range[9, 22], {24, 26}];
Print["index set S = ", idxset, "   (", Length[idxset], " terms)"];
lhs = Fold[X, Vs[idxset[[1]]], Vs /@ Rest[idxset]];
rhs = X[Qd[5], Qd[23]];
pt[{"identity  XOR_S u_{s+d} = q_{s+5}+q_{s+23} : mismatches",
  DigitCount[BitAnd[X[lhs, rhs], EM], 2, 1]}];

(* and the null-vector version from commit 830648f *)
PE[d_] := BitAnd[Vs[d], Vs[d + 11]];
pt[{"830648f null vector  XOR_S u + p_5 + p_15 = 0 : mismatches",
  DigitCount[BitAnd[BitXor[lhs, PE[5], PE[15]], EM], 2, 1]}];
pt[{"coincidence  q_5+q_23 vs p_5+p_15 : mismatches",
  DigitCount[BitAnd[BitXor[X[Qd[5], Qd[23]], X[PE[5], PE[15]]], EM], 2, 1]}];

(* ---- (2) rank with consecutive block ---- *)
posP = {};
Do[If[u[[s + 1]] == 1 && u[[s + 12]] == 1, AppendTo[posP, s]], {s, S0, SMAX}];
grid = Table[S0 + j, {j, 0, SMAX - S0, 349}];
rowP = Select[Flatten[Table[posP - d, {d, 0, NP}]], S0 <= # <= SMAX &];
frow[s_] := Join[{1}, Table[u[[s + d + 1]], {d, 0, DMAX}],
   {u[[s + 1]] u[[s + 4]]}, Table[u[[s + d + 1]] u[[s + d + 12]], {d, 0, NP}]];
nCols = DMAX + 3 + NP + 1;
Print[""];
Print["=== rank(A) vs sample construction (columns = ", nCols, ") ==="];
Do[Module[{rows, r},
    rows = Which[
      tag === "old (221 subsampled)", Union[grid, rowP],
      tag === "consecutive 480 block added", Union[Range[S0, S0 + 480], grid, rowP],
      tag === "consecutive 2000 block added", Union[Range[S0, S0 + 2000], grid, rowP]];
    r = MatrixRank[Table[frow[s], {s, rows}], Modulus -> 2];
    pt[{tag, Length[rows], r, nCols - r}]],
  {tag, {"old (221 subsampled)", "consecutive 480 block added",
    "consecutive 2000 block added"}}];