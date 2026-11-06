(* nullspace.wl -- print the null vector of the Level-3 basis and compare the u-span/p-span
   of the two alternative solutions, to test whether the reported spans are canonical.        *)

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
nv = NullSpace[A, Modulus -> 2];
Print["rank ", MatrixRank[A, Modulus -> 2], " / ", nCols, "   nullspace dim ", Length[nv]];
nm[i_] := Which[i == 1, "1", i == DMAX + 3, "q_0",
   i <= DMAX + 2, "u_" <> ToString[i - 2], True, "p_" <> ToString[i - (DMAX + 4)]];
Do[Print["  null vector: ", StringRiffle[nm /@ Flatten[Position[nv[[j]], 1]], " "]],
  {j, 1, Length[nv]}];

spans[solv_] := Module[{ui, pi},
   ui = Flatten[Position[solv[[2 ;; DMAX + 2]], 1]] - 1;
   pi = Flatten[Position[solv[[DMAX + 4 ;; nCols]], 1]] - 1;
   {If[ui === {}, "-", {Min[ui], Max[ui]}], If[solv[[DMAX + 3]] == 1, 1, 0],
    If[pi === {}, "-", {Min[pi], Max[pi]}]}];

Print[""];
Print["=== the two witnesses differ? (u-span, q, p-span) ==="];
Do[Module[{b, sol, alt},
    b = Table[BitGet[Wr[k], If[par === "e", 2 s, 2 s + 1]], {s, rows}];
    sol = Quiet[LinearSolve[A, b, Modulus -> 2]];
    If[Head[sol] === LinearSolve, Continue[]];
    sol = Mod[sol, 2];
    alt = Mod[sol + nv[[1]], 2];
    If[spans[sol] =!= spans[alt],
      pt[{k, par, spans[sol], spans[alt]}]]],
  {k, 1, 46}, {par, {"e", "o"}}];
Print[" (only rows where the two witnesses give DIFFERENT spans are listed)"];