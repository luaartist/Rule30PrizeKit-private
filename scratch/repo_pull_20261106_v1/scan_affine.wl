(* scan_affine.wl -- for each depth k and parity, is R(k,t) FUNCTIONALLY affine in u?
   Consistency via RowReduce on rows spread across the whole range; then full-range verify. *)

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
featRow[s_] := Join[{1}, Table[u[[s + d + 1]], {d, 0, DMAX}]];
V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];                      (* bit 2s   = u_{s+d} *)
Vso[d_] := BitShiftLeft[Vs[d], 1];                      (* bit 2s+1 = u_{s+d} *)
EMa = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;      (* even positions 2s *)
OMa = BitShiftLeft[EMa, 1];                             (* odd positions 2s+1 *)

nm[Xv_] := StringRiffle[If[# == 1, "1", "u+{}" <> ToString[# - 2]] & /@
    Select[Range[Length[Xv]], Xv[[#]] == 1 &], " "];

test[k_, par_] := Module[{rows, A, b, aug, rA, rAug, sol, rhs, ff, mk},
   ff[d_] := If[par === "e", Vs[d], Vso[d]];
   mk = If[par === "e", EMa, OMa];
   rows = Table[S0 + j, {j, 0, SMAX - S0, 61}];
   A = Table[featRow[s], {s, rows}];
   b = Table[BitGet[Wr[k], If[par === "e", 2 s, 2 s + 1]], {s, rows}];
   aug = Join[A, Transpose[{b}], 2];
   rA = MatrixRank[A, Modulus -> 2];
   rAug = MatrixRank[aug, Modulus -> 2];
   If[rAug > rA, Return[{"NOT", "-"}]];
   sol = Mod[Quiet[LinearSolve[A, b, Modulus -> 2]], 2];
   If[Head[sol] === LinearSolve, Return[{"NOT", "-"}]];
   rhs = Fold[X, If[sol[[1]] == 1, mk, 0],
     Table[If[sol[[d + 2]] == 1, ff[d], 0], {d, 0, DMAX}]];
   {DigitCount[BitAnd[X[BitAnd[Wr[k], mk], rhs], mk], 2, 1], nm[sol]}];

Print["=== is R(k,t) functionally affine in u?  (mismatch count over s in [160,"];
Print["    ", SMAX, "]; 'NOT' = not in the span at all) ==="];
pt[{"k", "even mism", "even form", "odd mism", "odd form"}];
Do[Module[{e = test[k, "e"], o = test[k, "o"]},
   pt[{k, e[[1]], e[[2]], o[[1]], o[[2]]}]], {k, 1, 44}];