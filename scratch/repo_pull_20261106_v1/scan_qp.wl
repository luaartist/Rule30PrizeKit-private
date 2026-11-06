(* scan_q.wl -- does adding ONE column q_s = u_s u_{s+3} to {1, u_{s+d}} clear the NOT rows?
   Same exactness protocol: GF(2) rank test on spread rows, then full-range verify.       *)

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
Do[Wr[k + 2] = X[BitShiftRight[Wr[k + 1], 1], BitOr[Wr[k + 1], Wr[k]]], {k, 0, 40}];

DMAX = 26;
V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
Vso[d_] := BitShiftLeft[Vs[d], 1];
QE = BitAnd[Vs[0], Vs[3]];              (* q_s on even positions *)
QO = BitAnd[Vso[0], Vso[3]];            (* q_s on odd positions *)
EMa = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;
OMa = BitShiftLeft[EMa, 1];

(* feature row WITHOUT q, and WITH q *)
fr0[s_] := Join[{1}, Table[u[[s + d + 1]], {d, 0, DMAX}]];
fr1[s_] := Append[Append[fr0[s], u[[s + 1]] u[[s + 4]]], u[[s + 1]] u[[s + 12]]];

test[k_, par_, useQ_] := Module[{rows, A, b, aug, rA, rAug, sol, rhs, mk, ff, qv},
   ff[d_] := If[par === "e", Vs[d], Vso[d]];
   mk = If[par === "e", EMa, OMa];
   qv = If[par === "e", QE, QO];
   rows = Table[S0 + j, {j, 0, SMAX - S0, 61}];
   A = Table[If[useQ, fr1[s], fr0[s]], {s, rows}];
   b = Table[BitGet[Wr[k], If[par === "e", 2 s, 2 s + 1]], {s, rows}];
   aug = Join[A, Transpose[{b}], 2];
   rA = MatrixRank[A, Modulus -> 2]; rAug = MatrixRank[aug, Modulus -> 2];
   If[rAug > rA, Return[{"NOT", "-"}]];
   sol = Mod[Quiet[LinearSolve[A, b, Modulus -> 2]], 2];
   If[Head[sol] === LinearSolve, Return[{"NOT", "-"}]];
   rhs = Fold[X, If[sol[[1]] == 1, mk, 0],
     Table[If[sol[[d + 2]] == 1, ff[d], 0], {d, 0, DMAX}]];
   If[useQ && sol[[-2]] == 1, rhs = X[rhs, qv]]; If[useQ && sol[[-1]] == 1, rhs = X[rhs, If[par === "e", BitAnd[Vs[0], Vs[11]], BitAnd[Vso[0], Vso[11]]]]];
   {DigitCount[BitAnd[X[BitAnd[Wr[k], mk], rhs], mk], 2, 1], "-"}];

Print["=== scan with ONE extra column q_s = u_s u_{s+3} ==="];
pt[{"k", "even", "odd", "| was NOT before?"}];
cleared = 0; wasNot = 0;
Do[Module[{e0 = test[k, "e", False], o0 = test[k, "o", False],
    e1 = test[k, "e", True], o1 = test[k, "o", True], s},
   If[k >= 12 && k <= 34,
     If[e0[[1]] === "NOT", wasNot++; If[First[e1] === 0, cleared++]];
     If[o0[[1]] === "NOT", wasNot++; If[First[o1] === 0, cleared++]]];
   pt[{k, If[e1[[1]] === "NOT", "NOT", e1[[1]]], If[o1[[1]] === "NOT", "NOT", o1[[1]]],
     {If[e0[[1]] === "NOT", "e0", ""], If[o0[[1]] === "NOT", "o0", ""]}}]],
  {k, 12, 34}];
Print[""];
pt[{"NOT rows in k=12..34 (with {1,u} only)", wasNot}];
pt[{"of those, cleared to 0 mismatches by adding q_s", cleared}];
