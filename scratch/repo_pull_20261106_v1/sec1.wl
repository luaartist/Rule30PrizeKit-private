(* scan_qp2.wl -- (1) 34-bit super-window absorption table for d in [-15..18] (s >= 170);
   (2) k = 29..38 in Span(1, u_0..26, q_0, p_0..12).
   Sampling FIX: the row set explicitly includes every s where some p_{s+d} = 1,
   otherwise the 29-hit island positions are missed by a uniform stride.          *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];
X = BitXor;

S = 60000; SMAX = S - 35; S0 = 170;
u = buildU[S];
aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
Wr[1] = FromDigits[Reverse[aBits], 2]; Wr[0] = 0;
Do[Wr[k + 2] = X[BitShiftRight[Wr[k + 1], 1], BitOr[Wr[k + 1], Wr[k]]], {k, 0, 38}];

V4 = FromDigits[Reverse[u], 4];
Vsp[d_] := If[d >= 0, BitShiftRight[V4, 2 d], BitShiftLeft[V4, -2 d]];
Vs[d_] := BitShiftRight[V4, 2 d];
Vso[d_] := BitShiftLeft[Vs[d], 1];
EMa = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;
OMa = BitShiftLeft[EMa, 1];
QE = BitAnd[Vs[0], Vs[3]];
QO = BitAnd[Vso[0], Vso[3]];
PE[d_] := BitAnd[Vsp[d], Vsp[d + 11]];
PO[d_] := BitShiftLeft[PE[d], 1];

Print["=== 1. 34-bit super-window absorption, d in [-15..18], s >= 170 ==="];
superTgt[d_] := Which[
   MemberQ[{-5, 0, 3, 8}, d], QE,
   MemberQ[{11, 16}, d], PE[0],
   MemberQ[{13, 18}, d], X[QE, PE[0]],
   MemberQ[{-8, -13}, d], PE[-8],
   MemberQ[{-10, -15}, d], X[QE, PE[-8]],
   True, 0];
res = Table[{d, DigitCount[BitAnd[X[BitAnd[QE, Vsp[d]], superTgt[d]], EMa], 2, 1]},
   {d, -15, 18}];
pt[{"d", "mismatches"}];
pt /@ res;
pt[{"TOTAL mismatches across all 34 offsets", Total[res[[All, 2]]]}];
