(* chk_d14_k18.wl -- product reductions d=1..14, no-3553, k=18 collapses (s >= 160),
   plus a symbolic sweep to find the first depth where a distance-11 monomial appears.  *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];
X[a_, b_] := BitXor[a, b];

S = 60000; SMAX = S - 14; S0 = 160;
u = buildU[S];
aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
W[1] = FromDigits[Reverse[aBits], 2]; W[0] = 0;
Do[W[k + 2] = X[BitShiftRight[W[k + 1], 1], BitOr[W[k + 1], W[k]]], {k, 0, 16}];
V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
Vso[d_] := BitShiftLeft[Vs[d], 1];
EM = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;
OM = BitShiftLeft[EM, 1];
Qe[d_] := BitAnd[Vs[d], Vs[d + 3]];
Qo[d_] := BitAnd[Vso[d], Vso[d + 3]];
chkE[P_, rhs_] := DigitCount[BitAnd[X[P, rhs], EM], 2, 1];
chkO[P_, rhs_] := DigitCount[BitAnd[X[P, rhs], OM], 2, 1];
lin8 = X[EM, X[Vs[0], X[Vs[2], X[Vs[4], X[Vs[6], Vs[8]]]]]];

Print["s in [", S0, ", ", SMAX, "]   (", 2 S + 1, " physical steps)"];
Print[""];
Print["=== distance-multiplication laws, s >= 160 ==="];
laws = {
   {"d=1  u_s u_{s+1}  = 0", chkE[BitAnd[Vs[0], Vs[1]], 0]},
   {"d=2  u_s u_{s+2}  = 0", chkE[BitAnd[Vs[0], Vs[2]], 0]},
   {"d=3  u_s u_{s+3}  = q_s", chkE[BitAnd[Vs[0], Vs[3]], Qe[0]]},
   {"d=4  u_s u_{s+4}  = 0", chkE[BitAnd[Vs[0], Vs[4]], 0]},
   {"d=5  u_s u_{s+5}  = u_s + q_s", chkE[BitAnd[Vs[0], Vs[5]], X[Vs[0], Qe[0]]]},
   {"d=6  u_s u_{s+6}  = 0", chkE[BitAnd[Vs[0], Vs[6]], 0]},
   {"d=7  u_s u_{s+7}  = 0", chkE[BitAnd[Vs[0], Vs[7]], 0]},
   {"d=8  u_s u_{s+8}  = 1+u_s+u_{s+2}+u_{s+4}+u_{s+6}+u_{s+8}  DEG-1",
    chkE[BitAnd[Vs[0], Vs[8]], lin8]},
   {"d=9  u_s u_{s+9}  = 0", chkE[BitAnd[Vs[0], Vs[9]], 0]},
   {"d=10 u_s u_{s+10} = lin8 + u_s + q_s", chkE[BitAnd[Vs[0], Vs[10]], X[lin8, X[Vs[0], Qe[0]]]]},
   {"d=12 u_s u_{s+12} = 0", chkE[BitAnd[Vs[0], Vs[12]], 0]},
   {"d=14 u_s u_{s+14} = 0", chkE[BitAnd[Vs[0], Vs[14]], 0]}};
pt /@ laws;

Print[""];
Print["=== the real 'no 33' and 'no 3553' laws (not the vacuous q_s q_{s+1}) ==="];
pt[{"q_s q_{s+1} = 0  (VACUOUS: subset of u_s u_{s+1})",
  chkE[BitAnd[Qe[0], Qe[1]], 0]}];
pt[{"q_s q_{s+3} = 0  <- REAL no-33, all s >= 160", chkE[BitAnd[Qe[0], Qe[3]], 0]}];
pt[{"q_s q_{s+13} = 0 <- no 3553", chkE[BitAnd[Qe[0], Qe[13]], 0]}];

Print[""];
Print["=== k = 18 collapses ==="];
pt[{"R(17,2s) OR R(16,2s) = 1 + q_{s+4}", chkE[BitOr[W[17], W[16]], X[EM, Qe[4]]]}];
pt[{"R(18,2s)   = u_{s+4}+u_{s+5}+u_{s+8}+q_{s+4}",
  chkE[W[18], X[Vs[4], X[Vs[5], X[Vs[8], Qe[4]]]]]}];
pt[{"R(18,2s+1) = 1+u_{s+2}+u_{s+3}+u_{s+5}+u_{s+8}+q_{s+4}",
  chkO[W[18], X[OM, X[Vso[2], X[Vso[3], X[Vso[5], X[Vso[8], Qo[4]]]]]]]}];