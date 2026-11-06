(* chk_k17.wl -- verify the corrected k=13 odd form, the degree-1 collapses at k=15,16,17,
   the OR-saturation wall, and the pinned 14-bit window / cubic absorption law.
   Bit-parallel over all post-onset steps s in [160, SMAX].                                 *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];

S = 60000; SMAX = S - 12;
u = buildU[S];
aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
W[1] = FromDigits[Reverse[aBits], 2]; W[0] = 0;
Do[W[k + 2] = BitXor[BitShiftRight[W[k + 1], 1], BitOr[W[k + 1], W[k]]], {k, 0, 15}];

V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
Vso[d_] := BitShiftLeft[Vs[d], 1];
Vsp[d_] := If[d >= 0, BitShiftRight[V4, 2 d], BitShiftLeft[V4, -2 d]];
EM = (4^(SMAX + 1) - 1)/3 - (4^160 - 1)/3;
OM = BitShiftLeft[EM, 1];
Qe[d_] := BitAnd[Vs[d], Vs[d + 3]];
Qo[d_] := BitAnd[Vso[d], Vso[d + 3]];
E0 = EM; O0 = OM;
chkE[P_, rhs_] := DigitCount[BitAnd[BitXor[P, rhs], EM], 2, 1];
chkO[P_, rhs_] := DigitCount[BitAnd[BitXor[P, rhs], OM], 2, 1];
X2[a_, b_] := BitXor[a, b];
X4[a_, b_, c_, d_] := X2[X2[a, b], X2[c, d]];

Print["s range [160, ", SMAX, "]   (", 2 S + 1, " physical steps)"];
Print[""];
Print["=== corrected k=13 odd and degree-1 collapses (expect 0 everywhere) ==="];
r = {
   {"R(13,2s+1) = u_{s+2} + u_{s+3}u_{s+6}", chkO[W[13], X2[Vso[2], Qo[3]]]},
   {"R(14,2s)   = u_{s+2}+u_{s+3}+u_{s+5}+u_{s+6}", chkE[W[14], X4[Vs[2], Vs[3], Vs[5], Vs[6]]]},
   {"R(14,2s+1) = u_{s+4}+u_{s+6}+u_{s+2}u_{s+5}", chkO[W[14], X2[Vso[4], X2[Vso[6], Qo[2]]]]},
   {"R(15,2s)   = 1 + u_{s+6}", chkE[W[15], X2[Vs[6], E0]]},
   {"R(15,2s+1) = u_{s+2}+u_{s+3}+u_{s+7}  DEG-1", chkO[W[15], X2[Vso[2], X2[Vso[3], Vso[7]]]]},
   {"R(16,2s+1) = u_{s+2}+u_{s+5}+u_{s+7}  DEG-1", chkO[W[16], X2[Vso[2], X2[Vso[5], Vso[7]]]]},
   {"R(16,2s) OR R(15,2s) = 1  (OR wall)", chkE[BitOr[W[16], W[15]], E0]},
   {"R(17,2s)   = 1+u_{s+2}+u_{s+5}+u_{s+7} DEG-1", chkE[W[17], X2[E0, X2[Vs[2], X2[Vs[5], Vs[7]]]]]},
   {"R(17,2s+1) = 1+u_{s+4}+u_{s+5}+u_{s+8} DEG-1", chkO[W[17], X2[O0, X2[Vso[4], X2[Vso[5], Vso[8]]]]]}};
pt /@ r;

Print[""];
Print["=== cubic absorption: q_s * u_{s+d} (expect q_s for d in {-5,0,3,8}, 0 else) ==="];
absTbl = Table[
   {dd, DigitCount[BitAnd[BitXor[BitAnd[Qe[0], Vsp[dd]],
       If[MemberQ[{-5, 0, 3, 8}, dd], Qe[0], 0]], EM], 2, 1]},
   {dd, {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8}}];
pt /@ absTbl;

Print[""];
Print["=== pinned 14-bit window when q_s = 1 :  v[s-5..s+8] == 10000100100001 ==="];
target = {1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1};
qv = Flatten[Position[u, 1]];
qs = Select[qv, # >= 162 && # <= SMAX - 8 && u[[# + 3]] == 1 &];
Print["   count of q_s = 1 in range: ", Length[qs]];
badw = 0; ex = {};
Do[ww = Table[u[[ss + j]], {j, -5, 8}];
   If[ww =!= target, badw++; If[Length[ex] < 3, AppendTo[ex, {ss, ww}]]],
  {ss, qs}];
pt[{"window mismatches", badw}];
If[badw > 0, pt[{"example s / window", ex}]];