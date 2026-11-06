(* d10_fix.wl -- (1) corrected d=10 law, (2) symbolic sweep for the first depth containing
   a distance-11 quadratic monomial (q_s q_{s+8} = u_s u_{s+11}).                        *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];
X[a_, b_] := BitXor[a, b];

S = 60000; SMAX = S - 14; S0 = 160;
u = buildU[S];
V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
EM = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;
Qe[d_] := BitAnd[Vs[d], Vs[d + 3]];
chkE[P_, rhs_] := DigitCount[BitAnd[X[P, rhs], EM], 2, 1];
lin8 = X[EM, X[Vs[0], X[Vs[2], X[Vs[4], X[Vs[6], Vs[8]]]]]];

Print["=== corrected d = 10 law ==="];
pt[{"derived  u_s u_{s+10} = u_s + q_s + q_{s+5}",
  chkE[BitAnd[Vs[0], Vs[10]], X[Vs[0], X[Qe[0], Qe[5]]]]}];
pt[{"equivalently u_s u_{s+10} = u_s + lin8  (since q_s+q_{s+5}=lin8)",
  chkE[BitAnd[Vs[0], Vs[10]], X[Vs[0], lin8]]}];
pt[{"your version  u_s u_{s+10} = u_s + lin8 + q_s   [REJECTED]",
  chkE[BitAnd[Vs[0], Vs[10]], X[Vs[0], X[lin8, Qe[0]]]]}];

(* ---------------- symbolic sweep ---------------- *)
validQ[m_] := DigitCount[m, 2, 1] <= 1 ||
   (BitAnd[m, BitShiftRight[m, 1]] == 0 && BitAnd[m, BitShiftRight[m, 2]] == 0 &&
    BitAnd[m, BitShiftRight[m, 4]] == 0 && BitAnd[m, BitShiftRight[m, 7]] == 0);
xorL[l_] := If[l === {}, {}, Sort[Select[Tally[l], OddQ[#[[2]]] &][[All, 1]]]];
pA[p_, q_] := xorL[Join[p, q]];
pM[p_, q_] := If[p === {} || q === {}, {}, xorL[Select[Flatten[Outer[BitOr, p, q, 1]], validQ]]];
pS[p_, d_] := Select[BitShiftLeft[#, d] & /@ p, validQ];
wts[m_] := DigitCount[m, 2, 1];
vs[m_] := Sort[Flatten[Position[Reverse[IntegerDigits[m, 2, 48]], 1] - 1]];

KMAX = 24;
EV[0] = {}; OD[0] = {}; EV[1] = {0}; OD[1] = {1, 0};
Do[EV[k] = pA[pA[pA[OD[k - 1], EV[k - 1]], EV[k - 2]], pM[EV[k - 1], EV[k - 2]]];
   OD[k] = pA[pA[pA[pS[EV[k - 1], 1], OD[k - 1]], OD[k - 2]], pM[OD[k - 1], OD[k - 2]]],
  {k, 2, KMAX}];

Print[""];
Print["=== quadratic monomial gaps present in the ANF, by depth ==="];
pt[{"k", "nE", "nO", "even distances", "odd distances"}];
quadDist[p_] := Sort[DeleteDuplicates[
    (Max[vs[#]] - Min[vs[#]]) & /@ Select[Select[p, wts[#] == 2 &], Length[vs[#]] == 2 &]]];
Scan[(pt[{#, Length[EV[#]], Length[OD[#]], quadDist[EV[#]], quadDist[OD[#]]}]) &,
  Range[2, KMAX]];

Print[""];
Print["=== first depth with a distance-11 quadratic monomial ==="];
hits11 = Select[Range[2, KMAX], MemberQ[quadDist[EV[#]], 11] || MemberQ[quadDist[OD[#]], 11] &];
pt[{"depths containing distance 11", hits11}];
If[hits11 =!= {},
  pt[{"first depth", First[hits11],
    "parities", {If[MemberQ[quadDist[EV[First[hits11]]], 11], "even", "-"],
      If[MemberQ[quadDist[OD[First[hits11]]], 11], "odd", "-"]}}]];