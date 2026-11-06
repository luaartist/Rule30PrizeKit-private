(* killset.wl -- (1) empirically determine the COMPLETE post-onset kill-set
   {d : u_s u_{s+d} == 0 for all s >= 160};  (2) rebuild the ANF with that full ideal;
   (3) find the first depth k at which a distance-11 monomial (q_s q_{s+8}) appears. *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];

S = 60000; SMAX = S - 30; S0 = 160;
u = buildU[S];
V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
EM = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;

Print["=== which distances d give u_s u_{s+d} == 0 identically on s >= 160? ==="];
res = Table[{d, DigitCount[BitAnd[BitAnd[Vs[0], Vs[d]], EM], 2, 1]}, {d, 1, 24}];
pt[{"d", "nonzero count", "identically zero?"}];
pt /@ ({#[[1]], #[[2]], If[#[[2]] == 0, "ZERO", "alive"]} & /@ res);

kill = Select[res, #[[2]] == 0 &][[All, 1]];
alive = Select[res, #[[2]] > 0 &][[All, 1]];
Print[""];
pt[{"kill-set (forbidden distances)", kill}];
pt[{"alive distances (nonzero product)", alive}];
pt[{"counts for alive", Select[res, #[[2]] > 0 &]}];

(* ---------- symbolic with the FULL kill-set ---------- *)
validQ[m_] := AllTrue[kill, BitAnd[m, BitShiftRight[m, #]] == 0 &];
xorL[l_] := If[l === {}, {}, Sort[Select[Tally[l], OddQ[#[[2]]] &][[All, 1]]]];
pA[p_, q_] := xorL[Join[p, q]];
pM[p_, q_] := If[p === {} || q === {}, {}, xorL[Select[Flatten[Outer[BitOr, p, q, 1]], validQ]]];
pS[p_, d_] := Select[BitShiftLeft[#, d] & /@ p, validQ];
wts[m_] := DigitCount[m, 2, 1];
vs[m_] := Sort[Flatten[Position[Reverse[IntegerDigits[m, 2, 64]], 1] - 1]];
quadDist[p_] := Sort[DeleteDuplicates[
    (Max[vs[#]] - Min[vs[#]]) & /@ Select[Select[p, wts[#] == 2 &], Length[vs[#]] == 2 &]]];

KMAX = 38;
EV[0] = {}; OD[0] = {}; EV[1] = {0}; OD[1] = {1, 0};
Do[EV[k] = pA[pA[pA[OD[k - 1], EV[k - 1]], EV[k - 2]], pM[EV[k - 1], EV[k - 2]]];
   OD[k] = pA[pA[pA[pS[EV[k - 1], 1], OD[k - 1]], OD[k - 2]], pM[OD[k - 1], OD[k - 2]]],
  {k, 2, KMAX}];

Print[""];
Print["=== ANF with FULL ideal: depths carrying a quadratic monomial ==="];
pt[{"k", "nE", "nO", "dE", "dO"}];
Scan[(pt[{#, Length[EV[#]], Length[OD[#]], quadDist[EV[#]], quadDist[OD[#]]}]) &,
  Range[2, KMAX]];

h11 = Select[Range[2, KMAX],
   MemberQ[quadDist[EV[#]], 11] || MemberQ[quadDist[OD[#]], 11] &];
Print[""];
pt[{"depths with distance 11", If[h11 === {}, "NONE up to KMAX", h11]}];
