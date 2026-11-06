(* k36.wl -- which distance-11 monomial enters at k=36 odd, and does the ANF validate? *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];

driver2 = driver;
S = 6000; S0 = 160;
u = buildU[S];
posn = Flatten[Position[u, 1]];
dists = DeleteDuplicates[Differences[posn]];
Print["gap alphabet (s>=160 region check): ", Union[DeleteCases[
    Table[If[posn[[i]] >= S0, posn[[i + 1]] - posn[[i]], 0], {i, 1, Length[posn] - 1}], 0]]];

kill = {1, 2, 4, 6, 7, 9, 12, 14, 17, 22};
validQ[m_] := AllTrue[kill, BitAnd[m, BitShiftRight[m, #]] == 0 &];
xorL[l_] := If[l === {}, {}, Sort[Select[Tally[l], OddQ[#[[2]]] &][[All, 1]]]];
pA[p_, q_] := xorL[Join[p, q]];
pM[p_, q_] := If[p === {} || q === {}, {}, xorL[Select[Flatten[Outer[BitOr, p, q, 1]], validQ]]];
pS[p_, d_] := Select[BitShiftLeft[#, d] & /@ p, validQ];
wts[m_] := DigitCount[m, 2, 1];
vs[m_] := Sort[Flatten[Position[Reverse[IntegerDigits[m, 2, 64]], 1] - 1]];
txt[m_] := StringJoin["v" <> ToString[#] & /@ vs[m]];

KMAX = 36;
EV[0] = {}; OD[0] = {}; EV[1] = {0}; OD[1] = {1, 0};
Do[EV[k] = pA[pA[pA[OD[k - 1], EV[k - 1]], EV[k - 2]], pM[EV[k - 1], EV[k - 2]]];
   OD[k] = pA[pA[pA[pS[EV[k - 1], 1], OD[k - 1]], OD[k - 2]], pM[OD[k - 1], OD[k - 2]]],
  {k, 2, KMAX}];

Print[""];
Print["=== quadratic monomials in R(36,2s) and R(36,2s+1) ==="];
quad[p_] := Select[Select[p, wts[#] == 2 &], Length[vs[#]] == 2 &];
pt[{"EV36 quadratics", txt /@ quad[EV[36]]}];
pt[{"OD36 quadratics", txt /@ quad[OD[36]]}];
d11 = Select[quad[OD[36]], (vs[#][[2]] - vs[#][[1]]) == 11 &];
pt[{"OD36 distance-11 monomial(s)", txt /@ d11}];

(* numeric validation of the ANF at k=36 on the real data *)
aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
W[1] = FromDigits[Reverse[aBits], 2]; W[0] = 0;
Do[W[k + 2] = BitXor[BitShiftRight[W[k + 1], 1], BitOr[W[k + 1], W[k]]], {k, 0, 34}];
evalP[p_, s_] := If[p === {}, 0, BitXor @@ Map[
     If[# == 0, 1, Times @@ (u[[s + # + 1]] & /@ vs[#])] &, p, 1]];
Print[""];
Print["=== numeric validation of the ANF (s in [160, 2000]) ==="];
be = Count[Table[Mod[evalP[EV[36], s] - BitGet[W[36], 2 s], 2], {s, 160, 2000}], 1];
bo = Count[Table[Mod[evalP[OD[36], s] - BitGet[W[36], 2 s + 1], 2], {s, 160, 2000}], 1];
pt[{"EV36 mismatches", be}];
pt[{"OD36 mismatches", bo}];