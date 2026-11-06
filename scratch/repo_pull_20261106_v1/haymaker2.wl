(* haymaker2.wl -- symbolic ANF modulo the post-onset {3,5}-gap ideal *)

validQ[m_] := DigitCount[m, 2, 1] <= 1 ||
   (BitAnd[m, BitShiftRight[m, 1]] == 0 && BitAnd[m, BitShiftRight[m, 2]] == 0 &&
    BitAnd[m, BitShiftRight[m, 4]] == 0 && BitAnd[m, BitShiftRight[m, 7]] == 0);
xorList[l_] := If[l === {}, {}, Sort[Select[Tally[l], OddQ[#[[2]]] &][[All, 1]]]];
pAdd[p_, q_] := xorList[Join[p, q]];
pMul[p_, q_] := If[p === {} || q === {},
   {}, xorList[Select[Flatten[Outer[BitOr, p, q, 1]], validQ]]];
pShift[p_, d_] := Select[BitShiftLeft[#, d] & /@ p, validQ];
wts[m_] := DigitCount[m, 2, 1];
dgr[p_] := If[p === {}, -1, Max[wts /@ p]];
vars[m_] := Flatten[Position[Reverse[IntegerDigits[m, 2, 40]], 1] - 1];
txt[p_] := If[p === {}, "0", StringRiffle[
    Sort[If[# == 0, "1", StringJoin["v" <> ToString[#] & /@ Sort[vars[#]]]] & /@ p], " + "]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];

KMAX = 16;
EV[0] = {}; OD[0] = {}; EV[1] = {0}; OD[1] = {1, 0};
Do[EV[k] = pAdd[pAdd[pAdd[OD[k - 1], EV[k - 1]], EV[k - 2]], pMul[EV[k - 1], EV[k - 2]]];
   OD[k] = pAdd[pAdd[pAdd[pShift[EV[k - 1], 1], OD[k - 1]], OD[k - 2]],
      pMul[OD[k - 1], OD[k - 2]]], {k, 2, KMAX}];

tbl = Table[{k, dgr[EV[k]], dgr[OD[k]], Length[EV[k]], Length[OD[k]],
    If[dgr[EV[k]] <= 1 && dgr[OD[k]] <= 1, "AFFINE", "non"]}, {k, 1, KMAX}];

Print["=== ANF modulo {3,5}-gap ideal (no 1s at distance 1,2,4,7) ==="];
pt[{"k", "degE", "degO", "nE", "nO", "result"}];
Scan[pt, tbl];

Print[""];
Print["=== explicit forms while affine ==="];
Scan[(If[#[[2]] <= 1, Print["  R(", #[[1]], ",2s)   = ", txt[EV[#[[1]]]]]];
     If[#[[3]] <= 1, Print["  R(", #[[1]], ",2s+1) = ", txt[OD[#[[1]]]]]]) &, tbl];

Print[""];
Print["=== shifted copies of an earlier column (d>0) ==="];
Scan[Function[k, Module[{h = {}},
    Do[If[EV[k] == pShift[EV[j], d] && d > 0,
       AppendTo[h, "E" <> ToString[j] <> "+" <> ToString[d]]], {j, 1, k - 1}, {d, 1, k}];
    Do[If[EV[k] == pShift[OD[j], d] && d > 0,
       AppendTo[h, "O" <> ToString[j] <> "+" <> ToString[d]]], {j, 1, k - 1}, {d, 1, k}];
    If[h =!= {}, pt[{"k=" <> ToString[k], h}]]]], Range[2, KMAX]];

Print[""];
Print["=== first non-affine monomial per column ==="];
Scan[Function[k, Module[{q1, q2},
    q1 = Select[EV[k], wts[#] >= 2 &]; q2 = Select[OD[k], wts[#] >= 2 &];
    pt[{k, "E", If[q1 === {}, "affine", txt[{First[SortBy[q1, wts]]}]],
       "O", If[q2 === {}, "affine", txt[{First[SortBy[q2, wts]]}]]}]]],
  Range[1, KMAX]];

(* ===== numerical validation: evaluate each symbolic form on the REAL post-onset data ===== *)
driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[
   BitAnd[BitXor[BitShiftLeft[b, 1], BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
u = buildU[700];
a[t_] := If[EvenQ[t], 1, 1 - u[[(t - 1)/2 + 1]]];
KM2 = 40; TM2 = 1250;
RR = ConstantArray[0, {KM2 + 4, TM2 + 4}];
Do[RR[[k + 1, t + 1]] = a[t], {k, 0, 1}, {t, 0, TM2 + 2}];
Do[RR[[1, t + 1]] = 0, {t, 0, TM2 + 2}];
Do[RR[[k + 3, t + 1]] = BitXor[RR[[k + 2, t + 2]],
   BitOr[RR[[k + 2, t + 1]], RR[[k + 1, t + 1]]]], {k, 0, KM2 - 1}, {t, 0, TM2 + 1}];

evalPoly[p_, s_] := BitXor @@ Map[If[# == 0, 1,
     Times @@ (u[[s + # + 1]] & /@ vars[#])] &, p, 1] // (If[p === {}, 0, #] &);

Print[""];
Print["=== numeric validation of the symbolic forms on post-onset data (s = 146..600) ==="];
pt[{"k", "parity", "symbolic", "mismatches"}];
Scan[Function[k, Module[{bad},
    bad = Count[Table[Mod[evalPoly[EV[k], s] - RR[[k + 1, 2 s + 1]], 2], {s, 146, 600}], 1];
    pt[{k, "even", txt[EV[k]], bad}];
    bad = Count[Table[Mod[evalPoly[OD[k], s] - RR[[k + 1, 2 s + 2]], 2], {s, 146, 600}], 1];
    pt[{k, "odd", txt[OD[k]], bad}]]],
  Range[1, 12]];
