(* diag13.wl -- true ANF for k = 12..16 (both parities), then numeric verification. *)

validQ[m_] := DigitCount[m, 2, 1] <= 1 ||
   (BitAnd[m, BitShiftRight[m, 1]] == 0 && BitAnd[m, BitShiftRight[m, 2]] == 0 &&
    BitAnd[m, BitShiftRight[m, 4]] == 0 && BitAnd[m, BitShiftRight[m, 7]] == 0);
xorList[l_] := If[l === {}, {}, Sort[Select[Tally[l], OddQ[#[[2]]] &][[All, 1]]]];
pAdd[p_, q_] := xorList[Join[p, q]];
pMul[p_, q_] := If[p === {} || q === {}, {},
   xorList[Select[Flatten[Outer[BitOr, p, q, 1]], validQ]]];   (* OR = idempotent AND *)
pShift[p_, d_] := Select[BitShiftLeft[#, d] & /@ p, validQ];
wts[m_] := DigitCount[m, 2, 1];
dgr[p_] := If[p === {}, -1, Max[wts /@ p]];
vars[m_] := Flatten[Position[Reverse[IntegerDigits[m, 2, 40]], 1] - 1];
txt[p_] := If[p === {}, "0", StringRiffle[Sort[If[# == 0, "1",
      StringJoin["v" <> ToString[#] & /@ Sort[vars[#]]]] & /@ p], " + "]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];

KMAX = 16;
EV[0] = {}; OD[0] = {}; EV[1] = {0}; OD[1] = {1, 0};
Do[EV[k] = pAdd[pAdd[pAdd[OD[k - 1], EV[k - 1]], EV[k - 2]], pMul[EV[k - 1], EV[k - 2]]];
   OD[k] = pAdd[pAdd[pAdd[pShift[EV[k - 1], 1], OD[k - 1]], OD[k - 2]],
      pMul[OD[k - 1], OD[k - 2]]], {k, 2, KMAX}];

Print["=== printed ANF, k = 11..16 ==="];
pt[{"k", "degE", "degO", "even", "odd"}];
Scan[(pt[{#, dgr[EV[#]], dgr[OD[#]], txt[EV[#]], txt[OD[#]]}]) &, Range[11, 16]];

(* ---- numeric verification ---- *)
driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
S = 20000; SMAX = S - 10;
u = buildU[S];
aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
W[1] = FromDigits[Reverse[aBits], 2]; W[0] = 0;
Do[W[k + 2] = BitXor[BitShiftRight[W[k + 1], 1], BitOr[W[k + 1], W[k]]], {k, 0, 14}];

evalP[p_, s_] := If[p === {}, 0, BitXor @@ Map[
     If[# == 0, 1, Times @@ (u[[s + # + 1]] & /@ vars[#])] &, p, 1]];
Print[""];
Print["=== numeric validation of the printed forms, s in [150,", SMAX, "] ==="];
pt[{"k", "parity", "mismatches"}];
Scan[Function[k, Module[{be, bo},
    be = Count[Table[Mod[evalP[EV[k], s] - BitGet[W[k], 2 s], 2], {s, 150, SMAX}], 1];
    bo = Count[Table[Mod[evalP[OD[k], s] - BitGet[W[k], 2 s + 1], 2], {s, 150, SMAX}], 1];
    pt[{k, "even", be}]; pt[{k, "odd", bo}]]], Range[11, 16]];