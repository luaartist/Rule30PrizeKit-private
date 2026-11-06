(* finsupp_dir.wl -- which part of the null slice vanishes when the DRIVER is truncated?
   recon a k t depends on a(t..t+k-1).  With a(t)=0 for t>Kmax: R(k,t)=0 for t>Kmax,
   i.e. for k < m-Kmax in slice m=t+k.  That is the BOTTOM, not the top.            *)
driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
u = buildU[600];
a[t_] := If[EvenQ[t], 1, 1 - u[[(t - 1)/2 + 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];

KM = 60; TM = 600; Kmax = 40;
mk[aF_] := Module[{RR = ConstantArray[0, {KM + 4, TM + 4}]},
   Do[RR[[k + 1, t + 1]] = aF[t], {k, 0, 1}, {t, 0, TM + 2}];
   Do[RR[[1, t + 1]] = 0, {t, 0, TM + 2}];
   Do[RR[[k + 3, t + 1]] = BitXor[RR[[k + 2, t + 2]],
      BitOr[RR[[k + 2, t + 1]], RR[[k + 1, t + 1]]]], {k, 0, KM - 1}, {t, 0, TM + 1}];
   RR];
aFin = Table[If[t <= Kmax, a[t], 0], {t, 0, TM + 2}];
Rf = mk[Function[t, aFin[[t + 1]]]];
Sa[m_, k_] := Rf[[k + 1, m - k + 1]];

Print["=== where does the null slice vanish when the driver is truncated at Kmax=40? ==="];
vTop = 0; vBot = 0; vMid = 0;
Do[If[k > Quotient[m + Kmax, 2] && Sa[m, k] != 0, vTop++];
   If[k < m - Kmax && Sa[m, k] != 0, vBot++];
   If[k >= m - Kmax && k <= Quotient[m + Kmax, 2] && Sa[m, k] != 0, vMid++],
  {m, 2, 55}, {k, 1, m}];
pt[{"claimed TOP half (k>floor((m+Kmax)/2)) nonzero count", vTop}];
pt[{"actual BOTTOM (k<m-Kmax) nonzero count", vBot}];
pt[{"middle band (m-Kmax <= k <= floor((m+Kmax)/2)) nonzero count", vMid}];

Print[""];
Print["=== direct test: is R(k,t)=0 whenever t > Kmax, for every k? ==="];
bad = 0;
Do[If[t > Kmax && Rf[[k + 1, t + 1]] != 0, bad++], {k, 1, 55}, {t, 0, 300}];
pt[{"violations of (t>Kmax => R=0)", bad}];

Print[""];
Print["=== and the FinSupp SHAPE claim 'R(k,t)=0 for k>Kmax+t' on this object: ==="];
bad2 = 0;
Do[If[k > Kmax + t && Rf[[k + 1, t + 1]] != 0, bad2++], {k, 1, 55}, {t, 0, 300}];
pt[{"violations of (k>Kmax+t => R=0)", bad2}];