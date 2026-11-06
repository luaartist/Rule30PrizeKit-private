driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1], BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1}, Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
S = 20000; SMAX = S - 35; S0 = 170;
u = buildU[S];
Print["u ok ", Length[u]];
PMAX = 12;
t0 = AbsoluteTime[];
pHit = Select[Range[S0, SMAX], AnyTrue[Table[u[[s + d + 1]] u[[s + d + 12]], {d, 0, PMAX}], # == 1 &]];
Print["pHit ", Length[pHit], "  time ", AbsoluteTime[] - t0];
grid = Table[S0 + j, {j, 0, SMAX - S0, 401}];
Print["rows ", Length[Union[grid, pHit]]];
