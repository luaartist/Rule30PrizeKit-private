(* quadcheck.wl -- verify q_s = v_s v_{s+3} identities and the k=12,13 quadratic terms.
   Same base-4 packing: bit 2s = u_s.  Product = BitAnd (digits are 0/1).           *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[
   BitAnd[BitXor[BitShiftLeft[b, 1], BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];

S = 60000; SMAX = S - 10;
u = buildU[S];
aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
W[1] = FromDigits[Reverse[aBits], 2]; W[0] = 0;
Do[W[k + 2] = BitXor[BitShiftRight[W[k + 1], 1], BitOr[W[k + 1], W[k]]], {k, 0, 12}];
V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
Vso[d_] := BitShiftLeft[Vs[d], 1];
EM = (4^(SMAX + 1) - 1)/3 - (4^150 - 1)/3;
OM = BitShiftLeft[EM, 1];

(* q_s = v_s v_{s+3} = gap-3 indicator *)
Q = BitAnd[Vs[0], Vs[3]];
Print["=== the three requested checks (recap) ==="];
pt[{"R(8,2s+1)=0", DigitCount[BitAnd[W[8], OM], 2, 1]}];
pt[{"R(9,2s)=1", DigitCount[BitAnd[BitXor[W[9], EM], EM], 2, 1]}];
pt[{"R(11,2s)=R(13,2s)", DigitCount[BitAnd[BitXor[W[11], W[13]], EM], 2, 1]}];

Print[""];
Print["=== q_s = v_s v_{s+3} identities ==="];
(* (a) q_s is exactly the gap-3 indicator *)
ind = ConstantArray[0, S + 1];
posn = Flatten[Position[u, 1]];                 (* 1-based *)
Do[If[posn[[i + 1]] - posn[[i]] == 3, ind[[posn[[i]]]] = 1], {i, 1, Length[posn] - 1}];
G3 = FromDigits[Reverse[ind], 4];
pt[{"(a) q_s == gap-3 indicator", DigitCount[BitAnd[BitXor[Q, G3], EM], 2, 1]}];

(* (b) q_s + q_{s+1} = 1 + v_s + v_{s+1} + v_{s+2} + v_{s+3} + v_{s+4} *)
lhs = BitXor[Q, BitShiftRight[Q, 2]];
rhs = BitXor[EM, BitXor[Vs[0], BitXor[Vs[1], BitXor[Vs[2], BitXor[Vs[3], Vs[4]]]]]];
pt[{"(b) q_s+q_{s+1} = 1+sum v_{s..s+4}", DigitCount[BitAnd[BitXor[lhs, rhs], EM], 2, 1]}];

(* (c) q_s + q_{s+2} = v_s + v_{s+5} *)
lhs2 = BitXor[Q, BitShiftRight[Q, 4]];
rhs2 = BitXor[Vs[0], Vs[5]];
pt[{"(c) q_s+q_{s+2} = v_s+v_{s+5}", DigitCount[BitAnd[BitXor[lhs2, rhs2], EM], 2, 1]}];

(* (d) q_s q_{s+1} = 0  (no 33) and q_s q_{s+2} = 0 (no 10101) *)
pt[{"(d) q_s q_{s+1} = 0", DigitCount[BitAnd[BitAnd[Q, BitShiftRight[Q, 2]], EM], 2, 1]}];
pt[{"    q_s q_{s+2} = 0", DigitCount[BitAnd[BitAnd[Q, BitShiftRight[Q, 4]], EM], 2, 1]}];

Print[""];
Print["=== the first surviving quadratic terms ==="];
(* R(12,2s+1) = v_{s+2} v_{s+5} *)
pt[{"R(12,2s+1) = v_{s+2}v_{s+5}", DigitCount[BitAnd[BitXor[W[12],
     BitAnd[Vso[2], Vso[5]]], OM], 2, 1]}];
(* R(13,2s+1) = 1 + v_{s+3} + v_{s+6} + v_{s+2}v_{s+5} *)
pt[{"R(13,2s+1) = 1+v_{s+3}+v_{s+6}+v_{s+2}v_{s+5}", DigitCount[BitAnd[BitXor[W[13],
     BitXor[BitXor[Vso[3], Vso[6]], BitXor[BitAnd[Vso[2], Vso[5]], OM]]], OM], 2, 1]}];
(* the corresponding even-step forms for k=14,15 *)
pt[{"R(14,2s) = v_{s+2}+v_{s+3}+v_{s+5}+v_{s+6}", DigitCount[BitAnd[BitXor[W[14],
     BitXor[BitXor[Vs[2], Vs[3]], BitXor[Vs[5], Vs[6]]]], EM], 2, 1]}];
pt[{"R(15,2s) = 1+v_{s+6}", DigitCount[BitAnd[BitXor[W[15], BitXor[Vs[6], EM]], EM], 2, 1]}];