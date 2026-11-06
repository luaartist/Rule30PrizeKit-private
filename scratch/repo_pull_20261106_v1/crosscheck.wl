(* crosscheck.wl -- verify the hand-derived post-onset table on s >= 150.
   Packed recon: bit t of W_k is R(k,t);  W_{k+2} = (W_{k+1} >>> 1) XOR (W_{k+1} OR W_k).
   KEY: FromDigits[Reverse[u], 4] has bit 2s = u_s, so it interleaves correctly with
   even/odd time masks.  (Base 2 would put u_s at bit s -- that was the earlier bug.)   *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[
   BitAnd[BitXor[BitShiftLeft[b, 1], BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];

S = 60000; SMAX = S - 10;            (* stay inside the cone *)
u = buildU[S];
Print["symbols ", Length[u], "   physical steps ", 2 S + 1, "   s range [150,", SMAX, "]"];
PrintTabs0 = Null;

aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
W[1] = FromDigits[Reverse[aBits], 2]; W[0] = 0;
Do[W[k + 2] = BitXor[BitShiftRight[W[k + 1], 1], BitOr[W[k + 1], W[k]]], {k, 0, 12}];

(* base-4 packing: bit 2s of V4 is u_s *)
V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];                    (* bit 2s = u_{s+d} *)
Vso[d_] := BitShiftLeft[Vs[d], 1];                   (* bit 2s+1 = u_{s+d} *)

EM = (4^(SMAX + 1) - 1)/3 - (4^150 - 1)/3;           (* even positions s in [150,SMAX] *)
OM = BitShiftLeft[EM, 1];                            (* odd positions t = 2s+1 *)

chkE[P_, rhs_] := DigitCount[BitAnd[BitXor[P, rhs], EM], 2, 1];
chkO[P_, rhs_] := DigitCount[BitAnd[BitXor[P, rhs], OM], 2, 1];
E0 = EM; O0 = OM;

Print[""];
Print["=== THE THREE REQUESTED CHECKS ==="];
pt[{"R(8,2s+1)=0        mismatches", chkO[W[8], 0]}];
pt[{"R(9,2s)=1          mismatches", chkE[W[9], E0]}];
pt[{"R(11,2s)=R(13,2s)  mismatches",
  DigitCount[BitAnd[BitXor[W[11], W[13]], EM], 2, 1]}];

Print[""];
Print["=== full even-step table ==="];
ev = {
   {"R(1,2s)=1", chkE[W[1], E0]},
   {"R(2,2s)=u_s", chkE[W[2], Vs[0]]},
   {"R(3,2s)=1+u_s", chkE[W[3], BitXor[Vs[0], E0]]},
   {"R(4,2s)=u_{s+1}", chkE[W[4], Vs[1]]},
   {"R(5,2s)=1+u_s", chkE[W[5], BitXor[Vs[0], E0]]},
   {"R(6,2s)=u_s+u_{s+1}+u_{s+2}", chkE[W[6], BitXor[Vs[0], BitXor[Vs[1], Vs[2]]]]},
   {"R(7,2s)=1+u_{s+2}", chkE[W[7], BitXor[Vs[2], E0]]},
   {"R(8,2s)=u_{s+2}+u_{s+3}", chkE[W[8], BitXor[Vs[2], Vs[3]]]},
   {"R(9,2s)=1", chkE[W[9], E0]},
   {"R(10,2s)=u_{s+2}+u_{s+4}", chkE[W[10], BitXor[Vs[2], Vs[4]]]},
   {"R(11,2s)=1+u_{s+2}+u_{s+4}", chkE[W[11], BitXor[BitXor[Vs[2], Vs[4]], E0]]},
   {"R(12,2s)=u_{s+3}+u_{s+5}", chkE[W[12], BitXor[Vs[3], Vs[5]]]},
   {"R(13,2s)=1+u_{s+2}+u_{s+4}", chkE[W[13], BitXor[BitXor[Vs[2], Vs[4]], E0]]}};
pt /@ ev;

Print[""];
Print["=== full odd-step table ==="];
od = {
   {"R(1,2s+1)=1+u_s", chkO[W[1], BitXor[Vso[0], O0]]},
   {"R(2,2s+1)=u_s", chkO[W[2], Vso[0]]},
   {"R(3,2s+1)=1+u_{s+1}", chkO[W[3], BitXor[Vso[1], O0]]},
   {"R(4,2s+1)=0", chkO[W[4], 0]},
   {"R(5,2s+1)=1+u_{s+1}+u_{s+2}", chkO[W[5], BitXor[BitXor[Vso[1], Vso[2]], O0]]},
   {"R(6,2s+1)=u_{s+2}", chkO[W[6], Vso[2]]},
   {"R(7,2s+1)=1+u_{s+2}+u_{s+3}", chkO[W[7], BitXor[BitXor[Vso[2], Vso[3]], O0]]},
   {"R(8,2s+1)=0", chkO[W[8], 0]},
   {"R(9,2s+1)=1+u_{s+2}+u_{s+4}", chkO[W[9], BitXor[BitXor[Vso[2], Vso[4]], O0]]},
   {"R(10,2s+1)=u_{s+2}+u_{s+4}", chkO[W[10], BitXor[Vso[2], Vso[4]]]},
   {"R(11,2s+1)=1+u_{s+3}+u_{s+5}", chkO[W[11], BitXor[BitXor[Vso[3], Vso[5]], O0]]}};
pt /@ od;
