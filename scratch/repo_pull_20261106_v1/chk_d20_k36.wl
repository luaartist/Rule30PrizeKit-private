(* chk_d20_k36.wl -- (1) d=11,13,15,16,18,20 identities; (2) k=36 odd linear collapse;
   (3) GENUINE row-0 FinSupp null-slice test (spatial cutoff at t=0), plus the honest
       Kmax lower bound on the real u_empty.  BitXor is variadic: no bracket nesting.  *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];
X = BitXor;

S = 60000; SMAX = S - 25; S0 = 160;
u = buildU[S];
V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
Vso[d_] := BitShiftLeft[Vs[d], 1];
EM = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;
OM = BitShiftLeft[EM, 1];
Qe[d_] := BitAnd[Vs[d], Vs[d + 3]];
Pe[d_] := BitAnd[Vs[d], Vs[d + 11]];
Po[d_] := BitAnd[Vso[d], Vso[d + 11]];
chkE[P_, rhs_] := DigitCount[BitAnd[X[P, rhs], EM], 2, 1];
chkO[P_, rhs_] := DigitCount[BitAnd[X[P, rhs], OM], 2, 1];
lin8[d_] := BitXor[EM, Vs[d], Vs[d + 2], Vs[d + 4], Vs[d + 6], Vs[d + 8]];

Print["=== 1. exact identities for d = 11, 13, 15, 16, 18, 20  (s >= 160) ==="];
pt[{"counts: p_0", DigitCount[BitAnd[Pe[0], EM], 2, 1]}];
pt[{"d=11: u_s u_{s+11} == q_s q_{s+8}", chkE[Pe[0], BitAnd[Qe[0], Qe[8]]]}];
pt[{"d=13: u_s u_{s+13} == lin8_0 + q_{10} + p_0 + p_2",
  chkE[BitAnd[Vs[0], Vs[13]], BitXor[lin8[0], Qe[10], Pe[0], Pe[2]]]}];
pt[{"d=15: u_s u_{s+15} == u_0 + lin8_0 + q_{10} + p_2",
  chkE[BitAnd[Vs[0], Vs[15]], BitXor[Vs[0], lin8[0], Qe[10], Pe[2]]]}];
pt[{"d=16: u_s u_{s+16} == p_0 + p_5", chkE[BitAnd[Vs[0], Vs[16]], X[Pe[0], Pe[5]]]}];
pt[{"d=18: u_s u_{s+18} == lin8_0 + lin8_10 + p_0+p_2+p_5+p_7",
  chkE[BitAnd[Vs[0], Vs[18]], BitXor[lin8[0], lin8[10], Pe[0], Pe[2], Pe[5], Pe[7]]]}];
pt[{"d=20: u_s u_{s+20} == u_0 + lin8_0 + lin8_10 + p_2 + p_7",
  chkE[BitAnd[Vs[0], Vs[20]], BitXor[Vs[0], lin8[0], lin8[10], Pe[2], Pe[7]]]}];

Print[""];
Print["=== 2. k = 36 odd: R(36,2s+1) = L_36(u) + p_{s+6} ==="];
aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
Wr[1] = FromDigits[Reverse[aBits], 2]; Wr[0] = 0;
Do[Wr[k + 2] = X[BitShiftRight[Wr[k + 1], 1], BitOr[Wr[k + 1], Wr[k]]], {k, 0, 99}];
lin36o = BitXor[OM, Vso[5], Vso[6], Vso[7], Vso[8], Vso[10], Vso[12], Vso[14],
   Vso[16], Vso[17]];
pt[{"count of p_{s+6} in range", DigitCount[BitAnd[Po[6], OM], 2, 1]}];
pt[{"R(36,2s+1) vs pure linear L_36  (expect 29)", chkO[Wr[36], lin36o]}];
pt[{"R(36,2s+1) vs L_36 + p_{s+6}     (expect 0)", chkO[Wr[36], X[lin36o, Po[6]]]}];

Print[""];
Print["=== 3. GENUINE row-0 FinSupp null-slice test (spatial cutoff at t = 0) ==="];
Kmax = 20; Mslice = 120;
row0 = Table[If[k <= Kmax, Mod[k, 2], 0], {k, 0, Mslice + 5}];
grid = ConstantArray[0, {Mslice + 2, Mslice + 8}];
Do[grid[[1, k + 1]] = row0[[k + 1]], {k, 0, Mslice + 5}];
Do[grid[[t + 1, k + 1]] = BitXor[grid[[t, k + 2]],
    BitOr[grid[[t, k + 1]], grid[[t, k]]]], {t, 1, Mslice}, {k, 1, Mslice}];
topN = Sum[If[2 k > m + Kmax, grid[[m - k + 1, k + 1]], 0], {m, 2, Mslice}, {k, 1, m}];
botN = Sum[If[2 k <= m + Kmax, grid[[m - k + 1, k + 1]], 0], {m, 2, Mslice}, {k, 1, m}];
pt[{"synthetic row-0 FinSupp, TOP half (2k > m+Kmax) nonzeros (expect 0)", topN}];
pt[{"synthetic row-0 FinSupp, BOTTOM half nonzeros", botN}];

Print[""];
Print["=== the same test on the REAL u_empty recon: lower bound on Kmax ==="];
ctz[k_] := Module[{w = Wr[k], c = 0}, If[w == 0, Return[Missing[]]];
   While[BitAnd[w, 1] == 0, w = BitShiftRight[w, 1]; c++]; c];
lowers = Table[{k, ctz[k]}, {k, 1, 99}];
Print["   FinSupp(Psi empty) needs R(k,0)=0 for k>Kmax, i.e. every 1 at (k,t) gives Kmax >= k-t;"];
pt[{"max over k<=99 of (k - first t with R(k,t)=1)",
  Max[Select[#[[1]] - #[[2]] & /@ Select[lowers, ListQ], NumericQ]]}];
pt[{"is R(k,0)=1 for some k<=99?  (a direct FinSupp refutation at that depth)",
  Select[Table[k, {k, 1, 99}], ctz[#] == 0 &]}];