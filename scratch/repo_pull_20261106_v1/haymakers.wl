(* haymakers.wl -- Wolfram Engine only.
   HAYMAKER 1: null-slice prefix-XOR transform on recon.
   Indexing convention fixed: R[[k+1, t+1]] = R(k,t), array is (KM+2) x (TM+2).  *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[
   BitAnd[BitXor[BitShiftLeft[b, 1], BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];

PrintTabs[l_] := Print[StringRiffle[ToString /@ l, "\t"]];

S = 4000;
u = buildU[S];
Print["symbols ", Length[u], "  checkpoints ", u[[{1, 2, 3, 147, 152, 154, 155, 158}]]];
a[t_] := If[EvenQ[t], 1, 1 - u[[(t - 1)/2 + 1]]];

KM = 400; TM = 400;
makeR[aF_] := Module[{RR = ConstantArray[0, {KM + 4, TM + 4}]},
   Do[RR[[k + 1, t + 1]] = aF[t], {k, 0, 1}, {t, 0, TM + 2}];
   Do[RR[[1, t + 1]] = 0, {t, 0, TM + 2}];
   Do[RR[[k + 3, t + 1]] = BitXor[RR[[k + 2, t + 2]],
      BitOr[RR[[k + 2, t + 1]], RR[[k + 1, t + 1]]]],
     {k, 0, KM - 1}, {t, 0, TM + 1}];
   RR];
R = makeR[a];
(* self-check against the plain definition *)
PrintTabs[{"self-check R(1,0),R(2,0),R(3,0),R(4,0)",
  {R[[2, 1]], R[[3, 1]], R[[4, 1]], R[[5, 1]]}}];
PrintTabs[{"u_0,u_1 and R(2,0),R(2,1)", {u[[1]], u[[2]], R[[3, 1]], R[[3, 2]]}}];

(* ================= HAYMAKER 1 ================= *)
Print[""];
Print["=== HAYMAKER 1: null slice S_m(k) = R(k, m-k) ==="];
Sf[m_, k_] := R[[k + 1, m - k + 1]];

bad1 = 0;
Do[If[BitXor[Sf[m, k + 2], Sf[m, k + 1]] =!=
     BitOr[If[m - 1 >= 0, Sf[m - 1, k + 1], 0], If[m - 2 >= 0, Sf[m - 2, k], 0]], bad1++],
  {m, 2, 300}, {k, 0, m - 2}];
PrintTabs[{"prefix-XOR identity violations (m<=300)", bad1}];

(* row-0 telescoping: a(m-1) xor a(m-2) xor OR_{j=2..m-1}(...) *)
row0check[idxF_] := Module[{bad = 0, tot},
   Do[tot = BitXor[a[m - 1], a[m - 2]];
    Do[tot = BitXor[tot, BitOr[Sf[m - 1, j], Sf[m - 2, j - 1]]], {j, 2, m - 1}];
    If[tot != Sf[m, m], bad++],
    {m, 3, 200}];
   bad];
PrintTabs[{"row-0 with a(m-1) xor a(m-2) explicitly", row0check[Null]}];
idxBad1 = Module[{bad = 0, tot},
   Do[tot = u[[Quotient[m - 1, 2] + 1]];
    Do[tot = BitXor[tot, BitOr[Sf[m - 1, j], Sf[m - 2, j - 1]]], {j, 2, m - 1}];
    If[tot != Sf[m, m], bad++], {m, 3, 200}]; bad];
idxBad2 = Module[{bad = 0, tot},
   Do[tot = u[[Quotient[m - 2, 2] + 1]];
    Do[tot = BitXor[tot, BitOr[Sf[m - 1, j], Sf[m - 2, j - 1]]], {j, 2, m - 1}];
    If[tot != Sf[m, m], bad++], {m, 3, 200}]; bad];
PrintTabs[{"row-0 with u_{floor((m-1)/2)}", idxBad1}];
PrintTabs[{"row-0 with u_{floor((m-2)/2)}", idxBad2}];

(* FinSupp half-width: R(k,t)=0 for k > Kmax+t  =>  slice m: zero above k>floor((m+Kmax)/2) *)
KmaxTest = 40;
aFin = Table[If[t <= KmaxTest, a[t], 0], {t, 0, TM + 2}];
Rf = makeR[Function[t, aFin[[t + 1]]]];
viol = 0;
Do[If[k > Quotient[m + KmaxTest, 2] && Rf[[k + 1, m - k + 1]] != 0, viol++],
  {m, 2, 250}, {k, 1, m}];
PrintTabs[{"FinSupp half-width violations (Kmax=40)", viol}];