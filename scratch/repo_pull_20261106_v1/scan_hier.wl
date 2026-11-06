(* scan_hier.wl -- quotient hierarchy: {1,u} -> +q_s -> +p_{s+d}, d=0..8.
   Reports how many of the {1,u}-NOT rows in k=12..34 become exactly 0.          *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];
X = BitXor;

S = 60000; SMAX = S - 30; S0 = 160;
u = buildU[S];
aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
Wr[1] = FromDigits[Reverse[aBits], 2]; Wr[0] = 0;
Do[Wr[k + 2] = X[BitShiftRight[Wr[k + 1], 1], BitOr[Wr[k + 1], Wr[k]]], {k, 0, 40}];

DMAX = 26; NP = 8;      (* p shifts 0..NP *)
V4 = FromDigits[Reverse[u], 4];
Vs[d_] := BitShiftRight[V4, 2 d];
Vso[d_] := BitShiftLeft[Vs[d], 1];
EMa = (4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3;
OMa = BitShiftLeft[EMa, 1];

(* feature blocks: level 1 = {1,u}; 2 = +q_s; 3 = +p_0..p_NP *)
frow[s_, lvl_] := Join[{1}, Table[u[[s + d + 1]], {d, 0, DMAX}],
   If[lvl >= 2, {u[[s + 1]] u[[s + 4]]}, {}],
   If[lvl >= 3, Table[u[[s + d + 1]] u[[s + d + 12]], {d, 0, NP}], {}]];

test[k_, par_, lvl_] := Module[{rows, A, b, aug, rA, rAug, sol, rhs, mk, ff, nb},
   ff[d_] := If[par === "e", Vs[d], Vso[d]];
   mk = If[par === "e", EMa, OMa];
   rows = Table[S0 + j, {j, 0, SMAX - S0, 61}];
   A = Table[frow[s, lvl], {s, rows}];
   b = Table[BitGet[Wr[k], If[par === "e", 2 s, 2 s + 1]], {s, rows}];
   aug = Join[A, Transpose[{b}], 2];
   rA = MatrixRank[A, Modulus -> 2]; rAug = MatrixRank[aug, Modulus -> 2];
   If[rAug > rA, Return["NOT"]];
   sol = Mod[Quiet[LinearSolve[A, b, Modulus -> 2]], 2];
   If[Head[sol] === LinearSolve, Return["NOT"]];
   nb = 1 + (DMAX + 1);                 (* columns before the extras *)
   rhs = Fold[X, If[sol[[1]] == 1, mk, 0],
     Table[If[sol[[d + 2]] == 1, ff[d], 0], {d, 0, DMAX}]];
   If[lvl >= 2 && sol[[nb + 1]] == 1, rhs = X[rhs, BitAnd[ff[0], ff[3]]]];
   If[lvl >= 3, Do[If[sol[[nb + 1 + d + 1]] == 1,
       rhs = X[rhs, BitAnd[ff[d], ff[d + 11]]]], {d, 0, NP}]];
   DigitCount[BitAnd[X[BitAnd[Wr[k], mk], rhs], mk], 2, 1]];

Print["=== NOT rows in k=12..34 vs feature level ==="];
pt[{"k", "par", "{1,u}", "+q_s", "+q_s+p0..8"}];
c1 = 0; c2 = 0; c3 = 0;
Do[Module[{n0 = test[k, par, 1], n1 = test[k, par, 2], n2 = test[k, par, 3]},
    If[n0 === "NOT" || n0 > 0,
      c1++;
      If[n1 === 0, c2++];
      If[n2 === 0, c3++];
      pt[{k, par, n0, n1, n2}]]],
  {k, 12, 34}, {par, {"e", "o"}}];
Print[""];
pt[{"rows NOT with {1,u}", c1}];
pt[{"  cleared by +q_s", c2}];
pt[{"  cleared by +q_s + p_0..p_8", c3}];