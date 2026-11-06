(* solve36.wl -- solve over GF(2) for the exact form of R(36,2s+1) in the span
   {1, u_{s+d}, q_{s+d}, p_{s+d}}.  Decides whether the 10 lower quadratics really annihilate. *)

driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[BitAnd[BitXor[BitShiftLeft[b, 1],
    BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];
pt[l_] := Print[StringRiffle[ToString /@ l, "\t"]];
X = BitXor;

S = 60000; SMAX = S - 25; S0 = 160;
u = buildU[S];
aBits = Table[If[EvenQ[t], 1, 1 - u[[Quotient[t - 1, 2] + 1]]], {t, 0, 2 S + 2}];
Wr[1] = FromDigits[Reverse[aBits], 2]; Wr[0] = 0;
Do[Wr[k + 2] = X[BitShiftRight[Wr[k + 1], 1], BitOr[Wr[k + 1], Wr[k]]], {k, 0, 40}];

DMAX = 24;
featNames = Join[{"1"}, Table["u" <> ToString[d], {d, 0, DMAX}],
   Table["q" <> ToString[d], {d, 0, DMAX}], Table["p" <> ToString[d], {d, 0, DMAX}]];
featVal[s_] := Join[{1}, Table[u[[s + d + 1]], {d, 0, DMAX}],
   Table[u[[s + d + 1]] u[[s + d + 4]], {d, 0, DMAX}],
   Table[u[[s + d + 1]] u[[s + d + 12]], {d, 0, DMAX}]];

target[s_] := BitGet[Wr[36], 2 s + 1];
rows = Range[S0, S0 + 399];
A = Table[featVal[s], {s, rows}];
b = Table[target[s], {s, rows}];
aug = Transpose[Join[Transpose[A], {b}]];
rr = RowReduce[aug, Modulus -> 2];
ncol = Length[featNames] + 1;
inconsistent = AnyTrue[rr, (#[[ncol]] == 1 && Total[Most[#]] == 0) &];

Print["=== GF(2) consistency: is R(36,2s+1) in span{1,u,q,p}, |d|<=24 ? ==="];
pt[{"features", Length[featNames]}];
pt[{"sample rows", Length[rows]}];
pt[{"consistent?", ! inconsistent}];

If[! inconsistent,
  pivCol = Table[FirstPosition[rr[[i, 1 ;; ncol - 1]], 1][[1]], {i, 1, Length[rr]}];
  sol = Table[0, {ncol - 1}];
  Do[If[ListQ[pivCol[[i]]], sol[[pivCol[[i]]]] = rr[[i, ncol]]], {i, 1, Length[rr]}];
  sel = Select[Range[ncol - 1], sol[[#]] == 1 &];
  Print[""];
  Print["=== exact representation ==="];
  Print["  R(36,2s+1) = ", StringRiffle[featNames[[sel]], " + "]];
  (* bit-parallel verification over the full range *)
  V4 = FromDigits[Reverse[u], 4];
  Vs[d_] := BitShiftRight[V4, 2 d];
  Vso[d_] := BitShiftLeft[Vs[d], 1];
  OM = BitShiftLeft[(4^(SMAX + 1) - 1)/3 - (4^(S0 - 1) - 1)/3, 1];
  val[name_] := Which[
    name === "1", OM,
    StringTake[name, 1] === "u", Vso[ToExpression[StringDrop[name, 1]]],
    StringTake[name, 1] === "q", BitAnd[Vso[ToExpression[StringDrop[name, 1]]],
      Vso[ToExpression[StringDrop[name, 1]] + 3]],
    StringTake[name, 1] === "p", BitAnd[Vso[ToExpression[StringDrop[name, 1]]],
      Vso[ToExpression[StringDrop[name, 1]] + 11]]];
  rhs = If[sel === {}, 0, Fold[X, val[featNames[[sel[[1]]]]],
     val /@ featNames[[sel[[2 ;;]]]]]];
  pt[{"full-range verification vs Wr[36] odd bits (expect 0)",
    DigitCount[BitAnd[X[Wr[36], rhs], OM], 2, 1]}]];
