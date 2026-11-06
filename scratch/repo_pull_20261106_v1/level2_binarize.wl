(* level2_binarize.wl -- Wolfram Engine only.
   (1) verify p_{3,5}(4) = 9 = 7 bulk + 2 transient
   (2) binarize b_j = 1_{r_j = 3} and run p_full/p_half + hapax at m = 2..10  *)

driver[t_] := If[EvenQ[t], 1, 0]

stepForce[t_, b_] := BitOr[
   BitAnd[BitXor[BitShiftLeft[b, 1], BitOr[b, BitShiftRight[b, 1]]], -2],
   driver[t]];

buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B];
          If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];

S = 100000;
tw = AbsoluteTiming[u = buildU[S]][[1]];
Print["symbols ", Length[u], "  built in ", tw, " s"];
Print["checkpoints -> ", u[[{1, 2, 3, 147, 152, 154, 155, 158}]]];

pos0 = Flatten[Position[u, 1]] - 1;
gaps = Differences[pos0];
post = Select[Transpose[{Most[pos0], gaps}], #[[1]] >= 146 &][[All, 2]];
Print["post-onset gaps ", Length[post], "  alphabet ", Union[post]];

(* ---------- (1) p_{3,5}(4) = 9 = 7 + 2 ---------- *)
w4 = DeleteDuplicates[Partition[post, 4, 1]];
str = StringJoin[ToString /@ #] &;
no33 = Select[w4, FreeQ[Partition[#, 2, 1], {3, 3}] &];
y33 = Select[w4, ! FreeQ[Partition[#, 2, 1], {3, 3}] &];
Print["p(4) = ", Length[w4], "   without33 = ", Length[no33], " ", Sort[str /@ no33]];
Print["             with33   = ", Length[y33], " ", Sort[str /@ y33],
  "   -> 7+2=9: ", Length[no33] == 7 && Length[y33] == 2];
Print["3553 present? ", MemberQ[w4, {3, 5, 5, 3}]];

(* ---------- (2) binarize ---------- *)
threes = Flatten[Position[post, 3]];
r = Differences[threes] - 1;
Print["level-2 gaps ", Length[r], "   r=0 at index ", Flatten[Position[r, 0]],
  "   r=2 absent? ", ! MemberQ[r, 2]];
sz = Sort[Tally[r]];
Print["odd-r share: ", N[Total[Select[sz, OddQ[#[[1]]] &][[All, 2]]]/Length[r]]];

b = If[# == 3, 1, 0] & /@ r;
Print["b_j length ", Length[b], "  #ones ", Total[b],
  "  (", N[Total[b]/Length[b]], ")"];

comp[seq_, m_] := Length[DeleteDuplicates[Partition[seq, m, 1]]];
hap[seq_, m_] := Count[Tally[Partition[seq, m, 1]][[All, 2]], 1];

row[seq_, m_] := Module[{w = Partition[seq, m, 1], pf, ph, hp},
   pf = comp[seq, m]; ph = comp[Take[seq, Quotient[Length[seq], 2]], m];
   hp = hap[seq, m];
   {m, pf, 2^m, ph, NumberForm[N[pf/ph], {5, 2}],
    hp, NumberForm[N[100 hp/pf], {5, 1}], If[pf == 2^m, "ALL", ""]}];

PrintTabs[l_] := Print[StringRiffle[ToString /@ l, "\t"]];

Print[""];
PrintTabs[{"m", "p_full", "2^m", "p_half", "f/h", "hapax", "%hapax", "saturated?"}];
Scan[(PrintTabs[row[b, #]]) &, {2, 3, 4, 5, 6, 7, 8, 10, 12}];

Print[""];
Print["which length-8 binary words are MISSING from b_j?"];
all8 = Tuples[{0, 1}, 8];
have8 = DeleteDuplicates[Partition[b, 8, 1]];
miss8 = Complement[all8, have8];
Print["  missing ", Length[miss8], " of 256: ",
  StringRiffle[StringJoin[ToString /@ #] & /@ miss8, ", "]];

Print[""];
Print["contrast: same diagnostics on r_j itself (alphabet 28 symbols)"];
PrintTabs[{"m", "p_full", "p_half", "f/h", "hapax", "%hapax"}];
Do[Module[{pf = comp[r, m], ph = comp[Take[r, Quotient[Length[r], 2]], m],
    hp = hap[r, m]},
   PrintTabs[{m, pf, ph, NumberForm[N[pf/ph], {5, 2}], hp,
     NumberForm[N[100 hp/pf], {5, 1}]}]],
  {m, 2, 10, 2}];

Print[""];
Print["r distribution (value, count, share):"];
Scan[PrintTabs[{#[[1]], #[[2]],
     NumberForm[N[100 #[[2]]/Length[r]], {5, 2}], "%%"}] &, Sort[Tally[r]]];