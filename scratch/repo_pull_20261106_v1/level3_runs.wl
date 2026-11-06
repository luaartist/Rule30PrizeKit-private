(* zero-run structure of b_j -- the level-3 constraint *)
driver[t_] := If[EvenQ[t], 1, 0]
stepForce[t_, b_] := BitOr[
   BitAnd[BitXor[BitShiftLeft[b, 1], BitOr[b, BitShiftRight[b, 1]]], -2], driver[t]];
buildU[S_] := Module[{B = 1},
  Reap[Do[B = stepForce[t + 1, B]; If[EvenQ[t], Sow[BitGet[B, 1]]], {t, 0, 2 S}]][[2, 1]]];

S = 100000;
u = buildU[S];
pos0 = Flatten[Position[u, 1]] - 1;
gaps = Differences[pos0];
post = Select[Transpose[{Most[pos0], gaps}], #[[1]] >= 146 &][[All, 2]];
threes = Flatten[Position[post, 3]];
r = Differences[threes] - 1;
b = If[# == 3, 1, 0] & /@ r;

PrintTabs[l_] := Print[StringRiffle[ToString /@ l, "\t"]];
PrintTabs[{"statistic", "value"}];

(* runs *)
runs[seq_] := Module[{sp = Split[seq]}, Transpose[{sp[[All, 1]], Length /@ sp}]];
rz = Select[runs[b], #[[1]] == 0 &][[All, 2]];
r1 = Select[runs[b], #[[1]] == 1 &][[All, 2]];
PrintTabs[{"max zero-run", Max[rz]}];
PrintTabs[{"zero-run distribution", Sort[Tally[rz]]}];
PrintTabs[{"max one-run", Max[r1]}];
PrintTabs[{"one-run distribution", Sort[Tally[r1]]}];
PrintTabs[{"#zero-runs", Length[rz]}];
PrintTabs[{"#one-runs", Length[r1]}];

(* is the zero-run set contiguous from 1 to max? *)
PrintTabs[{"zero-run values seen", Union[rz]}];
PrintTabs[{"zero-run values MISSING below max",
  Complement[Range[Max[rz]], Union[rz]]}];

(* cross-check: does 'no run of 8 zeros' explain the 5 missing length-8 words? *)
Print[""];
Print["missing length-8 words were: 00000000 00000001 00100000 01000000 10000000"];
Print["all five contain a zero-run of length >= 5 except 00000001 (7 zeros). Verify:"];
Scan[Module[{w = #, mz},
    mz = Max[Length /@ Select[Split[w], #[[1]] == 0 &]];
    PrintTabs[{StringJoin[ToString /@ w], mz}]] &,
  {{0, 0, 0, 0, 0, 0, 0, 0}, {0, 0, 0, 0, 0, 0, 0, 1}, {0, 0, 1, 0, 0, 0, 0, 0},
   {0, 1, 0, 0, 0, 0, 0, 0}, {1, 0, 0, 0, 0, 0, 0, 0}}];