(* Independent Wolfram Engine recomputation of Rule 30 quantities that the Lean/Python work currently
   takes from supplied tables or Python:
   1. centre column of Rule 30 from a single black cell, N = 65536 steps;
   2. dyadic discrepancy ledger D_N = 2 A_N - N at N = 16, 64, ..., 65536 (compare WS5 dyadicCheckpoints:
      D = {2, 6, 14, -44, -40, 170, 218});
   3. FindTransientRepeat on the centre column (Problem 1 numerical sanity: no eventual repetition found);
   4. the same detector on the point-cloud colour ring 255 (a periodic control: must find period 500). *)

n = 65536;
ca = CellularAutomaton[30, {{1}, 0}, {n - 1, {{0}}}];
c = Flatten[ca];
checkpoints = {16, 64, 256, 1024, 4096, 16384, 65536};
dvals = Table[2 Total[c[[;; k]]] - k, {k, checkpoints}];
ledgerOK = dvals === {2, 6, 14, -44, -40, 170, 218};

rep = FindTransientRepeat[c, 3];

ringFile = FileNameJoin[{"C:\\Users\\walla\\source\\repos\\point_cloud_lineage_audit", "ring255_colours.txt"}];
ringRep = If[FileExistsQ[ringFile],
   With[{ring = Import[ringFile, "Lines"]}, FindTransientRepeat[Join[ring, ring, ring], 2]],
   {{}, {}}];

Print[ToString[<|
  "centre_length" -> Length[c],
  "first_32" -> StringJoin[ToString /@ c[[;; 32]]],
  "D_at_checkpoints" -> dvals,
  "matches_WS5_ledger" -> ledgerOK,
  "centre_transient_repeat_found" -> (Length[Last[rep]] > 0),
  "centre_repeat_block_length" -> Length[Last[rep]],
  "ring255_repeat_block_length" -> Length[Last[ringRep]]
  |>, InputForm]];


