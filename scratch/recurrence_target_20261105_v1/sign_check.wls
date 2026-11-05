(* sign_check.wls -- the complement is NOT gap-preserving. Verify the example baked into RESEARCH_SPEC.md.

100100... has black gaps 3. Its complement 011011... has black gaps alternating 1 and 2.
So a gap law stated for v does NOT transfer to -v, and G1 must be stated on v = u_empty.
*)

log = FileNameJoin[{DirectoryName[$InputFileName], "sign_check.log"}];
If[FileExistsQ[log], DeleteFile[log]];
mil[s_] := PutAppend[s, log];

(* BUG FIX: the first version computed Differences[Flatten[Position[First /@ Split[seq], 1]]],
   which takes positions in the RUN-VALUE list, not cell positions in the sequence. It reported
   "complement preserves gaps? True" as an artifact. Correct version takes positions of 1 directly. *)
blackGaps[seq_List] := Differences[Flatten[Position[seq, 1]]];

a = Table[If[EvenQ[i], 1, 0], {i, 0, 15}];       (* 1,0,1,0,... -> black gaps 2 *)
b = Table[If[EvenQ[i], 1, 0], {i, 0, 15}];
period3 = Table[If[Mod[i, 3] == 0, 1, 0], {i, 0, 17}];   (* 100100... *)
comp3 = 1 - period3;                                    (* 011011... *)

mil["100100... = " <> ToString[period3]];
mil["  black gaps = " <> ToString[blackGaps[period3]]];
mil["011011... = " <> ToString[comp3]];
mil["  black gaps = " <> ToString[blackGaps[comp3]]];
mil["complement preserves gaps? " <> ToString[blackGaps[period3] === blackGaps[comp3]]];

(* all-white tail: GapOK is vacuously satisfied, so G1 needs nonvacuity *)
tail = Join[Table[1, {5}], ConstantArray[0, 20]];
mil["eventually-all-zero v, black gaps = " <> ToString[blackGaps[tail]] <>
  "   (finite list -> GapOK vacuous on the empty tail)"];
mil["==> G1 must include nonvacuity (unboundedly many black cells), as recorded"];
Print["DONE"]