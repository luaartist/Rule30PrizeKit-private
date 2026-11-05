(* wl_probe.wls -- log milestones to a file with PutAppend so a hung run still leaves evidence *)
log = FileNameJoin[{DirectoryName[$InputFileName], "wl_probe.log"}];
If[FileExistsQ[log], DeleteFile[log]];
mil[s_] := PutAppend[ToString[Round[SessionTime[], 0.01]] <> "  " <> s, log];

mil["start"];
mil["Total[Range[10^6]] = " <> ToString[Total[Range[10^6]]]];

Get[FileNameJoin[{DirectoryName[$InputFileName], "wl_defs.wl"}]];

mil["defs loaded"];
r6 = rPrefix[ConstantArray[0, 6]];
mil["rPrefix len6 = " <> ToString[r6]];

r12 = rPrefix[ConstantArray[0, 12]];
mil["rPrefix len12 = " <> ToString[r12]];

mil["rPrefix len12 OK"];
r18 = rPrefix[ConstantArray[0, 18]];
mil["rPrefix len18 OK len=" <> ToString[Length[r18]]];

mil["survives {0,0,0,0,0,0} = " <> ToString[survives[ConstantArray[0, 6]]]];

lv = Association[]; lv[0] = {{}};
Do[lv[n] = Select[Flatten[Table[Append[p, b], {p, lv[n - 1]}, {b, {0, 1}}], 1], survives],
   {n, 1, 12}];
mil["levels to 12 OK, size12=" <> ToString[Length[lv[12]]]];

Do[lv[n] = Select[Flatten[Table[Append[p, b], {p, lv[n - 1]}, {b, {0, 1}}], 1], survives],
   {n, 13, 16}];
mil["levels to 16 OK, size16=" <> ToString[Length[lv[16]]]];

mil["DONE"];
Print["DONE -- see wl_probe.log"]