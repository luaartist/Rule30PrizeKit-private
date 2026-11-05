(* wl_A.wls -- Q1, Q2, Q6 in Wolfram Language.  Milestones to wl_A.log so a killed run leaves evidence. *)
dir = DirectoryName[$InputFileName];
Get[FileNameJoin[{dir, "wl_defs.wl"}]];
log = FileNameJoin[{dir, "wl_A.log"}];
If[FileExistsQ[log], DeleteFile[log]];
mil[s_] := PutAppend[s, log];

nmax = 16;
levels = Association[]; levels[0] = {{}};
Do[levels[n] = Select[Flatten[Table[Append[p, b], {p, levels[n - 1]}, {b, {0, 1}}], 1], survives],
   {n, 1, nmax}];
mil["A1 level sizes 10..16: " <>
  StringRiffle[Table[ToString[Length[levels[n]]], {n, 10, nmax}], ","]];

lvlQ = Association[];
Do[lvlQ[n] = AssociationThread[levels[n] -> ConstantArray[True, Length[levels[n]]]], {n, 0, nmax}];
memQ[n_Integer, p_List] := KeyExistsQ[lvlQ[n], p];
cOf[n_, p_] := Count[{0, 1}, _?(memQ[n + 1, Append[p, #]] &)];
gOf[n_, p_] := Count[Tuples[{0, 1}, 2], _?(memQ[n + 2, Join[p, #]] &)];

(* Q1 *)
Do[Module[{bad},
   bad = Select[levels[n], Function[p, cOf[n, p] > 0 && gOf[n, p] == 0]];
   mil["A2 Q1 depth " <> ToString[n] <> " nodes=" <> ToString[Length[levels[n]]] <>
     " violations=" <> ToString[Length[bad]] <>
     " #c=0=" <> ToString[Count[levels[n], p_ /; cOf[n, p] == 0]] <>
     " #g=0=" <> ToString[Count[levels[n], p_ /; gOf[n, p] == 0]]]],
  {n, 8, nmax - 2}];

(* Q2 *)
Do[Module[{ff = None, ex = None},
   Do[Do[If[!memQ[n + 1, Append[p, bit]], ff = n; ex = p; Break[]], {p, levels[n]}];
      If[ff =!= None, Break[]], {n, 1, nmax - 1}];
   mil["A3 Q2 bit " <> ToString[bit] <> ": " <>
     If[ff === None, "ALWAYS SURVIVES", "fails depth " <> ToString[ff] <> " e.g. " <>
        StringJoin[ToString /@ ex]]]], {bit, {1, 0}}];

(* Q6 cross-check with the Python run at depth 14 *)
c2 = Union[Table[{cOf[14, p], gOf[14, p]}, {p, levels[14]}]];
mil["A4 Q6 distinct C_2 at depth 14: " <> ToString[Length[c2]] <> " -> " <> ToString[c2]];
l2 = Union[Table[
    {memQ[15, Append[p, 0]], memQ[15, Append[p, 1]],
     memQ[16, Join[p, {0, 0}]], memQ[16, Join[p, {0, 1}]],
     memQ[16, Join[p, {1, 0}]], memQ[16, Join[p, {1, 1}]]}, {p, levels[14]}]];
mil["A5 Q6 distinct L_2 at depth 14: " <> ToString[Length[l2]] <> "  (Python: 14)"];
mil["A DONE"];