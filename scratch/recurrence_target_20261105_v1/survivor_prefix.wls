(* survivor_prefix.wls -- verify that the ACTUAL survivor's first three free bits force an occurrence.

x = NOT u(empty), and u(empty)(0..2) = (1,0,0), so x(0..2) = (0,1,1).
Prediction: r(1..6) = (0,1,1,0,1,0), so (r4,r5,r6) = (0,1,0) = Occurs010 at K=3.
Then check that NO extension of the first three bits avoids 010 somewhere in depths <= 6.
*)

dir = DirectoryName[$InputFileName];
Get[FileNameJoin[{dir, "wl_defs.wl"}]];
log = FileNameJoin[{dir, "survivor_prefix.log"}];
If[FileExistsQ[log], DeleteFile[log]];
mil[s_] := PutAppend[s, log];

(* r(k) with free bits x(0..2) = 0,1,1 and everything after unspecified -> use 0 filler,
   but only read up to the depth where the filler cannot matter *)
xbase = Join[{0, 1, 1}, ConstantArray[0, 12]];
r = rPrefix[xbase];
mil["r(1..6) = " <> ToString[r[[2 ;; 7]]] <> "   (expected {0,1,1,0,1,0})"];
mil["(r4,r5,r6) = " <> ToString[r[[5 ;; 7]]] <> "   (expected {0,1,0})"];
mil["Occurs010 at K=3 ? " <> ToString[r[[5]] == 0 && r[[6]] == 1 && r[[7]] == 0]];

(* brute force: every extension of (0,1,1), does any avoid 010 in depths <= 6 ? *)
bad = 0; total = 0; avoided = 0;
Do[
  xx = Join[{0, 1, 1}, tail];
  rr = rPrefix[xx];
  segment = rr[[2 ;; 7]];              (* r(1..6); later bits cannot affect these *)
  hit = AnyTrue[Range[1, Length[segment] - 2],
          segment[[#]] == 0 && segment[[# + 1]] == 1 && segment[[# + 2]] == 0 &];
  total++;
  If[hit, bad++, avoided++],
  {tail, Tuples[{0, 1}, 9]}];
mil["extensions tested (9 free tail bits): " <> ToString[total]];
mil["extensions WITH a 010 in depths 1..6: " <> ToString[bad]];
mil["extensions WITHOUT any 010 in depths 1..6: " <> ToString[avoided] <> "   (expected 0)"];

(* and confirm the segment is independent of the tail at all *)
segs = Union[Table[rPrefix[Join[{0, 1, 1}, tail]][[2 ;; 7]], {tail, Tuples[{0, 1}, 9]}]];
mil["distinct r(1..6) segments over all 512 tails: " <> ToString[Length[segs]] <> "   (expected 1)"];
Print["DONE"]