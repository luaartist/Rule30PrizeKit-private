(* Fetch WDR "A Billion Bits of the Center Column of the Rule 30 Cellular Automaton".
   Writes the packed bytes + sha256 and sanity-checks first bits against CellularAutomaton[30]. *)
out = "D:\\rule30_data";
If[!DirectoryQ[out], CreateDirectory[out]];
bytes = ResourceData["A Billion Bits of the Center Column of the Rule 30 Cellular Automaton"];
Print["head: ", Head[bytes]];
Print["dims: ", If[Head[bytes] === NumericArray, Dimensions[bytes], Length[bytes]]];
raw = If[Head[bytes] === NumericArray, Normal[bytes], bytes];
Print["byte count: ", Length[raw], "  first 8: ", Take[raw, 8]];
file = FileNameJoin[{out, "rule30_center_1e9_packed.bin"}];
f = OpenWrite[file, BinaryFormat -> True];
BinaryWrite[f, raw, "Byte"]; Close[f];
Print["file size: ", FileByteCount[file]];
Print["sha256: ", FileHash[file, "SHA256"]];
firstBits = Flatten[IntegerDigits[#, 2, 8] & /@ Take[raw, 8]];
ca = Flatten[CellularAutomaton[30, {{1}, 0}, {63, {{0}}}]];
Print["resource bits: ", StringJoin[ToString /@ firstBits]];
Print["CA direct    : ", StringJoin[ToString /@ ca]];
Print["match: ", firstBits === ca];
