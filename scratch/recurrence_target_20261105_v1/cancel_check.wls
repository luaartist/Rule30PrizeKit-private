(* cancel_check.wls -- the Boolean step in the newest-bit cancellation induction.

After locality is available, the induction step needs only this: if the two OR terms agree
(Q_a = Q_b) and the induction hypothesis gives R_a XOR A = R_b XOR B, then
(R_a XOR Q_a) XOR A = (R_b XOR Q_b) XOR B.
The OR terms never need to be simplified symbolically -- they only need to be EQUAL.

This checks the implication over all 2^6 = 64 assignments of (ra, rb, qa, qb, a, b).
*)

log = FileNameJoin[{DirectoryName[$InputFileName], "cancel_check.log"}];
If[FileExistsQ[log], DeleteFile[log]];
mil[s_] := PutAppend[s, log];

mil["Booleans in WL are True/False; I use BitXor on 0/1 for clarity."];
bad = 0; total = 0;
Do[
  Module[{qa = q[1], qb = q[2], ra = r[1], rb = r[2], aa = av[1], bb = av[2], lhs, rhs, hypQ, hypIH},
    hypQ = (qa == qb);
    hypIH = (BitXor[ra, aa] == BitXor[rb, bb]);
    lhs = BitXor[BitXor[ra, qa], aa];
    rhs = BitXor[BitXor[rb, qb], bb];
    total++;
    If[hypQ && hypIH && lhs =!= rhs, bad++],
  {r, Tuples[{0, 1}, 2]}, {q, Tuples[{0, 1}, 2]}, {av, Tuples[{0, 1}, 2]}];

mil["assignments checked: " <> ToString[total]];
mil["counterexamples: " <> ToString[bad]];
mil["==> " <> If[bad == 0, "IMPLICATION HOLDS on all assignments", "FAILS"]];

(* also the newer statement directly: depth n+1 indexed, no subtraction, n=0 base *)
mil["base case n=0: a(t) XOR a(t) = b(t) XOR b(t) -> " <>
  ToString[AllTrue[Tuples[{0, 1}, 2], BitXor[#[[1]], #[[1]]] == BitXor[#[[2]], #[[2]]] &]]];
Print["DONE"]