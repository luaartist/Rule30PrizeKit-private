(* wl_C.wls -- Q3 (fixed blocks) + Q4 (phi footprint), written without Continue/Break. *)
dir = DirectoryName[$InputFileName];
Get[FileNameJoin[{dir, "wl_defs.wl"}]];
log = FileNameJoin[{dir, "wl_C.log"}];
If[FileExistsQ[log], DeleteFile[log]];
mil[s_] := PutAppend[s, log];

nmax = 13;
levels = Association[]; levels[0] = {{}};
Do[levels[n] = Select[Flatten[Table[Append[p, b], {p, levels[n - 1]}, {b, {0, 1}}], 1], survives],
   {n, 1, nmax}];
lvlQ = Association[];
Do[lvlQ[n] = AssociationThread[levels[n] -> ConstantArray[True, Length[levels[n]]]], {n, 0, nmax}];
memQ[n_Integer, p_List] := KeyExistsQ[lvlQ[n], p];
mil["C1 levels to " <> ToString[nmax] <> ": " <> StringRiffle[Table[ToString[Length[levels[n]]], {n, 10, nmax}], ","]];

(* nonterminal (c>0) parents, precomputed *)
nonterm = Association[];
Do[nonterm[n] = Select[levels[n], Function[p, memQ[n + 1, Append[p, 0]] || memQ[n + 1, Append[p, 1]]]],
   {n, 0, nmax - 1}];
mil["C2 nonterminal counts 8.." <> ToString[nmax - 1] <> ": " <>
  StringRiffle[Table[ToString[Length[nonterm[n]]], {n, 8, nmax - 1}], ","]];

(* Q3 -- correctly nested: outer over word length, inner over words *)
Do[
  Do[
    Module[{nfail = 0, ex = None, nex = 0},
      Do[
        Module[{bad},
          bad = Select[nonterm[nn], Function[p, !memQ[nn + L, Join[p, w]]]];
          nex = nex + Length[nonterm[nn]];
          If[Length[bad] > 0 && ex === None, ex = {nn, First[bad]}];
          nfail = nfail + Length[bad]],
        {nn, 8, nmax - L}];
      mil["C3 w=" <> StringPadRight[StringJoin[ToString /@ w], 6] <> " checked=" <> ToString[nex] <>
        " failures=" <> ToString[nfail] <>
        If[nfail == 0, "   *** ALWAYS SURVIVES ***",
          "   first: depth " <> ToString[ex[[1]]] <> " " <> StringJoin[ToString /@ ex[[2]]]]]],
    {w, Tuples[{0, 1}, L]}],
  {L, 1, 5}];

(* Q4 footprint *)
nbits = 9;
allx = Tuples[{0, 1}, nbits];
rAll = Association[Table[x -> rPrefix[x], {x, allx}]];
phiVal[k_, x_] := BitXor[rAll[x][[k + 1]], If[EvenQ[k], 1, x[[(k - 1)/2 + 1]]]];
Do[Module[{vals, deps, depOwn},
   vals = Association[Table[x -> phiVal[k, x], {x, allx}]];
   deps = Select[Range[0, nbits - 1], Function[j,
      AnyTrue[allx, Function[x,
        With[{xf = ReplacePart[x, j + 1 -> 1 - x[[j + 1]]]}, vals[xf] =!= vals[x]]]]]];
   depOwn = If[OddQ[k],
      AnyTrue[allx, Function[x,
        With[{xf = ReplacePart[x, (k - 1)/2 + 1 -> 1 - x[[(k - 1)/2 + 1]]]},
          vals[xf] =!= vals[x]]]], "n/a"];
   mil["C4 phi k=" <> ToString[k] <> " deps=x" <> StringPadRight[ToString[deps], 20] <>
     " |deps|=" <> ToString[Length[deps]] <> " ownBit=" <> ToString[depOwn]]], {k, 2, 16}];
mil["C DONE"];