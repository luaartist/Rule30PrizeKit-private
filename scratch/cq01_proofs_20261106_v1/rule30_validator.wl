(* rule30_validator.wl -- independent Wolfram implementation of u_empty and its measurements.
   Third implementation: Python (u_empty_export) and Lean (CQ_Bridged) agree; this checks the same
   numbers from a different language and a different algorithm. Step is vectorised with
   RotateLeft/RotateRight so it is C-level rather than element-wise symbolic. *)

driver[t_] := If[Mod[t, 2] == 0, 1, 0]

(* one step with the driver forced at position 0; lattice wide enough that the wrap cannot reach
   index 1 within the run *)
stepForce[t_, cur_] := ReplacePart[
  BitXor[RotateRight[cur], BitOr[cur, RotateLeft[cur]]], 1 -> driver[t]]

uOf[S_, drv_] := Module[{w, cur, out},
  w = 4 S;
  cur = ConstantArray[0, w];
  cur[[1]] = drv[0];
  out = {};
  Do[cur = ReplacePart[BitXor[RotateRight[cur], BitOr[cur, RotateLeft[cur]]],
      1 -> drv[t + 1]];
     (* after stepping, cur is row t+1; the observable is the ODD time 2s+1, i.e. t+1 odd, t even *)
     If[EvenQ[t], AppendTo[out, cur[[2]]]];
     , {t, 0, 2 S}];
  out]

pOf[w_, n_] := Length[DeleteDuplicates[Partition[w, n, 1]]]

rsOf[w_, n_] := Module[{f1, f2},
  f1 = DeleteDuplicates[Partition[w, n, 1]];
  f2 = DeleteDuplicates[Partition[w, n + 1, 1]];
  Length[Select[f1, (Count[f2, Append[#, 0]] + Count[f2, Append[#, 1]]) >= 2 &]]]

gapsFrom[u_, from_] := Module[{pos = Flatten[Position[u, 1]], g},
  g = Differences[pos];
  Union[Pick[g, Most[pos], x_ /; x >= from]]]

S = 400;
u = uOf[S, driver];
Print["symbols: ", Length[u]];
Print["checkpoints s=0,1,2,146,151,153,154,157 -> ",
  u[[{1, 2, 3, 147, 152, 154, 155, 158}]]];
Print["gap alphabet, first position >= 146: ", gapsFrom[u, 146]];
Print["gap alphabet, first position >= 145: ", gapsFrom[u, 145]];
Print["gap alphabet, first position >= 144: ", gapsFrom[u, 144]];

Print["n|p(n)|delta|right-special"];
Do[Print[n, "|", pOf[u, n], "|", If[n == 1, "-", pOf[u, n] - pOf[u, n - 1]], "|", rsOf[u, n]],
  {n, 1, 10}];

(* injected defect *)
Do[Module[{uf, diff, first},
   uf = uOf[200, If[# == t0, 1 - driver[t0], driver[#]] &];
   diff = Flatten[Position[MapThread[#1 =!= #2 &, {u[[1 ;; Length[uf]]], uf}], True]];
   If[diff === {}, Print["t0=", t0, ": no difference"],
     first = First[diff];
     Print["t0=", t0, ": first differing s=", first - 1, " count=", Length[diff],
       " density after=", N[Length[diff]/(Length[uf] - first + 1)]]]],
  {t0, {61, 301}}];

