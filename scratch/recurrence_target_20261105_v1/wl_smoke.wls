(* wl_smoke.wls -- measure where the time goes *)
ClearAll[rPrefix, survives, levels];

rPrefix[x_List] := Module[{nn = Length[x], go},
  go[0, t_] := 0;
  go[1, t_] := If[EvenQ[t], 1, With[{j = (t - 1)/2 + 1}, If[j <= nn, x[[j]], Indeterminate]]];
  go[k_Integer, t_] /; k >= 2 := go[k, t] =
     Module[{a = go[k - 1, t + 1], b = go[k - 1, t], c = go[k - 2, t]},
      If[a === Indeterminate || b === Indeterminate || c === Indeterminate, Indeterminate,
        BitXor[a, Boole[TrueQ[b === 1 || c === 1]]]]];
  Table[go[k, 1], {k, 0, 2 nn - 1}]];

survives[x_List] := Module[{r = rPrefix[x]},
  !AnyTrue[Range[0, Length[r] - 4],
     Function[K, r[[K + 2]] === 0 && r[[K + 3]] === 1 && r[[K + 4]] === 0]]];

Print["single rPrefix on length-18 prefix: ", First[AbsoluteTiming[rPrefix[ConstantArray[0, 18]]]]];

Do[
  Module[{t},
    t = First[AbsoluteTiming[
       levels = Association[]; levels[0] = {{}};
       Do[levels[n] = Select[
           Flatten[Table[Append[p, b], {p, levels[n - 1]}, {b, {0, 1}}], 1], survives],
          {n, 1, top}]]];
    Print["build levels to ", top, ": ", Round[t, 0.01], "s   sizes ",
      StringRiffle[Table[ToString[Length[levels[k]]], {k, Max[1, top - 4], top}], ","]]],
  {top, {12, 14, 16}}];

Print["DONE"]