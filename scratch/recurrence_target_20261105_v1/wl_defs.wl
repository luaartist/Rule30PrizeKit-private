(* wl_defs.wl -- rPrefix / survives.
   Array-row implementation: the memoised-DownValue version rebuilt a triangular go table per prefix
   and took 20.5s to reach depth 16. Rows are plain lists, indexed in constant time.
   wl_defs_old.wl holds the transparent memoised version, kept as a cross-check.
*)

ClearAll[rPrefix, survives, rPrefixOld];

rPrefix[x_List] := Module[{nn, L, dvals, r2, r1, cur, out},
  nn = Length[x]; L = 2 nn;
  dvals = Table[If[EvenQ[t], 1,
     With[{j = (t - 1)/2 + 1}, If[j <= nn, x[[j]], Indeterminate]]], {t, 1, L + 3}];
  out = ConstantArray[0, L];
  If[L >= 2, out[[2]] = dvals[[1]]];
  r2 = ConstantArray[0, L + 3];    (* row k-2, starting at row 0 *)
  r1 = dvals;                      (* row k-1, starting at row 1 *)
  Do[
    cur = Table[
       With[{a = r1[[t + 1]], b = r1[[t]], c = r2[[t]]},
        If[a === Indeterminate || b === Indeterminate || c === Indeterminate, Indeterminate,
          BitXor[a, Boole[TrueQ[b === 1 || c === 1]]]]],
       {t, 1, L + 2}];
    cur = Append[cur, Indeterminate];
    If[k + 1 <= L, out[[k + 1]] = cur[[1]]];
    r2 = r1; r1 = cur,
    {k, 2, L - 1}];
  out];

survives[x_List] := Module[{r = rPrefix[x]},
  !AnyTrue[Range[0, Length[r] - 4],
     Function[K, r[[K + 2]] === 0 && r[[K + 3]] === 1 && r[[K + 4]] === 0]]];

(* transparent version for verification only *)
rPrefixOld[x_List] := Module[{nn = Length[x], go},
  go[0, t_] := 0;
  go[1, t_] := If[EvenQ[t], 1,
     With[{j = (t - 1)/2 + 1}, If[j <= nn, x[[j]], Indeterminate]]];
  go[k_Integer, t_] /; k >= 2 := go[k, t] =
     Module[{a = go[k - 1, t + 1], b = go[k - 1, t], c = go[k - 2, t]},
      If[a === Indeterminate || b === Indeterminate || c === Indeterminate, Indeterminate,
        BitXor[a, Boole[TrueQ[b === 1 || c === 1]]]]];
  Table[go[k, 1], {k, 0, 2 nn - 1}]];