(* Branch C independent Wolfram checks.  Run:
   wolframscript -file branchc_checks.wls
   Reads ../survivor_search_20261029_v1/branchc_results.json (SAT S* per (M,k0), from branchc.py)
   Tests:
   T1  Wolfram reconLeft (recursion, memoized) == column recursion C[d][t] (xor/or on lists), random carriers.
   T2  SAT witnesses (M,k0)=(19,4),(38,4),(31,4): survive exactly S* stages, fail stage S*.
   T3  Exhaustive brute force over ALL Golden-Mean tails: max survival == SAT S*  (all (M,k0) with M<=Mbrute).
   T4  Forward Rule 30 sanity: recon table matches CellularAutomaton[30] on a random finite left half.
   Output: branchc_wolfram_results.json
*)
sat = Import[FileNameJoin[{DirectoryName[$InputFileName], "..", "survivor_search_20261029_v1", "branchc_results.json"}], "RawJSON"];
Mbrute = 26;

(* memoized reconLeft, Lean-verbatim recursion *)
reconTable[a_, dmax_, rmax_] := Module[{T = <||>, get, aa},
  aa[i_] := If[i < Length[a], a[[i + 1]], 0];
  get[d_, r_] := Lookup[T, Key[{d, r}], (T[{d, r}] = Which[
        d == 0, If[EvenQ[r], 1, 0],
        d == 1, If[EvenQ[r], 1, 1 - aa[Quotient[r, 2]]],
        True, BitXor[get[d - 1, r + 1], BitOr[get[d - 1, r], get[d - 2, r]]]])];
  get];

survDepth[a_List, M_, cap_] := Module[{get = reconTable[a, 0, 0], s = 0},
  While[s < cap && get[M + s, s] == 1 && get[M + s, s + 1] == 1, s++];
  s];

carrier[k0_, tail_List] := Join[Table[If[OddQ[i], 1, 0], {i, 0, k0 - 1}], {0, 0}, tail];

(* ---- T1: recursion vs column recursion ---- *)
SeedRandom[7];
colRecursion[a_, L_, Dm_] := Module[{c0, b, CL},
  c0 = Table[If[EvenQ[t], 1, 0], {t, 0, L}];             (* col0 = 1,0,1,0 *)
  b = Table[0, {t, 0, L}];
  Do[If[2 i + 1 <= L, b[[2 i + 2]] = a[[i + 1]]], {i, 0, Length[a] - 1}];
  CL = {c0};
  AppendTo[CL, Table[BitXor[c0[[t + 2]], BitOr[c0[[t + 1]], b[[t + 1]]]], {t, 0, L - 1}]];
  Do[AppendTo[CL, Table[BitXor[CL[[d]][[t + 2]], BitOr[CL[[d]][[t + 1]], CL[[d - 1]][[t + 1]]]], {t, 0, L - d - 1}]], {d, 2, Dm}];
  CL];
bad1 = 0; tested1 = 0;
Do[
  n = RandomInteger[{14, 26}]; a = RandomInteger[1, n];
  Dd = RandomInteger[{2, 12}]; L = 2 n + 2;
  CC = colRecursion[a, L, Dd]; get = reconTable[a, 0, 0];
  Do[Do[
     If[r + d <= 2 n - 1 && r + 1 <= Length[CC[[d + 1]]],
       tested1++; If[CC[[d + 1]][[r + 1]] =!= get[d, r], bad1++]],
     {r, 0, L - d - 2}], {d, 0, Dd}],
  {200}];
Print["T1 recursion vs column-recursion: tested ", tested1, " violations ", bad1];

(* ---- T2: SAT witnesses ---- *)
w19 = Characters["0101000100100100010000"] /. {"0" -> 0, "1" -> 1};
w38 = Characters["01010010100100000100010010000000"] /. {"0" -> 0, "1" -> 1};
w31 = Characters["010100100000100001010010000"] /. {"0" -> 0, "1" -> 1};
t2 = {{19, 4, 9, w19}, {38, 4, 9, w38}, {31, 4, 8, w31}};
t2res = Table[{x[[1]], x[[2]], x[[3]], survDepth[x[[4]], x[[1]], 40]}, {x, t2}];
Print["T2 witnesses {M,k0,S*_SAT,S_wolfram}: ", t2res];

(* ---- T3: brute force over all Golden-Mean tails ---- *)
gmStrings[0] = {{}};
gmStrings[n_] := gmStrings[n] = Join[Prepend[#, 0] & /@ gmStrings[n - 1],
    Prepend[#, 1] & /@ Select[gmStrings[n - 1], (# === {} || First[#] == 0) &]];
bruteMax[M_, k0_, Ssat_] := Module[{S1 = Ssat + 1, imax, tl, best = 0},
  imax = Quotient[M + 2 S1 - 1, 2];                   (* highest carrier index read by stages 0..S1 *)
  tl = Max[0, imax - (k0 + 1)];
  Do[best = Max[best, survDepth[carrier[k0, t], M, Ssat + 1]], {t, gmStrings[tl]}];
  best];
rows = Select[sat, #["M"] <= Mbrute &];
t3 = Table[{r["M"], r["k0"], r["S"], bruteMax[r["M"], r["k0"], r["S"]]}, {r, rows}];
bad3 = Select[t3, #[[3]] =!= #[[4]] &];
Print["T3 brute force vs SAT: rows ", Length[t3], " mismatches ", Length[bad3]];
If[bad3 =!= {}, Print[bad3]];

(* ---- T4: forward Rule 30 sanity ---- *)
(* Build finite-left diagram: random initial row, evolve, read col0, col+1 (re-using the Python-checked
   column formula), then compare reconstruction with CellularAutomaton[30]. *)
SeedRandom[11];
W = 30; T = 24; bad4 = 0; tested4 = 0;
Do[
  init = RandomInteger[1, 2 W + 1];
  hist = CellularAutomaton[30, {init, 0}, T];            (* cyclic-free: background 0, width grows *)
  hist = CellularAutomaton[30, {Join[ConstantArray[0, T + 2], init, ConstantArray[0, T + 2]], 0}, T];
  mid = T + 2 + W + 1;                                    (* center index of init, 1-based *)
  col[x_, t_] := hist[[t + 1, mid + x]];
  c0 = Table[col[0, t], {t, 0, T - 1}];
  b1 = Table[col[1, t], {t, 0, T - 1}];
  C1 = Table[BitXor[c0[[t + 2]], BitOr[c0[[t + 1]], b1[[t + 1]]]], {t, 0, T - 3}];
  Do[tested4++; If[C1[[t + 1]] =!= col[-1, t], bad4++], {t, 0, T - 3}];
  Cp = C1; Cprev = c0;
  Do[
    Cn = Table[BitXor[Cp[[t + 2]], BitOr[Cp[[t + 1]], Cprev[[t + 1]]]], {t, 0, Length[Cp] - 2}];
    Do[tested4++; If[Cn[[t + 1]] =!= col[-d, t], bad4++], {t, 0, Length[Cn] - 1}];
    Cprev = Cp; Cp = Cn, {d, 2, 8}],
  {20}];
Print["T4 forward Rule30 sanity: tested ", tested4, " violations ", bad4];

Export[FileNameJoin[{DirectoryName[$InputFileName], "branchc_wolfram_results.json"}],
  <|"T1_tested" -> tested1, "T1_violations" -> bad1, "T2" -> t2res,
    "T3_rows" -> Length[t3], "T3_mismatches" -> Length[bad3],
    "T3" -> (<|"M" -> #[[1]], "k0" -> #[[2]], "S_sat" -> #[[3]], "S_brute" -> #[[4]]|> & /@ t3),
    "T4_tested" -> tested4, "T4_violations" -> bad4|>, "JSON"];
Print["saved"];

