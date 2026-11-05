(* Wolfram verification + Bridge A / Bridge B for the general-period reconLeft search.
   Run:  wolframscript -file wolfram_bridges.wls     (cwd = this folder; needs wolfram_input.json, sweep_P_results.json)
   Everything here is CONCRETE evaluation (no symbolic Boolean expansion). *)
SetDirectory[DirectoryName[$InputFileName /. "" -> NotebookDirectory[]]];
If[! FileExistsQ["wolfram_input.json"], SetDirectory["."]];

r30[l_, c_, r_] := IntegerDigits[30, 2, 8][[8 - (4 l + 2 c + r)]];
(* sanity: our table IS Wolfram's Rule 30 *)
ruleOK = And @@ Flatten@Table[
    CellularAutomaton[30, {0, l, c, r, 0}, 1][[2, 3]] == r30[l, c, r], {l, 0, 1}, {c, 0, 1}, {r, 0, 1}];
Print["r30 table == CellularAutomaton[30]: ", ruleOK];

(* left cell solved from the actual rule: unique l with r30[l,c,r] == new  (Rule 30 is left-permutive) *)
leftSolve[c_, r_, new_] := Which[r30[0, c, r] == new, 0, r30[1, c, r] == new, 1, True, Abort[]];

buildCols[col0_, bones_, L_, D_] := Module[{P = Length[col0], c0, bb, cols},
  c0 = Table[col0[[Mod[t, P] + 1]], {t, 0, L + 3}];
  bb = Table[Boole[MemberQ[bones, t]], {t, 0, L + 3}];
  cols = <|-1 -> bb, 0 -> c0|>;
  Do[
   cols[d] = Table[
     leftSolve[cols[d - 1][[t + 1]], cols[d - 2][[t + 1]], cols[d - 1][[t + 2]]],
     {t, 0, L + 2 - d}], {d, 1, D}];
  cols];

survDepth[cols_, M_, Smax_] := Module[{s = 0},
  While[s < Smax && cols[M + s][[s + 1]] == 1 && cols[M + s][[s + 2]] == 1, s++]; s];

(* ---------- Part 1: independent verification of the Python engine ---------- *)
cases = Import["wolfram_input.json", "RawJSON"];
Print["\n== Part 1: Wolfram recomputation of Python's deepest survivors =="];
res1 = Table[
  Module[{col0 = c["col0"], n = c["n"], dl = c["delta"], S = c["S"], L = c["L"], M, cols, sW, sW1},
   M = 2 n + dl;
   cols = buildCols[col0, c["ones"], L, M + S + 2];
   sW = survDepth[cols, M, S + 2];
   {Length[col0], c["mode"], dl, n, S, sW, sW == S && c["py_surv"] == S}], {c, cases}];
Print[TableForm[res1, TableHeadings -> {None, {"P", "mode", "Delta", "n", "S*(SAT)", "S(Wolfram)", "agree"}}]];
Print["all agree: ", And @@ (Last /@ res1)];

(* brute force over ALL Golden-Mean carriers (period 2, odd mode) vs the SAT table from sweep_P_results.json *)
sweep = Import["sweep_P_results.json", "RawJSON"];
satOdd = Association@Cases[sweep, {c0_, "odd", dl_, n_, s_} :> ({dl, n} -> s)];
gmStrings[k_] := Select[Tuples[{0, 1}, k], FreeQ[Partition[#, 2, 1], {1, 1}] &];
bruteOdd[dl_, n_, Smax_] := Module[{M = 2 n + dl, L, nfree, best = 0, strs},
  L = M + 2 Smax + 4; nfree = Floor[(L - 1)/2] - (n + 2) + 1;
  strs = gmStrings[nfree];
  Do[
   Module[{a = Join[ConstantArray[0, n], {1, 0}, g], ones, cols},
    ones = Table[2 i + 1, {i, 0, Length[a] - 1}][[Flatten@Position[a, 1]]];
    cols = buildCols[{1, 0}, ones, L, M + Smax];
    best = Max[best, survDepth[cols, M, Smax]]], {g, strs}];
  best];
Print["\n== Part 1b: brute-force enumeration vs SAT (period 2, Delta=5, n=2..6, S capped at 6) =="];
bf = Table[{5, n, bruteOdd[5, n, 6], Min[6, satOdd[{5, n}]]}, {n, 2, 6}];
Print[TableForm[bf, TableHeadings -> {None, {"Delta", "n", "brute force", "SAT"}}]];
Print["brute force == SAT: ", And @@ (#[[3]] == #[[4]] & /@ bf)];

(* ---------- Part 2: Bridge A, 3-valued {-1,0,+1} triad / 729-window ---------- *)
Print["\n== Part 2 (Bridge A): ternary {-1 forced0, 0 free, +1 forced1} version of p ^ (q | r) =="];
kOr[a_, b_] := Which[a == 1 || b == 1, 1, a == -1 && b == -1, -1, True, 0];
kXor[a_, b_] := If[a == 0 || b == 0, 0, If[a == b, -1, 1]];
tri[p_, q_, r_] := kXor[p, kOr[q, r]];
tab = Table[{p, q, r, tri[p, q, r]}, {p, -1, 1}, {q, -1, 1}, {r, -1, 1}] // Flatten[#, 2] &;
cnt = Counts[tab[[All, 4]]];
Print["27 triads, output counts (required output = +1): forced-ok(+1): ", Lookup[cnt, 1, 0],
  "  forced-dead(-1): ", Lookup[cnt, -1, 0], "  undetermined(0): ", Lookup[cnt, 0, 0]];
Print["forced-dead triads (p,q,r): ", Select[tab, Last[#] == -1 &][[All, 1 ;; 3]]];
(* 6-cell window = parents of the two required cells of one stage: j0:(p,q,r), j1:(p',q',r'); shared cell p == q' *)
win = Tuples[{-1, 0, 1}, 6];
st[w_] := Module[{o0 = tri[w[[1]], w[[2]], w[[3]]], o1 = tri[w[[4]], w[[5]], w[[6]]]},
  Which[o0 == -1 || o1 == -1, "dead", o0 == 1 && o1 == 1, "ok", True, "open"]];
Print["729 windows (no consistency): ", Counts[st /@ win]];
cons = Select[win, #[[1]] == #[[5]] &];
Print[Length[cons], " windows with shared cell consistent (p == q'): ", Counts[st /@ cons]];
(* can a FIXED 6-cell window be iterated?  structural support of stage s on carrier bits *)
supp[d_, t_] := supp[d, t] = Which[d == 1, BitShiftLeft[1, t] // Identity,
   d == 0, 0, True, BitOr[supp[d - 1, t + 1], supp[d - 1, t], supp[d - 2, t]]];
supp[0, _] = 0; supp[1, t_] := BitShiftLeft[1, t];
(* d==1 depends on b(t); d==0 on nothing *)
supp[d_, t_] /; d >= 2 := supp[d, t] = BitOr[supp[d - 1, t + 1], supp[d - 1, t], supp[d - 2, t]];
M0 = 2*7 + 5;
sizes = Table[DigitCount[BitOr[supp[M0 + s, s], supp[M0 + s, s + 1]], 2, 1], {s, 0, 12}];
Print["carrier bits that stage s depends on (Delta=5, n=7, M=19), s=0..12: ", sizes];
Print["-> support GROWS ~linearly in s: no fixed 729-state (3^6) window can carry the stage chain; the cone must be tracked."];

(* ---------- Part 3: Bridge B, front slope vs 726/707 ---------- *)
Print["\n== Part 3 (Bridge B): slope of the survival front =="];
slopes = Flatten[Table[
    Module[{col0 = c["col0"], n = c["n"], dl = c["delta"], S = c["S"], L = c["L"], M, cols, pts},
     M = 2 n + dl;
     cols = buildCols[col0, c["ones"], L, M + S + 2];
     pts = Table[{M + s, s}, {s, 0, S - 1}];
     If[Length[pts] < 2, {}, {{Union[Differences[pts]], N[(M + S)/S], {M + S, S}}}]],
    {c, cases}], 1];
Print["distinct per-stage steps (d,t) among held stages, all cases: ", Union[Flatten[slopes[[All, 1]], 1]]];
Print["death-locus (d*,t*) and d*/t* per case: ", Table[{s[[3]], s[[2]]}, {s, slopes}]];

Print["726/707 = ", N[726/707, 8], "  arctan -> ", N[ArcTan[726/707]/Degree, 6], " deg;  45 deg <-> slope 1"];
Print["Rule 30 influence speed: a cell depends only on x-1,x,x+1 => max |dx/dt| = 1. Slope 726/707 > 1 is faster than the light cone: cannot be a causal front slope."];
Print["Mod-structure check, 2-adic towers (period 2, Delta=5) with S* >= 8 among n<=300 are in vol_s24 (Modal output) - not recomputed here."];
