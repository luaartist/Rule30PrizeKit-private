#!/usr/bin/env python3
"""Emit diag_delta8_leaves.wls: lines 1-152 + 241-370 of run_delta8_rows.wls
(all wave machinery + runDeltaBFS def, fixtures and the BFS run skipped),
plus a main that re-evaluates every terminal CSV leaf at representatives
nCand = r + q*M (q = 0,1,2) using the Wolfram even-D rules verbatim:
  nEval = If[2*nCand + 8 + s >= d1 + 1, nCand, nCand + stepMod]
  uNext = 1 - evalW0[d0, dS]; GM iff Last[uTup]==1 && uNext==1;
  else wOdd at d1 via evalW1 if uNext==1 else evalW0; survives iff wOdd==1.
Independent cross-check of the Lean per-leaf diagnostics. Scratch-only."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "delta8_bfs_rows_probe_20261028_v1" / "run_delta8_rows.wls"
OUT = HERE / "diag_delta8_leaves.wls"
CSV = (HERE.parent / "delta8_bfs_rows_probe_20261028_v1" / "delta8_bfs_rows.csv").as_posix()

lines = SRC.read_text(encoding="utf-8").splitlines()
head = lines[:152]          # wave machinery (lines 1..152)
bfs = lines[240:370]        # runDeltaBFS def (lines 241..370)

main = r'''
(* === Per-leaf independent re-evaluation (diagnostic main) === *)
csvData = Import["__CSV__", "CSV"];
leafRows = Select[Rest[csvData], #[[8]] =!= "survives" &];
Print["terminal leaves: ", Length[leafRows]];

evalLeaf[s_, nRes_, modN_, prefixStr_, statusStr_] := Module[
  {uTupFull, uTup, d0 = 8 + 2 s, d1 = 9 + 2 s, w0, periods0, evalW0,
   w1, evalW1, pD, targetMod, stepModBFS, out = {}},
  uTupFull = ToExpression /@ Characters[ToString[prefixStr]];
  uTup = If[statusStr === "eliminated_GM_collision", Drop[uTupFull, -1], uTupFull];
  w0 = buildCanonicalWaves[Append[uTup, 0], d1];
  periods0 = w0["ValidPeriods"]; evalW0 = w0["Eval"];
  If[Last[uTup] == 0,
    w1 = buildCanonicalWaves[Append[uTup, 1], d1];
    evalW1 = w1["Eval"];
    pD = Max[periods0[d0], periods0[d1], w1["ValidPeriods"][d1]],
    evalW1 = None;
    pD = Max[periods0[d0], periods0[d1]]];
  targetMod = Max[1, Quotient[pD, 2]];
  stepModBFS = Max[modN, targetMod];
  Do[
    Module[{nCand = nRes + q * modN, nEval, dS, uNext, gmQ, wOdd, kind},
      nEval = If[2 nCand + 8 + s >= d1 + 1, nCand, nCand + stepModBFS];
      dS = 2 nEval + 8 + s;
      uNext = 1 - evalW0[d0, dS];
      gmQ = (Last[uTup] == 1 && uNext == 1);
      wOdd = If[gmQ, -1, If[uNext == 1, evalW1[d1, dS], evalW0[d1, dS]]];
      kind = If[gmQ, "GM", If[wOdd == 0, "ODD", "SURV"]];
      AppendTo[out, {q, nCand, nEval, dS, uNext, wOdd, kind}];
    ], {q, {0, 1, 2}}];
  <|"uTup" -> uTup, "pD" -> pD, "targetMod" -> targetMod,
    "stepModBFS" -> stepModBFS, "evals" -> out|>
];

fmtEv[e_] := "q" <> ToString[e[[1]]] <> ":nC=" <> ToString[e[[2]]] <>
  " nEval=" <> ToString[e[[3]]] <> " dS=" <> ToString[e[[4]]] <>
  " uNext=" <> ToString[e[[5]]] <> " wOdd=" <> ToString[e[[6]]] <> " " <> e[[7]];

nMismatch = 0; nQLift = 0;
Do[
  Module[{s = row[[1]], nRes = row[[2]], modN = row[[3]], status = row[[8]], res, expect},
    res = evalLeaf[s, nRes, modN, row[[4]], status];
    expect = If[status === "eliminated_GM_collision", "GM", "ODD"];
    If[res["evals"][[1, 7]] =!= expect, nQLift++];
    If[! AllTrue[res["evals"], #[[7]] === expect &], nMismatch++];
    Print["WLEAF b=", res["uTup"][[3]], " s=", s, " M=", modN, " r=", nRes,
      " csv=", expect, " pD=", res["pD"], " tgtMod=", res["targetMod"],
      " stepBFS=", res["stepModBFS"], " | ",
      StringRiffle[fmtEv /@ res["evals"], " | "]];
  ], {row, leafRows}];
Print["leaves where q=0 evaluation does NOT reproduce the CSV elimination: ", nQLift];
Print["leaves where some q in {0,1,2} disagrees with CSV status: ", nMismatch];
Print["WDIAG DONE"];
'''

OUT.write_text("\n".join(head + bfs) + main.replace("__CSV__", CSV) + "\n", encoding="utf-8")
print(f"wrote {OUT}")
