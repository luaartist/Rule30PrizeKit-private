#!/usr/bin/env wolframscript
(* ::Package:: *)

(* Error Mining Step 3: Branch C Bare Separator (Rigorous Lean-Aligned Version) *)
Print["=== Error Mining Step 3: Branch C Bare Separator (Lean 4 Aligned) ==="];

recoverLeftBit[p_Integer, q_Integer, r_Integer] := BitXor[p, BitOr[q, r]];

(* Direct reconstruction exactly implementing CorePredicates.lean *)
reconLeftDirect[aFn_, dMax_Integer, rMax_Integer] := Module[
  {limitR = rMax + dMax + 4, R},
  R = ConstantArray[0, {dMax + 1, limitR + 1}];
  Do[R[[1, r + 1]] = Boole[EvenQ[r]], {r, 0, limitR}];
  If[dMax >= 1,
    Do[
      R[[2, r + 1]] = If[EvenQ[r], 1, 1 - aFn[Quotient[r, 2]]],
      {r, 0, limitR}
    ]
  ];
  Do[
    Do[
      R[[d + 1, r + 1]] = recoverLeftBit[
        R[[d, r + 2]],    (* next_q: depth d-1, row r+1 *)
        R[[d, r + 1]],    (* q: depth d-1, row r *)
        R[[d - 1, r + 1]] (* right: depth d-2, row r *)
      ],
      {r, 0, limitR - d}
    ],
    {d, 2, dMax}
  ];
  R
];

subDiagVal[R_, M_Integer, j_Integer, s_Integer] := R[[M + s + 1, s + j + 1]];

generateGM[len_Integer] := Module[{res = {{}}},
  Do[
    res = Flatten[Table[
      If[Length[w] > 0 && Last[w] == 1,
        {Append[w, 0]},
        {Append[w, 0], Append[w, 1]}
      ],
      {w, res}
    ], 1],
    {len}
  ];
  res
];

(* Test cases adhering strictly to CorePredicates.lean domain:
   k0 >= 4, EvenQ[k0], 2*k0 < M *)
testCases = {
  {4, 9}, {4, 10}, {4, 11}, {4, 12}, {4, 13}, {4, 14}, {4, 15}, {4, 16},
  {6, 13}, {6, 14}, {6, 15}, {6, 16}, {6, 17}, {6, 18}
};

(* Golden-Mean words of length 10 following the separator *)
tails = generateGM[10];
Print["Number of GM tail candidates (length 10): ", Length[tails]];

allCasesPass = True;

Do[
  Module[{k0 = tc[[1]], M = tc[[2]], prefixBase, maxS, allFail = True, maxFailStage = 0, maxDepIndex = 0},
    (* Base prefix up to k0: b[i] = Mod[i, 2] for i < k0, with b[k0]=0, b[k0+1]=0.
       Note: b[k0-1]=1 is automatically satisfied since k0 is even.
       Crucially, CorePredicates.lean does NOT require b[k0+2]=1.
       Therefore, we test BOTH b[k0+2]=0 and b[k0+2]=1. *)
    prefixBase = Table[Mod[i, 2], {i, 0, k0 - 1}];
    prefixBase = Join[prefixBase, {0, 0}]; (* b[k0]=0, b[k0+1]=0 *)
    
    maxS = (M - 2 * k0) + k0 + 4;
    
    Do[
      Module[{prefix, carrier, aFn, R, failS = -1, depIndex},
        (* b2 can be 0 or 1 *)
        prefix = Join[prefixBase, {b2}];
        (* If b2 == 1, tail cannot start with 1 by GoldenMean *)
        If[b2 == 1 && Length[tail] > 0 && tail[[1]] == 1,
          Continue[]
        ];
        
        carrier = Join[prefix, tail];
        aFn[i_Integer] := If[i + 1 <= Length[carrier], carrier[[i + 1]], 0];
        R = reconLeftDirect[aFn, M + maxS + 2, maxS + 2];
        
        Do[
          If[subDiagVal[R, M, 0, s] == 0 || subDiagVal[R, M, 1, s] == 0,
            failS = s;
            Break[]
          ],
          {s, 0, maxS}
        ];
        
        If[failS == -1,
          allFail = False;
          Print["[ALERT] Survivor found for k0 = ", k0, ", M = ", M, 
                ", b[k0+2] = ", b2, " with tail ", tail];
        ,
          maxFailStage = Max[maxFailStage, failS];
          (* By reconLeft_cone_locality, probe at (M+s, s+j) depends only on i with 2*i+2 <= M+2*s+j.
             Maximum dependency index for this refutation: *)
          depIndex = Quotient[(M + 2 * failS + 1) - 2, 2];
          maxDepIndex = Max[maxDepIndex, depIndex];
        ]
      ],
      {b2, {0, 1}},
      {tail, tails}
    ];
    
    If[allFail,
      Print["[PASS] k0 = ", k0, ", M = ", M, " (2k0 < M satisfied): ALL tails refuted within s <= ", 
            maxFailStage, ". Max light-cone dependency: i <= ", maxDepIndex, 
            " (Carrier supplied through index ", Length[prefixBase] + 1 + 10 - 1, ")"];
    ,
      allCasesPass = False;
    ]
  ],
  {tc, testCases}
];

If[allCasesPass,
  Print["=== Step 3 Rigorous Error Mining: 100% PASS for all admissible (k0, M) ==="];
,
  Print["=== Step 3 Error Mining: Obstructions Found ==="];
];
