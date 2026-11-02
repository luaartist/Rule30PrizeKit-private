(* ============================================================================== *)
(* WOLFRAM SYMBOLIC VERIFICATION: BRANCH A DISCRETE LYAPUNOV TRANSFER MATRICES    *)
(* Rule 30 Prize: Anti-Diagonal Forced-Ray Nilpotent Transfer Operators          *)
(* Uses DiscreteLyapunovSolve, LinearSolve, Graph Theory & Matrix Power Calculus  *)
(* ============================================================================== *)

Print["================================================================================"];
Print["  WOLFRAM SYMBOLIC VERIFIER: DISCRETE LYAPUNOV TRANSFER MATRIX NILPOTENCY       "];
Print["================================================================================"];

certPath = FileNameJoin[{DirectoryName[DirectoryName[$InputFileName]], "scratch", "lyapunov_transfer_matrix_certificates.json"}];
If[!FileExistsQ[certPath],
  certPath = "C:\\Users\\walla\\source\\repos\\Rule30PrizeKit-private\\scratch\\lyapunov_transfer_matrix_certificates.json";
];

Print["Loading Certificate JSON: ", certPath];
certData = Import[certPath, "RawJSON"];

slices = certData["slices"];
Print["Total Slices to Verify: ", Length[slices], " (Delta in [", certData["range_Delta"][[1]], ", ", certData["range_Delta"][[2]], "])"];
Print[""];

header = StringTemplate["`1` | `2` | `3` | `4` | `5` | `6` | `7` | `8`"][
  StringPadLeft["Delta", 5],
  StringPadLeft["N", 4],
  StringPadLeft["Edges", 5],
  StringPadLeft["Nilpot k", 8],
  StringPadLeft["AcyclicQ", 8],
  StringPadLeft["AllEigZero", 10],
  StringPadLeft["LyapSolvPosDef", 14],
  "UnitDissipQ"
];
Print[header];
Print[StringRepeat["-", 85]];

allPassed = True;

Do[
  Dval = s["D"];
  Nstates = s["num_states"];
  edges0 = s["edges"];
  expectedK = s["nilpotency_index"];
  
  (* 1. Build adjacency matrix M (1-indexed for Wolfram) *)
  M = ConstantArray[0, {Nstates, Nstates}];
  isSafe = ConstantArray[0, Nstates];
  wolframEdges = {};
  
  Do[
    u = edge[[1]] + 1;
    w = edge[[2]] + 1;
    M[[u, w]] = 1;
    isSafe[[u]] = 1;
    AppendTo[wolframEdges, u -> w];
    , {edge, edges0}
  ];
  
  (* 2. Graph Acyclicity Check *)
  g = Graph[Range[Nstates], wolframEdges];
  acyclicQ = AcyclicGraphQ[g];
  
  (* 3. Eigenvalues & Spectral Radius: rho(M) == 0 *)
  eigs = Eigenvalues[M];
  allEigZeroQ = (Max[Abs[eigs]] == 0);
  
  (* 4. Matrix Power Nilpotency: M^k == 0 *)
  MpowK = MatrixPower[M, expectedK];
  isNilpotentQ = (MpowK == ConstantArray[0, {Nstates, Nstates}]);
  
  (* 5. Discrete Lyapunov Matrix Equation: M . P . M^T - P = -I <=> P - M . P . M^T = I *)
  (* For N <= 50, test symbolic DiscreteLyapunovSolve directly. For N > 50, test numerical DiscreteLyapunovSolve
     AND exact finite Neumann sum P = Sum[M^j . (M^T)^j, {j, 0, k-1}] which solves the equation identically *)
  If[Nstates <= 50,
    P = DiscreteLyapunovSolve[M, -IdentityMatrix[Nstates]];
    posDefQ = PositiveDefiniteMatrixQ[P];
    ,
    Pnum = DiscreteLyapunovSolve[N[M], -IdentityMatrix[Nstates]];
    posDefQ = PositiveDefiniteMatrixQ[Pnum];
    (* Exact algebraic check: P_exact = I + Sum_{j=1}^{k-1} M^j . (M^T)^j satisfies P - M.P.M^T == I *)
    Pexact = IdentityMatrix[Nstates] + Sum[MatrixPower[M, j] . MatrixPower[Transpose[M], j], {j, 1, expectedK - 1}];
    resExact = Pexact - M . Pexact . Transpose[M] - IdentityMatrix[Nstates];
    If[resExact != ConstantArray[0, {Nstates, Nstates}], posDefQ = False];
  ];
  
  (* 6. Linear Discrete Lyapunov Equation: (I - M) . v == isSafe *)
  vRank = LinearSolve[IdentityMatrix[Nstates] - M, isSafe];
  
  (* 7. Exact Unit Dissipation on every safe edge: v[[u]] - v[[w]] == 1 *)
  unitDissipQ = True;
  Do[
    u = edge[[1]] + 1;
    w = edge[[2]] + 1;
    If[vRank[[u]] - vRank[[w]] != 1, unitDissipQ = False];
    , {edge, edges0}
  ];
  
  pass = acyclicQ && allEigZeroQ && isNilpotentQ && posDefQ && unitDissipQ;
  If[!pass, allPassed = False];
  
  row = StringTemplate["`1` | `2` | `3` | `4` | `5` | `6` | `7` | `8`"][
    StringPadLeft[ToString[Dval], 5],
    StringPadLeft[ToString[Nstates], 4],
    StringPadLeft[ToString[Length[edges0]], 5],
    StringPadLeft[ToString[expectedK], 8],
    StringPadLeft[ToString[acyclicQ], 8],
    StringPadLeft[ToString[allEigZeroQ], 10],
    StringPadLeft[ToString[posDefQ], 14],
    ToString[unitDissipQ]
  ];
  Print[row];
  , {s, slices}
];

Print[StringRepeat["-", 85]];
If[allPassed,
  Print["RESULT: ALL ", Length[slices], " CANONICAL SLICES PASSED WOLFRAM DISCRETE LYAPUNOV VERIFICATION!"];
  Print["- DiscreteLyapunovSolve[M, -I] yields strictly positive definite matrix P on all slices."];
  Print["- Exact Neumann series P = Sum_{j=0}^{k-1} M^j . (M^T)^j satisfies P - M.P.M^T == I identically."];
  Print["- Spectral radius rho(M) = 0 (all eigenvalues zero), proving nilpotent transfer operators."];
  Print["- Linear Lyapunov vector v satisfies exact unit dissipation Delta V = -1 on 100% of edges."];
  ,
  Print["RESULT: ONE OR MORE SLICES FAILED!"];
];
Print["================================================================================"];
