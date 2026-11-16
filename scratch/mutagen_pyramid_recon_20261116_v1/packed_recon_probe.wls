(* Packed temporal-column inverse reconstruction, windowWeight / 010 / clamping-gate probes,
   and k = P horizon slack pair structure test (steps = 128, Wolfram Engine 14.2) *)

steps = 128;
ca = CellularAutomaton[30, {{1}, 0}, steps];
cell[t_Integer, p_Integer] := If[Abs[p] > t, 0, ca[[t + 1, steps + 1 + p]]];

(* Pack time slice t = 0..steps of column -k into integer W_k (bit t = cell[t, -k]) *)
packColumn[k_Integer] := Sum[cell[t, -k] * BitShiftLeft[1, t], {t, 0, steps}];

(* Exact packed temporal-column inverse reconstruction recurrence:
   W_{k+2} = BitXor[BitShiftRight[W_{k+1}, 1], BitOr[W_{k+1}, W_k]] *)
packedStep[wPrev_Integer, wCurr_Integer] :=
  BitXor[BitShiftRight[wCurr, 1], BitOr[wCurr, wPrev]];

(* Build W_0..W_128 from exact Rule 30 columns W_0 (center) and W_1 (col -1) *)
W = Association[0 -> packColumn[0], 1 -> packColumn[1]];
Do[
  W[k + 2] = packedStep[W[k], W[k + 1]],
  {k, 0, steps - 2}
];

(* Verify packed W_k matches exact CA cell[t, -k] on all valid in-horizon bits 0 <= t <= steps + 1 - k *)
mismatches = 0;
firstMismatch = Null;
Do[
  tMax = Min[steps, steps + 1 - k];
  Do[
    wBit = BitGet[W[k], t];
    caBit = cell[t, -k];
    If[wBit =!= caBit,
      mismatches++;
      If[firstMismatch === Null, firstMismatch = {k, t, wBit, caBit}]
    ],
    {t, 0, tMax}
  ],
  {k, 0, 64}
];

(* Also verify ZBL packed reconstruction Z_0 = 0, Z_1 = col(-1) against scalar recon recurrence *)
Z = Association[0 -> 0, 1 -> packColumn[1]];
Do[
  Z[k + 2] = packedStep[Z[k], Z[k + 1]],
  {k, 0, 62}
];
reconArr = ConstantArray[0, {65, steps + 2}];
Do[reconArr[[2, t + 1]] = cell[t, -1], {t, 0, steps}];
Do[
  Do[
    reconArr[[k + 3, t + 1]] = BitXor[reconArr[[k + 2, t + 2]], BitOr[reconArr[[k + 2, t + 1]], reconArr[[k + 1, t + 1]]]],
    {t, 0, steps - k - 1}
  ],
  {k, 0, 62}
];
zblMismatches = 0;
Do[
  tMax = Min[steps, steps + 1 - k];
  Do[
    If[BitGet[Z[k], t] =!= reconArr[[k + 1, t + 1]], zblMismatches++],
    {t, 0, tMax}
  ],
  {k, 0, 64}
];

(* Window weight helpers *)
windowBits[w_Integer, t0_Integer, len_Integer] :=
  Table[BitGet[w, t0 + j], {j, 0, len - 1}];
windowWeightPacked[w_Integer, t0_Integer, len_Integer] :=
  Total[windowBits[w, t0, len]];
windowWeightSpatial[t_Integer, k_Integer] :=
  Sum[cell[t, j], {j, -k, k}];

(* Test spatial windowWeight invariance / bounds across k = 1..64 *)
spatialStats = Table[
  Module[{vals = Table[windowWeightSpatial[t, k], {t, k, steps}], cands},
    <|
      "k" -> k,
      "width" -> 2 * k + 1,
      "min_weight" -> Min[vals],
      "max_weight" -> Max[vals],
      "mean_weight" -> N[Mean[vals], 6],
      "is_constant" -> (Min[vals] == Max[vals])
    |>
  ],
  {k, 1, 64}
];

(* Test temporal windowWeight of W_k across ALL k = 1..64 (full in-cone weight & density)
   and sliding window of length 16 across k = 1..56 *)
temporalWinLen = 16;
colInConeStats = Table[
  Module[{inConeLen = steps + 2 - 2 * k, wWeight, edgeBit},
    wWeight = Sum[BitGet[W[k], t], {t, k, steps + 1 - k}];
    edgeBit = BitGet[W[k], k];
    <|
      "k" -> k,
      "cone_edge_bit" -> edgeBit,
      "col_incone_weight" -> wWeight,
      "col_incone_len" -> inConeLen,
      "col_incone_density" -> N[wWeight / inConeLen, 6]
    |>
  ],
  {k, 1, 64}
];

temporalColStats = Table[
  Module[{winWeights},
    winWeights = Table[windowWeightPacked[W[k], t0, temporalWinLen], {t0, k, steps + 1 - k - temporalWinLen + 1}];
    <|
      "k" -> k,
      "win16_min" -> Min[winWeights],
      "win16_max" -> Max[winWeights],
      "win16_is_constant" -> (Min[winWeights] == Max[winWeights])
    |>
  ],
  {k, 1, 56}
];

(* Test 010 occurrences at row t+1 across depths k..k+2 and verify forcing at (t, -(k+4))
   Wait: for depths k+1, k+2, k+3 at row t+1:
   In ZBL (Z): Z_{k+1}, Z_{k+2}, Z_{k+3} at bit t+1 being (0,1,0) forces Z_{k+4} bit t = 1.
   In actual Rule 30 (W): W_{k+1}, W_{k+2}, W_{k+3} at bit t+1 being (0,1,0) forces W_{k+4} bit t = 1! *)
row1W010Count = 0;
row1Z010Count = 0;
allRowsW010Count = 0;
allRowsW010ForcedBlackOK = 0;
allRowsZ010Count = 0;
allRowsZ010ForcedBlackOK = 0;
colTemporal010Counts = ConstantArray[0, 64];

Do[
  (* Row 1 (t = 0) across k = 0..60 (depths k+1, k+2, k+3 in 1..63, forced depth k+4 in 4..64) *)
  If[BitGet[W[k + 1], 1] == 0 && BitGet[W[k + 2], 1] == 1 && BitGet[W[k + 3], 1] == 0,
    row1W010Count++
  ];
  If[BitGet[Z[k + 1], 1] == 0 && BitGet[Z[k + 2], 1] == 1 && BitGet[Z[k + 3], 1] == 0,
    row1Z010Count++
  ],
  {k, 0, 60}
];

Do[
  Do[
    If[BitGet[W[k + 1], t + 1] == 0 && BitGet[W[k + 2], t + 1] == 1 && BitGet[W[k + 3], t + 1] == 0,
      allRowsW010Count++;
      If[BitGet[W[k + 4], t] == 1, allRowsW010ForcedBlackOK++]
    ];
    If[BitGet[Z[k + 1], t + 1] == 0 && BitGet[Z[k + 2], t + 1] == 1 && BitGet[Z[k + 3], t + 1] == 0,
      allRowsZ010Count++;
      If[BitGet[Z[k + 4], t] == 1, allRowsZ010ForcedBlackOK++]
    ],
    {k, 0, 60}
  ],
  {t, 0, 63}
];

Do[
  Module[{cnt = 0},
    Do[
      If[BitGet[W[k], t] == 0 && BitGet[W[k], t + 1] == 1 && BitGet[W[k], t + 2] == 0,
        cnt++
      ],
      {t, k, steps + 1 - k - 2}
    ];
    colTemporal010Counts[[k]] = cnt;
  ],
  {k, 1, 64}
];

(* Clamping-gate density invariants across k = 1..64:
   1. Center column D_t(t) = cell[t, 0] clamp gate density (Phase 5a)
   2. Lower clamp gate W_k[t] == 1, middle clamp gate W_{k+1}[t] == 1, OR clamp gate (W_{k+1} | W_k)[t] == 1,
      and verification of exact clamp law: whenever BitOr[W_{k+1}, W_k] bit t == 1, W_{k+2}[t] == 1 - W_{k+1}[t+1] *)
centerSeq = Table[cell[t, 0], {t, 0, steps}];
centerDensityAll = N[Mean[centerSeq], 6];
centerDensity64 = N[Mean[Take[centerSeq, 65]], 6];
centerOneRuns = Length /@ Select[Split[centerSeq], First[#] == 1 &];

clampGateStats = Table[
  Module[{tHi = steps - k, totalPts, orActive = 0, lowerActive = 0, midActive = 0, clampVerified = 0},
    totalPts = tHi - k + 1;
    Do[
      Module[{lo = BitGet[W[k], t], mid = BitGet[W[k + 1], t], nxt = BitGet[W[k + 1], t + 1], out = BitGet[W[k + 2], t]},
        If[lo == 1, lowerActive++];
        If[mid == 1, midActive++];
        If[BitOr[mid, lo] == 1,
          orActive++;
          If[out == 1 - nxt, clampVerified++]
        ]
      ],
      {t, k, tHi}
    ];
    <|
      "k" -> k,
      "points" -> totalPts,
      "lower_clamp_density" -> N[lowerActive / totalPts, 6],
      "mid_clamp_density" -> N[midActive / totalPts, 6],
      "or_clamp_density" -> N[orActive / totalPts, 6],
      "clamp_law_verified" -> (clampVerified == orActive)
    |>
  ],
  {k, 1, 63}
];

(* k = P horizon slack pair structure (U - 25 - P) on exact Rule 30 up to steps = 128 *)
refineStep[w_Integer, pool_List] := Module[{tr, fa},
  tr = Select[pool, cell[#, -(w + 1)] == 1 &];
  fa = Select[pool, cell[#, -(w + 1)] == 0 &];
  If[Length[fa] <= Length[tr], tr, fa]
];

testSlackConfig[t0_Integer, p_Integer, kCnt_Integer] := Module[
  {l0, u, wMax, wAtP, traj, first1W, jStar, lastPair, poolAtP, pairBoundOK},
  l0 = Table[t0 + m * p, {m, 0, kCnt - 1}];
  u = Last[l0];
  wMax = u - 25;
  wAtP = u - 25 - p;
  traj = FoldList[refineStep[#2, #1] &, l0, Range[0, wMax - 1]];
  first1W = FirstPosition[Length /@ traj, 1][[1]] - 1;
  jStar = first1W - 1;
  lastPair = traj[[jStar + 1]];
  poolAtP = traj[[wAtP + 1]];
  (* Pair bound at k = P: if t < u both in poolAtP then u == U *)
  pairBoundOK = AllTrue[Subsets[poolAtP, {2}], Last[#] == u &];
  <|
    "t0" -> t0,
    "P" -> p,
    "K" -> kCnt,
    "U" -> u,
    "U_minus_25" -> wMax,
    "W_at_k_eq_P" -> wAtP,
    "j_star" -> jStar,
    "first_1_W" -> first1W,
    "k_star" -> (wMax - jStar),
    "len_at_k_eq_P" -> Length[poolAtP],
    "pool_at_k_eq_P" -> poolAtP,
    "last_pair" -> lastPair,
    "u_minus_j_star" -> (Last[lastPair] - jStar),
    "slack_margin_after_collapse" -> (wAtP - first1W),
    "k_eq_P_pair_bound_ok" -> pairBoundOK
  |>
];

slackConfigs = {
  {54, 3, 4}, {54, 3, 8}, {54, 3, 16},
  {54, 4, 4}, {54, 4, 8},
  {54, 5, 4}, {54, 5, 8},
  {54, 6, 8}, {54, 7, 8}, {54, 8, 8}, {54, 10, 8},
  {54, 12, 7},
  {60, 3, 8}, {75, 5, 8}
};
slackResults = Apply[testSlackConfig, slackConfigs, {1}];

outAssoc = <|
  "steps" -> steps,
  "packed_vs_ca_mismatches_k_0_to_64" -> mismatches,
  "packed_vs_zbl_mismatches_k_0_to_64" -> zblMismatches,
  "window_weight_spatial_constant_count_k_1_to_64" -> Count[spatialStats, KeyValuePattern["is_constant" -> True]],
  "window_weight_spatial_min_k1_64" -> Min[Lookup[spatialStats, "min_weight"]],
  "window_weight_spatial_max_k1_64" -> Max[Lookup[spatialStats, "max_weight"]],
  "window_weight_spatial_sample" -> Take[spatialStats, 8],
  "window_weight_col_win16_constant_count_k_1_to_56" -> Count[temporalColStats, KeyValuePattern["win16_is_constant" -> True]],
  "window_weight_col_all_cone_edges_1_k_1_to_64" -> AllTrue[colInConeStats, #["cone_edge_bit"] == 1 &],
  "window_weight_col_density_min_k_1_to_64" -> Min[Lookup[colInConeStats, "col_incone_density"]],
  "window_weight_col_density_max_k_1_to_64" -> Max[Lookup[colInConeStats, "col_incone_density"]],
  "window_weight_col_density_mean_k_1_to_64" -> N[Mean[Lookup[colInConeStats, "col_incone_density"]], 6],
  "window_weight_col_sample_k_1_to_8" -> Take[colInConeStats, 8],
  "window_weight_col_win16_sample" -> Take[temporalColStats, 8],
  "row1_010_count_actual_rule30" -> row1W010Count,
  "row1_010_count_zbl_from_col_neg1" -> row1Z010Count,
  "all_rows_t_0_to_63_W_010_count" -> allRowsW010Count,
  "all_rows_t_0_to_63_W_010_forced_black_ok" -> allRowsW010ForcedBlackOK,
  "all_rows_t_0_to_63_Z_010_count" -> allRowsZ010Count,
  "all_rows_t_0_to_63_Z_010_forced_black_ok" -> allRowsZ010ForcedBlackOK,
  "temporal_col_010_counts_k_1_to_64_sum" -> Total[colTemporal010Counts],
  "temporal_col_010_counts_k_1_to_16" -> Take[colTemporal010Counts, 16],
  "center_clamp_density_0_to_128" -> centerDensityAll,
  "center_clamp_density_0_to_64" -> centerDensity64,
  "center_max_true_run" -> Max[centerOneRuns],
  "or_clamp_density_min_k_1_to_63" -> Min[Lookup[clampGateStats, "or_clamp_density"]],
  "or_clamp_density_max_k_1_to_63" -> Max[Lookup[clampGateStats, "or_clamp_density"]],
  "or_clamp_density_mean_k_1_to_63" -> N[Mean[Lookup[clampGateStats, "or_clamp_density"]], 6],
  "or_clamp_all_verified" -> AllTrue[clampGateStats, #["clamp_law_verified"] &],
  "clamp_gate_sample" -> Take[clampGateStats, 8],
  "slack_k_eq_P_all_len_1" -> AllTrue[slackResults, #["len_at_k_eq_P"] == 1 &],
  "slack_k_eq_P_all_pair_bound_ok" -> AllTrue[slackResults, #["k_eq_P_pair_bound_ok"] &],
  "slack_k_eq_P_results" -> slackResults
|>;

outPath = FileNameJoin[{DirectoryName[$InputFileName], "packed_recon_results.json"}];
Export[outPath, outAssoc, "JSON"];
Print[ExportString[outAssoc, "JSON"]];
