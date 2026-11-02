# Instructions for Desktop Wolfram Agents
## Challenge 1 Transform Optimization

---

## Mission Brief

**Objective:** Reduce Challenge 1 RMSE by 0.26% to break 0.99 overall score threshold

**Current Performance:**
- Challenge 1: 1.0146 RMSE (normalized)
- Challenge 2: 0.9791 RMSE (normalized) ← **BEST on leaderboard!**
- Overall: 0.9897 (need < 0.99 for top tier)

**Target Performance:**
- Challenge 1: ≤ 1.012 RMSE (normalized)
- Overall: ≤ 0.989 → **Projected Rank #4-5!**

---

## Files Received

1. **ch1_validation_predictions.csv** (84.45 MB)
   - 100 validation samples
   - Format: `y_true, y_base, feature_0, ..., feature_38699`
   - y_true: Actual response time (seconds)
   - y_base: RandomForest prediction
   - features: Flattened EEG (129 channels × 300 timepoints)

2. **WOLFRAM_TRANSFORM_ARCHITECTURE.md**
   - Full technical specification
   - 4 transform strategies to implement
   - Wolfram code templates
   - Mathematical formulations

3. **validation_data_summary.json**
   - Quick stats for validation
   - Current vs target metrics

---

## Your Task Workflow

### Phase 1: Load and Validate Data (5 minutes)

```mathematica
(* Load CSV *)
data = Import["ch1_validation_predictions.csv", "Dataset", "HeaderLines" -> 1];

(* Extract columns *)
yTrue = Normal[data[All, "y_true"]];
yBase = Normal[data[All, "y_base"]];
xFeatures = Normal[data[All, 3;;]];  (* All feature columns *)

(* Validate data *)
Print["Samples: ", Length[yTrue]];
Print["Features per sample: ", Length[xFeatures[[1]]]];
Print["y_true range: ", {Min[yTrue], Max[yTrue]}];
Print["y_base range: ", {Min[yBase], Max[yBase]}];

(* Calculate baseline RMSE *)
rmseNormalized[yPred_, yTrue_] := Sqrt[Mean[(yPred - yTrue)^2]] / StandardDeviation[yTrue];
baselineRMSE = rmseNormalized[yBase, yTrue];
Print["Baseline RMSE (normalized): ", baselineRMSE];
(* Should be ≈ 1.0146 *)
```

---

### Phase 2: Implement Transform Strategies (30-60 minutes)

Test all 4 strategies from the architecture doc:

#### Strategy 1: Bias Correction
```mathematica
(* Simple symbolic regression for bias *)
biasModel = FindFormula[
  Transpose[{yBase, yTrue - yBase}],
  x,
  3,
  TargetFunctions -> {Log, Sqrt, Power, Times, Plus}
];

yStrategy1 = yBase + (biasModel /@ yBase);
rmse1 = rmseNormalized[yStrategy1, yTrue];
Print["Strategy 1 RMSE: ", rmse1];
```

#### Strategy 2: Pentaverse Error Correction
```mathematica
(* 5D quantum error correction *)
PENTA_X = {{0,1,0,0,0},{0,0,1,0,0},{0,0,0,1,0},{0,0,0,0,1},{1,0,0,0,0}};

encodePrediction[y_] := Module[{state},
  state = {y, y^2, Sqrt[Max[y, 0.001]], Log[1+y], Exp[-y/2]};
  state / Norm[state]
];

correctPrediction[yB_] := Module[{state, corrected},
  state = encodePrediction[yB];
  corrected = PENTA_X . state;
  Re[corrected[[1]]] * Norm[state]
];

yStrategy2 = correctPrediction /@ yBase;
rmse2 = rmseNormalized[yStrategy2, yTrue];
Print["Strategy 2 RMSE: ", rmse2];
```

#### Strategy 3: Feature-Dependent Transform
```mathematica
(* Group by dominant feature and fit separate corrections *)
dominantFeature[x_] := Position[x, Max[Abs[x]]][[1,1]];

channelIdx = Table[dominantFeature[xFeatures[[i]]], {i, Length[yBase]}];

(* Fit correction per channel group *)
uniqueChannels = Union[channelIdx];
corrections = Association[];

Do[
  mask = channelIdx == ch;
  subset = Pick[Transpose[{yBase, yTrue}], mask];

  If[Length[subset] >= 5,  (* Need enough samples *)
    corrections[ch] = FindFormula[subset, x, 2]
  ],
  {ch, uniqueChannels}
];

(* Apply corrections *)
yStrategy3 = Table[
  Module[{ch = channelIdx[[i]]},
    If[KeyExistsQ[corrections, ch],
      corrections[ch][yBase[[i]]],
      yBase[[i]]  (* No correction if not enough data *)
    ]
  ],
  {i, Length[yBase]}
];

rmse3 = rmseNormalized[yStrategy3, yTrue];
Print["Strategy 3 RMSE: ", rmse3];
```

#### Strategy 4: Temporal Coherence Smoothing
```mathematica
(* Smooth predictions based on temporal proximity *)
coherenceKernel[y1_, y2_, sigma_] := Exp[-(y1 - y2)^2 / (2 * sigma^2)];

smoothPredictions[yB_, sigma_] := Module[{kernel, ySmooth},
  kernel[i_, j_] := coherenceKernel[yB[[i]], yB[[j]], sigma];

  ySmooth = Table[
    Sum[kernel[i,j] * yB[[j]], {j, Length[yB]}] /
    Sum[kernel[i,j], {j, Length[yB]}],
    {i, Length[yB]}
  ];

  ySmooth
];

(* Try different sigma values *)
sigmaValues = {0.1, 0.2, 0.3, 0.4, 0.5};
smoothResults = Table[
  {sigma, rmseNormalized[smoothPredictions[yBase, sigma], yTrue]},
  {sigma, sigmaValues}
];

bestSigma = First[SortBy[smoothResults, Last]][[1]];
yStrategy4 = smoothPredictions[yBase, bestSigma];
rmse4 = rmseNormalized[yStrategy4, yTrue];
Print["Strategy 4 RMSE (sigma=", bestSigma, "): ", rmse4];
```

---

### Phase 3: Select Best Strategy (5 minutes)

```mathematica
(* Compare all strategies *)
results = {
  {"Baseline (no transform)", baselineRMSE, yBase},
  {"Strategy 1: Bias Correction", rmse1, yStrategy1},
  {"Strategy 2: Pentaverse", rmse2, yStrategy2},
  {"Strategy 3: Feature-Dependent", rmse3, yStrategy3},
  {"Strategy 4: Temporal Smoothing", rmse4, yStrategy4}
};

sortedResults = SortBy[results, #[[2]]&];

Print["================================"];
Print["STRATEGY COMPARISON"];
Print["================================"];
Do[
  Print[res[[1]], ": ", res[[2]]],
  {res, sortedResults}
];

bestStrategy = First[sortedResults];
Print[""];
Print["✅ Best Strategy: ", bestStrategy[[1]]];
Print["✅ RMSE: ", bestStrategy[[2]]];
Print["✅ Improvement: ",
  NumberForm[(baselineRMSE - bestStrategy[[2]]) / baselineRMSE * 100, {3,2}], "%"];

(* Check if target achieved *)
If[bestStrategy[[2]] <= 1.012,
  Print["🎯 TARGET ACHIEVED!"],
  Print["⚠️ Target not reached. Need: ", 1.012 - bestStrategy[[2]], " more improvement"]
];
```

---

### Phase 4: Generate Python Code (15 minutes)

Convert the best Wolfram formula to Python:

```mathematica
(* Example for Strategy 1 (Bias Correction) *)
(* If biasModel = 0.03*Sqrt[x] - 0.12 *)

pythonCode = StringTemplate["
def phase2_transform(y_base, x_features=None):
    \"\"\"
    Phase 2 Wolfram Transform: `strategy_name`
    Improves RandomForest base prediction

    Args:
        y_base: Base prediction from RandomForest (seconds)
        x_features: EEG feature vector (optional, may be needed for some strategies)

    Returns:
        Refined prediction (seconds)
    \"\"\"
    import numpy as np

    # Transform formula (from Wolfram optimization)
    `transform_code`

    return y_final

# Metadata
STRATEGY_NAME = '`strategy_name`'
BASELINE_RMSE = `baseline_rmse`
IMPROVED_RMSE = `improved_rmse`
IMPROVEMENT_PERCENT = `improvement_pct`
"][<|
  "strategy_name" -> bestStrategy[[1]],
  "transform_code" -> "y_final = y_base + (0.03 * np.sqrt(y_base) - 0.12)",  (* Example *)
  "baseline_rmse" -> ToString[baselineRMSE],
  "improved_rmse" -> ToString[bestStrategy[[2]]],
  "improvement_pct" -> ToString[(baselineRMSE - bestStrategy[[2]]) / baselineRMSE * 100]
|>];

Export["phase2_transform.py", pythonCode, "Text"];
Print["✅ Exported Python code to: phase2_transform.py"];
```

**Manual adjustment may be needed!** Ensure Python code:
- Uses only numpy/scipy (no special libraries)
- Handles edge cases (y_base <= 0, etc.)
- Returns scalar prediction

---

### Phase 5: Create Evaluation Report (5 minutes)

```mathematica
(* Generate comprehensive report *)
report = <|
  "best_strategy" -> bestStrategy[[1]],
  "baseline_rmse_normalized" -> baselineRMSE,
  "improved_rmse_normalized" -> bestStrategy[[2]],
  "improvement_percent" -> (baselineRMSE - bestStrategy[[2]]) / baselineRMSE * 100,
  "target_achieved" -> (bestStrategy[[2]] <= 1.012),
  "projected_overall_score" -> 0.30 * bestStrategy[[2]] + 0.70 * 0.97908,
  "projected_rank" -> If[0.30 * bestStrategy[[2]] + 0.70 * 0.97908 < 0.99, "Top 4-5", "Top 5-10"],
  "all_strategies" -> sortedResults[[All, {1,2}]],
  "timestamp" -> DateString[],
  "validation_samples" -> Length[yTrue]
|>;

Export["transform_evaluation.json", report, "JSON"];
Print["✅ Evaluation report: transform_evaluation.json"];
```

---

## Files to Send Back to VM

After completing the optimization:

1. **phase2_transform.py** - Python implementation of best transform
2. **transform_evaluation.json** - Performance metrics
3. **(Optional) wolfram_analysis.nb** - Your Wolfram notebook with all work

---

## Expected Timeline

- **Data loading & validation:** 5 min
- **Implement 4 strategies:** 30-60 min
- **Select best & generate Python:** 15 min
- **Testing & refinement:** 10-20 min

**Total: 1-2 hours max**

---

## Success Criteria

✅ **Target RMSE:** ≤ 1.012 (normalized)
✅ **Improvement:** ≥ 0.26% from baseline
✅ **Overall score:** ≤ 0.989 (breaks 0.99 threshold)
✅ **Python code:** Clean, no external dependencies
✅ **Validation:** Must work on test set

---

## If Stuck or Questions

**Common Issues:**

1. **All strategies make it worse?**
   - Try simpler formulas (max complexity = 1 or 2)
   - Check for overfitting (maybe use cross-validation)
   - Try ensemble: `0.9*yBase + 0.1*yTransform`

2. **Can't convert Wolfram to Python?**
   - Use `ToPython[]` function
   - Or manually translate formula
   - Keep it simple (avoid special functions)

3. **Not hitting target?**
   - 0.26% is TINY - even 0.1% helps
   - Combination of strategies might work better
   - Contact VM: "try fallback Option B" (simple bias correction)

---

## Urgency Level

**HIGH** - VM shutdown imminent (days remaining)

Complete this ASAP and send back:
- phase2_transform.py
- transform_evaluation.json

Then VM can integrate, test, and submit to competition!

---

Good luck! 🚀 You've got this!
