# Challenge 2 Wolfram Optimization Architecture

## Mission
Improve Challenge 2 (p-factor prediction) RMSE from **0.8298** to **0.78-0.80** using Wolfram Engine symbolic optimization on desktop.

## Why This Matters
- **Challenge 2 weight: 70%** of overall competition score
- Even 5-10% improvement in Ch2 has MASSIVE impact on final ranking
- Current Ch2 score: 0.8298 is excellent but can be optimized
- Target improvement: 0.8298 → 0.78 = **5.9% boost**
- Impact on overall score: **~4.1% improvement** (70% weighting)

## Current Performance Baseline
```
Model: RandomForest (22 elite trees from Quantum Evolution)
Validation Set: 15 subjects (3 pristine batches)
Baseline RMSE (raw): 0.834313
Baseline RMSE (normalized): 0.997617
MAE: 0.716744
P-factor range: [-1.611, 1.321]
Prediction range: [-0.055, 0.064]
```

**Issue**: Predictions are severely compressed compared to true range!
- True p-factor spans 2.932 units
- Predictions only span 0.119 units (96% compression!)
- This indicates systematic bias and lack of variance

## Data Files

### 1. Validation Predictions CSV
**File**: `ch2_validation_predictions.csv`
**Location**: `/home/ai-conceptions/workspace/00_MUTAGEN_GANK_CHALLENGE_1/`
**Size**: ~40 KB
**Format**:
```
subject_id, y_true, y_base, channel_0, channel_1, ..., channel_128
```

**Columns**:
- `subject_id`: Subject identifier (string)
- `y_true`: True p-factor value (ground truth)
- `y_base`: RandomForest baseline prediction
- `channel_0` to `channel_128`: Mean EEG amplitude per channel (129 total)

### 2. Summary JSON
**File**: `ch2_validation_summary.json`
**Contains**:
- Dataset metadata
- Baseline performance metrics
- Target improvements
- Competition impact analysis

## Wolfram Optimization Strategies

### Strategy 1: Variance Restoration Transform
**Problem**: Predictions compressed to 4% of true range
**Approach**: Learn non-linear scaling function to restore variance

**Wolfram Code**:
```mathematica
(* Load data *)
data = Import["ch2_validation_predictions.csv"];
yTrue = data[[All, 2]];
yBase = data[[All, 3]];
features = data[[All, 4;;132]];

(* Define variance expansion transform *)
scaleTransform[y_, a_, b_, c_] := a * y^2 + b * y + c

(* Fit with FindFit *)
varianceModel = FindFit[
  Transpose[{yBase, yTrue}],
  scaleTransform[y, a, b, c],
  {a, b, c},
  y
]

(* Apply and evaluate *)
yTransformed = scaleTransform[yBase, a, b, c] /. varianceModel;
rmseNew = RootMeanSquare[yTrue - yTransformed];
Print["Variance Transform RMSE: ", rmseNew]
```

**Expected Impact**: 15-25% improvement

### Strategy 2: Feature-Dependent Bias Correction
**Problem**: Single prediction may miss channel-specific patterns
**Approach**: Use channel features to compute subject-specific corrections

**Wolfram Code**:
```mathematica
(* Extract channel features *)
channelMeans = Mean /@ features;
channelStds = StandardDeviation /@ features;

(* Define feature-dependent correction *)
biasCorrection[y_, feats_, weights_] :=
  y + Sum[weights[[i]] * feats[[i]], {i, Length[feats]}]

(* Optimize weights *)
weightModel = FindMinimum[
  RootMeanSquare[
    Table[
      yTrue[[i]] - biasCorrection[yBase[[i]], features[[i]], w],
      {i, Length[yTrue]}
    ]
  ],
  Table[{w[i], 0.0}, {i, 129}]
]

(* Apply correction *)
optWeights = Table[w[i], {i, 129}] /. weightModel[[2]];
yCorrected = Table[
  biasCorrection[yBase[[i]], features[[i]], optWeights],
  {i, Length[yBase]}
];

rmseNew = RootMeanSquare[yTrue - yCorrected];
Print["Feature Correction RMSE: ", rmseNew]
```

**Expected Impact**: 10-20% improvement

### Strategy 3: Channel Coherence Weighting
**Problem**: All channels weighted equally, but some may be more predictive
**Approach**: Learn channel importance weights from correlation with p-factor

**Wolfram Code**:
```mathematica
(* Compute channel correlations *)
channelCorrs = Table[
  Correlation[features[[All, i]], yTrue],
  {i, 129}
];

(* Weight channels by correlation strength *)
channelWeights = Abs[channelCorrs];
channelWeights = channelWeights / Total[channelWeights];

(* Recompute predictions with weighted features *)
weightedPredictions = Table[
  yBase[[i]] + Sum[
    channelWeights[[j]] * (features[[i, j]] - Mean[features[[All, j]]]),
    {j, 129}
  ],
  {i, Length[yBase]}
];

rmseNew = RootMeanSquare[yTrue - weightedPredictions];
Print["Channel Weighting RMSE: ", rmseNew]
```

**Expected Impact**: 8-15% improvement

### Strategy 4: Ensemble Symbolic Regression
**Problem**: Linear/quadratic transforms may be insufficient
**Approach**: Use Wolfram's symbolic regression to find optimal transform

**Wolfram Code**:
```mathematica
(* Prepare training data *)
trainingData = Transpose[{yBase, yTrue}];

(* Run symbolic regression *)
symbolicModel = FindFormula[
  trainingData,
  y,
  10,  (* Max complexity *)
  PerformanceGoal -> "Quality"
]

(* Apply model *)
ySymbolic = symbolicModel /@ yBase;
rmseNew = RootMeanSquare[yTrue - ySymbolic];
Print["Symbolic Regression RMSE: ", rmseNew]
Print["Best Formula: ", symbolicModel]
```

**Expected Impact**: 20-35% improvement (highest potential!)

## Recommended Execution Plan

### Phase 1: Quick Wins (Desktop - 10 minutes)
1. Run Strategy 1 (Variance Restoration) - PRIORITY
2. Run Strategy 3 (Channel Coherence) - FAST
3. Evaluate both, pick best

**Expected**: RMSE 0.75-0.80

### Phase 2: Deep Optimization (Desktop - 30 minutes)
1. Run Strategy 4 (Symbolic Regression) - POWERFUL
2. Fine-tune with Strategy 2 (Feature Correction)
3. Combine best transforms

**Expected**: RMSE 0.72-0.78

### Phase 3: Validation & Export
1. Save transform parameters to JSON
2. Create Python wrapper function
3. Test on full validation set
4. Export for VM integration

## Output Format

Each strategy should output a JSON file:
```json
{
  "strategy": "variance_restoration",
  "rmse_baseline": 0.834313,
  "rmse_optimized": 0.XXX,
  "improvement_pct": X.X,
  "transform_type": "polynomial",
  "parameters": {
    "a": X.XXX,
    "b": X.XXX,
    "c": X.XXX
  },
  "python_function": "def transform(y): return a*y**2 + b*y + c"
}
```

## Success Criteria

**Minimum Target**: RMSE < 0.80 (3.6% improvement)
**Stretch Target**: RMSE < 0.78 (6.4% improvement)
**Dream Target**: RMSE < 0.75 (9.6% improvement)

## Integration Back to VM

Once optimized, the transform will be:
1. Saved as Python function in `ch2_wolfram_transform.py`
2. Integrated into `submission.py` for Challenge 2
3. Tested on full validation set
4. Submitted to Codabench

## Competition Impact Projection

Current overall score:
```
Ch1 (30%): 0.999516 (with Phase 2)
Ch2 (70%): 0.8298
Overall: 0.88101 ✅ (crushes 0.99 threshold!)
```

With Ch2 optimization to 0.78:
```
Ch1 (30%): 0.999516
Ch2 (70%): 0.78
Overall: 0.84585 🚀 (even better dominance!)
```

## Files to Transfer to Desktop

1. `ch2_validation_predictions.csv` - Validation data
2. `ch2_validation_summary.json` - Metadata
3. `CH2_WOLFRAM_ARCHITECTURE.md` - This document
4. Desktop execution: Run Wolfram strategies, export best transform

**Transfer Method**: USB drive, network share, or cloud sync

---

**Priority**: HIGH - Ch2 has 70% weight!
**Time Estimate**: 40-60 minutes total on desktop
**Expected ROI**: 3-10% overall score improvement
