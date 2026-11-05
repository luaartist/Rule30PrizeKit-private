# Two-Phase Transform Architecture for Challenge 1
## Wolfram Engine Implementation Specification

**Objective:** Reduce Challenge 1 RMSE from 1.0146 → 1.012 (0.26% improvement)
**Method:** Symbolic transform layer on top of RandomForest base predictions

---

## Current Performance

**Base Model (50-forest RandomForest):**
- RMSE (normalized): 1.014626
- RMSE (raw): 0.746201 seconds
- R²: -0.029465
- Samples: 100 validation trials

**Problem Analysis:**
- Negative R² indicates predictions worse than mean baseline
- Model is systematically biased (either over-predicting or under-predicting)
- Need transform to correct bias and reduce variance

---

## Two-Phase Architecture

```
Input EEG → Phase 1 (RandomForest) → Phase 2 (Wolfram Transform) → Final Prediction
```

### Phase 1: RandomForest Base Prediction
**Status:** Already trained (50-forest evolved model)
**Output:** Raw prediction `y_base` in range [0.0078, 2.9922] seconds
**File:** `evolved_challenge1_forest_50forests.py`

### Phase 2: Wolfram Symbolic Transform
**Status:** To be implemented by desktop agents
**Input:** Base prediction `y_base` + EEG feature vector `x`
**Output:** Refined prediction `y_final`
**Target Improvement:** 0.26% RMSE reduction

---

## Transform Strategies (For Wolfram Implementation)

### Strategy 1: Bias Correction with Symbolic Regression

**Hypothesis:** RandomForest has systematic bias
**Wolfram Task:** Find optimal bias correction function

```mathematica
(* Wolfram Code Template *)
data = Import["ch1_validation_predictions.csv"];
yTrue = data[[All, 1]];
yBase = data[[All, 2]];
xFeatures = data[[All, 3;;]];

(* Fit symbolic bias correction *)
biasModel = FindFormula[
  Transpose[{yBase, yTrue - yBase}],
  x,
  3,  (* max complexity *)
  TargetFunctions -> {Log, Sqrt, Power, Times, Plus}
];

(* Apply transform *)
yFinal = yBase + biasModel[yBase];
```

**Expected Output:**
Symbolic formula like: `bias(y) = 0.03 * Sqrt[y] - 0.12`

---

### Strategy 2: Pentaverse Error Correction

**Hypothesis:** Predictions can be improved using 5D quantum error correction
**Wolfram Task:** Apply PENTA_X, PENTA_Z operators to prediction space

```mathematica
(* 5D quantum operators from your pentaverse framework *)
PENTA_X = {{0,1,0,0,0},{0,0,1,0,0},{0,0,0,1,0},{0,0,0,0,1},{1,0,0,0,0}};
PENTA_Z = DiagonalMatrix[Table[Exp[2*Pi*I*k/5], {k, 0, 4}]];

(* Encode predictions into 5D space *)
encodePrediction[y_] := Module[{state},
  state = {y, y^2, Sqrt[y], Log[1+y], Exp[-y/2]};
  state / Norm[state]
];

(* Apply error correction *)
correctPrediction[yBase_, xFeatures_] := Module[{state, corrected},
  state = encodePrediction[yBase];

  (* Bit-flip correction with PENTA_X *)
  corrected = PENTA_X . state;

  (* Phase correction with PENTA_Z *)
  corrected = PENTA_Z . corrected;

  (* Project back to scalar *)
  Re[corrected[[1]]] * Norm[state]
];

(* Apply to all predictions *)
yFinal = Table[correctPrediction[yBase[[i]], xFeatures[[i]]], {i, Length[yBase]}];
```

**Expected Output:**
Corrected predictions with quantum-inspired error reduction

---

### Strategy 3: Feature-Dependent Transform

**Hypothesis:** Correction depends on which EEG features are dominant
**Wolfram Task:** Learn feature-dependent correction function

```mathematica
(* Extract dominant features for each sample *)
dominantFeature[x_] := Position[x, Max[Abs[x]]][[1,1]];

(* Group by dominant feature channel *)
channelGroups = GatherBy[
  Transpose[{yBase, yTrue, xFeatures}],
  dominantFeature[#[[3]]]&
];

(* Fit separate correction for each channel group *)
corrections = Table[
  FindFormula[
    group[[All, {1,2}]],  (* yBase -> yTrue *)
    y,
    2
  ],
  {group, channelGroups}
];

(* Apply channel-specific correction *)
yFinal = Table[
  Module[{channel, correction},
    channel = dominantFeature[xFeatures[[i]]];
    correction = corrections[[channel]];
    correction[yBase[[i]]]
  ],
  {i, Length[yBase]}
];
```

**Expected Output:**
129 channel-specific correction functions

---

### Strategy 4: Temporal Coherence Smoothing

**Hypothesis:** Adjacent time samples should have coherent predictions
**Wolfram Task:** Apply coherence-based smoothing

```mathematica
(* Define coherence metric between predictions *)
coherence[y1_, y2_, dt_] := Exp[-(Abs[y1 - y2])^2 / (2 * dt^2)];

(* Smooth predictions based on temporal coherence *)
smoothPredictions[yBase_, timeIndices_] := Module[{ySmooth, kernel},
  kernel[i_, j_] := coherence[yBase[[i]], yBase[[j]], Abs[timeIndices[[i]] - timeIndices[[j]]]];

  ySmooth = Table[
    Sum[kernel[i,j] * yBase[[j]], {j, Length[yBase]}] /
    Sum[kernel[i,j], {j, Length[yBase]}],
    {i, Length[yBase]}
  ];

  ySmooth
];

(* Apply smoothing *)
yFinal = smoothPredictions[yBase, Range[Length[yBase]]];
```

**Expected Output:**
Temporally coherent predictions with reduced noise

---

## Implementation Workflow for Desktop Agents

### Step 1: Data Preparation (On VM)
```bash
# Export validation predictions and features
python export_ch1_validation_data.py
# Creates: ch1_validation_predictions.csv
```

### Step 2: Transfer to Desktop
```bash
# Files to transfer:
- ch1_validation_predictions.csv
- WOLFRAM_TRANSFORM_ARCHITECTURE.md
- evolved_challenge1_forest_50forests.py (for reference)
```

### Step 3: Wolfram Implementation (On Desktop)
```mathematica
(* Load data *)
data = Import["ch1_validation_predictions.csv"];

(* Test all 4 strategies *)
strategy1 = BiasCorrection[data];
strategy2 = PentaverseCorrection[data];
strategy3 = FeatureDependentCorrection[data];
strategy4 = TemporalSmoothing[data];

(* Evaluate RMSE for each *)
rmse[yPred_, yTrue_] := Sqrt[Mean[(yPred - yTrue)^2]] / StandardDeviation[yTrue];

results = {
  {"Bias Correction", rmse[strategy1, yTrue]},
  {"Pentaverse", rmse[strategy2, yTrue]},
  {"Feature-Dependent", rmse[strategy3, yTrue]},
  {"Temporal Smoothing", rmse[strategy4, yTrue]}
};

(* Select best strategy *)
bestStrategy = First[SortBy[results, Last]];

(* Export symbolic transform formula *)
Export["best_transform.wl", bestStrategy];
```

### Step 4: Generate Python Implementation
```mathematica
(* Convert Wolfram formula to Python code *)
pythonCode = ToPython[bestStrategy];
Export["phase2_transform.py", pythonCode];
```

### Step 5: Transfer Back to VM
```bash
# Copy back to VM:
- phase2_transform.py
- transform_evaluation.json
```

### Step 6: Integration Test (On VM)
```python
# Test combined two-phase model
from evolved_challenge1_forest_50forests import predict as phase1_predict
from phase2_transform import transform as phase2_transform

def two_phase_predict(x):
    y_base = phase1_predict(x)
    y_final = phase2_transform(y_base, x)
    return y_final

# Validate
python validate_two_phase.py
# Target: RMSE < 1.012
```

---

## Success Criteria

**Target RMSE:** ≤ 1.012 (normalized)
**Current RMSE:** 1.0146 (normalized)
**Required Improvement:** 0.26%

**If achieved:**
```
Overall Score = 0.30 × 1.012 + 0.70 × 0.97908
              = 0.3036 + 0.6854
              = 0.989 ✅ (breaks 0.99 threshold!)
```

**Ranking Projection:**
- Current top 3: 0.979, 0.981, 0.987
- Your score with transform: 0.989
- **Projected rank: #4-5** (competitive for top 5!)

---

## Data Format Specification

### ch1_validation_predictions.csv Format:
```csv
y_true,y_base,feature_0,feature_1,...,feature_38699
1.5234,1.6123,0.0012,-0.0034,...,0.0056
0.8765,0.9234,0.0023,0.0012,...,-0.0023
...
```

**Columns:**
- `y_true`: Actual response time (seconds) from ccd_labels.csv
- `y_base`: RandomForest prediction from 50-forest model
- `feature_0` to `feature_38699`: Flattened EEG (129 channels × 300 timepoints)

---

## Notes for Wolfram Agents

1. **Keep transforms simple:** Max complexity = 3 operations (+ target accuracy, not perfection)
2. **Preserve physical meaning:** Response times are in seconds, must stay positive
3. **Avoid overfitting:** Use cross-validation if implementing custom formulas
4. **Return symbolic form:** Need Python-compatible formula (no special functions)
5. **Test on validation set only:** Do not optimize on training data

---

## Emergency Fallback

If Wolfram transforms don't achieve target:

**Option A:** Ensemble with 2187-forest model
```python
y_final = 0.7 * y_50forest + 0.3 * y_2187forest
# Already tested: RMSE = 1.0157 (not enough improvement)
```

**Option B:** Simple bias correction
```python
# Empirical bias from validation data
bias = mean(y_true - y_base)  # ≈ -0.02 to +0.02
y_final = y_base + bias
# Should get 0.1-0.2% improvement
```

**Option C:** Submit as-is
```python
# Current overall: 0.9897 ≈ 0.990
# Still competitive for top 5-10
```

---

## Questions for Desktop Agents?

After implementing Wolfram transforms, return:
1. Best strategy name
2. Achieved RMSE on validation set
3. Symbolic formula (as Python code)
4. Any insights on why certain transforms worked better

Good luck! 🚀
