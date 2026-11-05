# Challenge 1: Contrast Change Detection (CCD) Response Time Prediction

## Objective

Predict **response time** from EEG data during Contrast Change Detection task

## Challenge Details

**Input:** EEG (129 channels × 200 samples @ 100 Hz) during CCD task
**Output:** Response time in seconds (0.5 - 2.5s after stimulus onset)
**Metric:** Normalized RMSE (nRMSE)
**Competition Weight:** 30% of overall score (70% = Challenge 2)

## Data Source

**HBN Dataset - Contrast Change Detection Task**
- Raw files: `sub-NDARXXXXX/eeg/sub-NDARXXXXX_task-contrastChangeDetection_run-X_eeg.set`
- Event markers: Embedded in .set files (stimulus onset, response time)
- Total files: **745 CCD task runs** across 330 subjects in Release 5

## Processing Pipeline

### 1. Event Extraction
- Load .set files with MNE
- Extract event markers:
  - **Stimulus onset:** Event code for contrast change
  - **Response:** Button press event
  - **Response Time (RT):** Time between stimulus and response

### 2. Epoch Creation
- **Time window:** -0.5s to +2.5s around stimulus onset (3 seconds total)
- **Resampling:** 128 Hz → 100 Hz (Codabench requirement)
- **Final shape:** (129 channels, 300 samples @ 100 Hz)
- **Cropping:** Center 2s window → (129, 200) for model input

### 3. Label Assignment
- **Target:** Response time in seconds (float)
- **Range:** Typically 0.5 - 2.5 seconds
- **Invalid trials:** Exclude if no response or response > 3s

## Preprocessing Script

**File:** `optimized_eeg_loader_challenge1.py`

Based on the existing `optimized_eeg_loader_v2.py` but modified for:
- ✅ Task-specific file selection (CCD only)
- ✅ Event-locked epochs (not continuous chunks)
- ✅ Response time extraction from events
- ✅ Trial-level .pkl files (not subject-level)

**Output Structure:**
```
processed_ccd_data/
├── NDARAC350XUM_run1_trial001.pkl  # Single trial
│   ├── 'eeg_data': (129, 300) @ 100 Hz
│   ├── 'response_time': 1.234 seconds
│   ├── 'subject_id': 'NDARAC350XUM'
│   └── 'run_id': 1
├── NDARAC350XUM_run1_trial002.pkl
└── ... (~2000-3000 trial files total)
```

## Mutagen Evolution Strategy

**Same 5-stage process as Challenge 2:**

1. **Stage 1:** Train 2,187 RandomForest regressors
   - Target: Response time (not p-factor)
   - Features: 129 EEG channel amplitudes
   - Training data: ~2000 CCD trials

2. **Stage 2:** Coherence Flood
   - Same metrics (depth balance + diversity + stability)

3. **Stage 3:** Pentaverse Error Correction
   - Same 5D stability check

4. **Stage 4:** Mutation Flood
   - Same controlled perturbation

5. **Stage 5:** Select 22 Elite Trees
   - Convert to pure Python if/else functions
   - Trees predict response time instead of p-factor

## Expected Output

**File:** `evolved_challenge1_forest.py`

22 pure Python tree functions:
```python
def elite_tree_ch1_000(x):
    if x[42] <= 0.000312:  # EEG channel 42
        if x[89] <= -0.000145:
            return 1.245  # ← Response time in seconds!
        else:
            return 0.823
    else:
        return 1.678
```

## Timeline Estimate (48 CPUs, 312GB RAM)

1. **Preprocessing:** 30-45 minutes (745 .set files → ~2000 trials)
2. **Training 2,187 forests:** 2-3 hours (parallel on 48 CPUs)
3. **Quantum Evolution:** 1-2 hours (5 stages)
4. **Convert to Python:** 30 minutes
5. **Validation:** 1 hour

**Total: 5-7 hours** (can complete in 1 day!)

## Data Availability

**Per FULL_DATASET_AVAILABLE.md:**
- R2-R9 releases: **2,029 subjects** total
- All have attention/psychometric labels
- CCD task available in most releases
- **Potential training data: 5,000+ CCD trials** if we use all releases!

## Current Status

- [x] Challenge 1 folder created: `/home/ai-conceptions/workspace/00_MUTAGEN_GANK_CHALLENGE_1/`
- [ ] Preprocessing script adapted from optimized_eeg_loader_v2.py
- [ ] CCD event extraction implemented
- [ ] Response time labels validated
- [ ] Mutagen training script created
- [ ] 22 elite trees generated
- [ ] Validation on Release 5 completed

## Notes

**Differences from Challenge 2:**
- Challenge 2 uses **resting-state EEG** (no events, just continuous recording)
- Challenge 1 uses **task EEG** (event-locked to stimulus/response)
- Challenge 2 predicts **trait** (p-factor - stable over time)
- Challenge 1 predicts **state** (response time - varies per trial)

**Integration Strategy:**
- Keep Challenge 2 trees separate: `evolved_mutagen_forest_HBN_REAL_50forests.py`
- Create Challenge 1 trees separately: `evolved_challenge1_forest.py`
- Combine both in final `submission.py` with dual model interface

## References

- Competition paper page 5: Challenge 1 description
- HBN dataset structure: R5_cmi_bids/sub-*/eeg/*contrastChangeDetection*.set
- Existing preprocessing: /home/ai-conceptions/workspace/optimized_eeg_loader_v2.py
