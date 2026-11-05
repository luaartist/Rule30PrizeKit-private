# Challenge 2: P-Factor Prediction - Raw RestingState Training Plan
**Date:** 2025-10-21
**Status:** 🚧 IN PROGRESS

## Objective
Train neural network on RAW RestingState recordings to predict p-factor (psychopathology)

## Why Raw RestingState Data?
### Previous Attempts Failed
1. **Attempt v1:** Preprocessed pickles (237 samples) → RMSE 1.021 (23% worse than RF)
2. **Attempt v2:** Tried sliding windows, but pickles only had 1 window/subject → RMSE 0.990 (19% worse)

### Raw Data Advantage
- **Recording length:** 6-9 minutes per subject (vs 2 seconds in pickles)
- **Windows per subject:** ~700-1,100 (vs 1)
- **Total training samples:** ~190,000 windows (vs 237)
- **800x more data!**

## Dataset Details
### Source
- **Location:** `/home/ai-conceptions/workspace/HBN_EEG_Dataset/sub-*/eeg/*RestingState*.set`
- **Format:** Raw EEGLAB .set files @ 500 Hz
- **Subjects with p_factor:** 295 from participants.tsv

### Validation Split (Competition Rules)
- **Train:** Releases R1-R11 EXCEPT R5
- **Validation:** Release R5 (held out)
- **Test:** Release R12 (competition secret)

### Windowing Strategy
```python
Window size: 200 samples (2 seconds @ 100 Hz after downsampling)
Stride: 50 samples (0.5 second = 75% overlap)
Per subject: ~700-1,100 windows from 6-9 min recording
```

### Target Variable
- **P-factor:** Subject-level psychopathology score from participants.tsv
- **Important:** Same p_factor for ALL windows from a subject (it's a trait!)
- **Range:** Approximately -2 to +2 (standardized)

## Model Architecture (Planned)
- **Compact design:** ~500K parameters (vs 7.9M in previous failed attempt)
- **Reason:** 237 unique subjects → smaller model prevents overfitting
- **Input:** (batch, 129, 200) - 2 second windows @ 100 Hz
- **Output:** (batch, 1) - p_factor prediction

## Training Configuration (Planned)
```python
batch_size: 64
learning_rate: 0.001
weight_decay: 1e-4
epochs: 100 (with early stopping)
optimizer: AdamW
scheduler: ReduceLROnPlateau
window_stride: 50 samples (75% overlap)
```

## Success Criteria
- **Target:** Beat RandomForest RMSE 0.8298
- **Minimum:** Get below 0.85 (2.4% improvement)
- **Stretch goal:** Get below 0.80 (3.6% improvement)

## Competition Inference
At test time, competition will:
1. Send multiple 2-second windows from a test subject
2. Our model predicts p_factor for each window
3. **Competition averages predictions across windows → final score**

This matches what RandomForest does (predicts per-window, averages per-subject)

## Files Structure
```
0001_CH2_PFACTOR_RAW_RESTINGSTATE/
├── models/
│   ├── weights_challenge_2_best.pt (saved during training)
│   └── training_history_ch2_raw.json
├── logs/
│   └── train_ch2_raw_output.log
├── research_notes/
│   ├── TRAINING_PLAN.md (this file)
│   └── RESULTS.md (to be created after training)
├── data_prep/
│   └── window_generation_stats.json
└── train_ch2_raw_restingstate.py (main training script)
```

## Next Steps
1. ✅ Create folder structure
2. ⏳ Write data loader for raw .set files with sliding windows
3. ⏳ Implement compact neural network architecture
4. ⏳ Run training (estimated 4-6 hours on GPU)
5. ⏳ Evaluate on R5 validation set
6. ⏳ Compare to RandomForest baseline (0.8298)
