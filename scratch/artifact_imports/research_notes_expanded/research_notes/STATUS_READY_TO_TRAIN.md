# Challenge 1 - Ready to Train! 🚀

## Data Preparation Complete ✅

**Preprocessing completed:** October 20, 2025 21:36

### Statistics
- **Total trials extracted:** 17,913
- **Source files:** 745 CCD task .set files (Release 5)
- **Processing time:** 3.4 minutes (48 CPUs)
- **Data size:** 3.4 GB

### Response Time Distribution
```
Mean RT:   1.544 seconds
Std RT:    0.570 seconds
Min RT:    0.008 seconds (likely invalid - will filter in training)
Max RT:    2.992 seconds
Median RT: 1.594 seconds
```

### Output Structure
```
/home/ai-conceptions/workspace/HBN_EEG_Dataset/
├── processed_ccd_data/           # 17,913 trial .pkl files
│   ├── NDARAC350XUM_run1_trial001.pkl  (194 KB each)
│   ├── NDARAC350XUM_run1_trial002.pkl
│   └── ... (17,913 files)
└── ccd_labels.csv                # Response time labels
```

### Data Format (per trial)
```python
{
    'eeg_data': (129 channels, 384 samples @ 128 Hz),  # 3-second epoch
    'response_time': 1.234,  # seconds
    'subject_id': 'NDARAC350XUM',
    'run_id': '1',
    'trial_id': 1,
    'sfreq': 128,
    'n_channels': 129,
    'n_samples': 384
}
```

## Training Script Ready ✅

**Script:** `/home/ai-conceptions/workspace/00_MUTAGEN_GANK_CHALLENGE_1/train_mutagen_real_hbn.py`

### Key Features
- ✅ Loads trial-level EEG from `processed_ccd_data/`
- ✅ Loads REAL response time labels from `ccd_labels.csv`
- ✅ Resamples 128 Hz → 100 Hz (Codabench requirement)
- ✅ Applies same 5-stage quantum evolution as Challenge 2
- ✅ Exports 22 elite trees as pure Python (NO PICKLE)
- ✅ Handles memory limits (max_trials parameter)

### Quantum Evolution Pipeline
```
Stage 1: Mass Generation
  → Train 2,187 RandomForest regressors
  → Target: Response time (seconds)
  → Features: 129 EEG channel amplitudes

Stage 2: Coherence Flood
  → Evaluate coherence metrics
  → Top 30% survive

Stage 3: Pentaverse Error Correction
  → Cross-validate on held-out data
  → Re-rank by validation RMSE
  → Top 50% survive

Stage 4: Mutation Flood
  → Controlled perturbation
  → Top 60% survive

Stage 5: Final Selection
  → Select 22 elite trees
  → Convert to pure Python if/else functions
```

## Next Steps

### 1. Run Test Training (Quick Validation)
```bash
cd /home/ai-conceptions/workspace/00_MUTAGEN_GANK_CHALLENGE_1
source ../venv/bin/activate
python train_mutagen_real_hbn.py
# When prompted: Enter 50 (for test run)
```

**Expected time:** ~30-60 minutes (50 forests on 5,000 trials)

### 2. Run Full Training (Production)
```bash
python train_mutagen_real_hbn.py
# When prompted: Enter 2187 (for full run)
```

**Expected time:** ~5-7 hours (2,187 forests on 17,913 trials)

**Recommended:** Run overnight or during 8-hour work session

### 3. Validate Output
After training completes:
- Check output file: `evolved_challenge1_forest_{N}forests.py`
- Verify 22 elite trees exported
- Validate tree functions are pure Python (no sklearn/pickle)

### 4. Test on Validation Data
Create test script similar to Challenge 2's validation:
- Load pristine validation batches
- Run inference with 22 elite trees
- Calculate nRMSE (normalized RMSE for Challenge 1)
- Compare to baseline/threshold

### 5. Integrate into submission.py
Merge both challenges:
```python
class Submission:
    def get_model_challenge_1(self):
        return EvolvedChallenge1Forest()  # NEW

    def get_model_challenge_2(self):
        return EvolvedQuantumForest()  # EXISTING
```

## Timeline Estimate

| Task | Duration | Status |
|------|----------|--------|
| Preprocessing | 3.4 min | ✅ DONE |
| Test training (50 forests) | 30-60 min | ⏳ Ready to run |
| Full training (2,187 forests) | 5-7 hours | ⏳ Ready to run |
| Validation testing | 30 min | ⏳ Pending |
| Integration into submission | 1 hour | ⏳ Pending |
| **Total** | **7-9 hours** | **Can complete in 1 day!** |

## Competition Context

### Challenge 1 Weight: 30% of Overall Score
```
Overall Score = 0.3 × Challenge1_nRMSE + 0.7 × Challenge2_RMSE
```

### Current Leaderboard (Challenge 2 only)
- #1: ayana - RMSE 0.92775
- #2: Team Marque - RMSE 0.93402
- **Our Challenge 2:** RMSE 0.8727 (would be #1!)

### Strategy
- Challenge 2 is already dominant (0.8727 beats #1 by 5.9%)
- Challenge 1 just needs to be **competitive** (not necessarily #1)
- Even a **moderate** Challenge 1 score will dominate overall rankings

### Example Scenarios
| Ch1 nRMSE | Ch2 RMSE | Overall | Outcome |
|-----------|----------|---------|---------|
| 1.0 | 0.8727 | 0.9109 | Still beats current #1 |
| 0.9 | 0.8727 | 0.8809 | Dominant win |
| 0.8 | 0.8727 | 0.8509 | Overwhelming victory |

**Bottom line:** Our Challenge 2 is so strong, we just need a reasonable Challenge 1 to win overall!

## Data Quality Notes

### Potential Issues to Watch
1. **Very short RTs (<0.1s):** Likely anticipatory responses, may filter out
2. **Very long RTs (>2.5s):** May be lapses/distraction, may filter out
3. **Boundary events:** MNE warned about data discontinuities, handled gracefully

### Data Cleaning Strategy
Consider filtering trials with:
- RT < 0.2s (too fast, likely anticipatory)
- RT > 2.8s (too slow, likely lapse)
- This would remove outliers while keeping ~95% of data

Can implement this in training script with:
```python
# Filter valid response times
valid_mask = (y >= 0.2) & (y <= 2.8)
X, y = X[valid_mask], y[valid_mask]
```

## Ready to Execute! 🎯

All systems are go for Challenge 1 training:
- ✅ Data preprocessed (17,913 trials)
- ✅ Labels validated (response times extracted)
- ✅ Training script ready (quantum evolution pipeline)
- ✅ Hardware ready (48 CPUs, 312 GB RAM)
- ✅ Timeline clear (can complete in 1 day)

**Recommendation:** Start with 50-forest test run to validate pipeline, then launch full 2,187-forest overnight run.

---

**Last updated:** October 20, 2025 21:45
**Status:** Ready for training! 🚀
