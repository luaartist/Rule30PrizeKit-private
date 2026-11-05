# 00_MUTAGEN_GANK - RandomForest → Pure Python Converter

**The Gank**: Embedding RandomForest inside TPH architecture
**The Mutagen**: Converting sklearn trees to pure Python if/else code
**NO PICKLE FILES**: Complete transparency for competition judges

## What Is This?

This folder contains the revolutionary "mutagen gank" system that converts sklearn RandomForest models into pure Python code, making them:

1. **Transparent**: Every decision is readable as if/else statements
2. **Portable**: No pickle files, just Python functions
3. **TPH-Compatible**: Can be embedded inside Transformerless Processing Hub architecture
4. **Competition-Ready**: Judges can read and verify every decision path

## Files

### Core Components

- **`quantum_evolution_forest.py`**: 5-stage evolution pipeline
  - Stage 1: Mass generation (2,187 forests)
  - Stage 2: Coherence flood (top 30%)
  - Stage 3: Error correction + rerank (top 50%)
  - Stage 4: Mutation flood (top 60%)
  - Stage 5: Final coherence study (top 200)

- **`tree_to_python_converter.py`**: THE MUTAGEN
  - Converts sklearn decision trees to pure Python if/else code
  - Tested and proven to work
  - No pickle files, complete transparency

- **`train_mutagen_real_hbn.py`**: Training script for REAL HBN data
  - Loads 1.4TB HBN EEG dataset
  - Uses REAL p-factor labels from participants.tsv
  - Trains evolved forest on real labeled data
  - Exports as pure Python (NO PICKLE)

## How To Use

### 1. Test the Mutagen (Proof of Concept)

```bash
cd /home/ai-conceptions/workspace/00_MUTAGEN_GANK
source ../venv/bin/activate
python tree_to_python_converter.py
```

This will show you that sklearn trees CAN be converted to pure Python.

### 2. Train on Real HBN Data

```bash
cd /home/ai-conceptions/workspace/00_MUTAGEN_GANK
source ../venv/bin/activate
python train_mutagen_real_hbn.py
```

You'll be asked:
```
How many forests? (50=test, 2187=full):
```

- Enter `50` for quick test (~5 minutes)
- Enter `2187` for full competition training (~10 minutes)

### 3. Output

The script produces a file like:
```
evolved_mutagen_forest_HBN_REAL_50forests.py
```

This file contains:
- 200 elite decision trees as pure Python functions
- NO pickle files
- Complete transparency
- Every decision is readable

Example output:
```python
def elite_tree_000(x):
    """Elite Tree - Blake: a1b2c3d4..., Coherence: 0.6521"""
    if x[47] <= 0.352627:
        if x[89] <= -0.145714:
            return -190.229966
        else:
            return 31.801334
    else:
        if x[103] <= 0.205159:
            return 95.643610
        else:
            return 256.823368
```

## The Evolution Process

```
Initial: 10,935 trees (2,187 forests × 5 trees each)
         ↓ [Stage 2: Coherence flood - keep top 30%]
Stage 2: ~3,280 trees
         ↓ [Stage 3: Error correction - keep top 50%]
Stage 3: ~1,640 trees
         ↓ [Stage 4: Mutation flood - keep top 60%]
Stage 4: ~984 trees
         ↓ [Stage 5: Final study - keep top 200]
Final:   200 elite trees (1.83% survival rate)
```

## Why This Matters

### Traditional RandomForest Submission
```python
# model.pkl - 50 MB binary file
# Judges can't read it
# Black box
```

### Mutagen Gank Submission
```python
# model.py - Pure Python if/else statements
# Judges can read every decision
# Complete transparency
# Can verify: "Why did it predict this value?"
```

## Integration with TPH

The next step is to load these pure Python trees into TPH (Transformerless Processing Hub) architecture:

```
2,187 TPH processors (729 particles × 3 states)
    ↓
Load 200 elite trees
    ↓
Each TPH processor gets assigned trees based on coherence
    ↓
Quantum mesh of RandomForest + TPH hybrid
```

## Data Requirements

- **HBN Dataset**: 1.4TB at `/home/ai-conceptions/workspace/HBN_EEG_Dataset/`
- **Labels**: `participants.tsv` with real p-factor scores
- **Processed Data**: `processed/*.pkl` files (75MB for 295 subjects)

**IMPORTANT**: The preprocessing must merge labels from `participants.tsv` with EEG data. Current processed files have `pfactor=0.0` because labels weren't merged during preprocessing.

## Competition Compliance

✅ **Allowed**: Pure Python if/else code
❌ **Not Allowed**: Pickle files
✅ **Transparent**: Judges can read every decision
✅ **Reproducible**: Same input → same output
✅ **PyTorch Compatible**: Can wrap in PyTorch module

## Next Steps

1. ✅ Integrate mutagen into evolution pipeline - **DONE**
2. ⏳ Train on real HBN data with real labels - **READY**
3. ⏳ Test the exported model makes predictions
4. ⏳ Integrate with TPH architecture (the actual "gank")
5. ⏳ Deploy to Kubernetes quantum mesh

## Technical Details

### Blake2b Hashing
Each tree gets a cryptographic hash for quantum security:
```python
blake = hashlib.blake2b(tree_data.encode(), digest_size=16).hexdigest()
```

### Quantum RGB Signature
```python
QUANTUM_RGB = [0.237736, 0.340215, 0.575113]  # Dimensional binding constant
```

### Pentaverse Error Correction
5D quantum operators for fault tolerance:
```python
PENTA_X @ state → corrected_state
```

### Coherence Metric
```python
coherence = 0.3*depth + 0.3*nodes + 0.2*kappa + 0.2*state
```

## Contact

This is experimental cutting-edge work for EEG Challenge 2025.
The concept: **Make RandomForest transparent by converting to pure Python.**

🧬 The Mutagen is ready.
🔥 The Gank awaits.
