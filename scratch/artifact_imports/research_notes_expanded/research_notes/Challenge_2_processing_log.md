ai-conceptions@instance-20251019-024953:~/workspace$  cd /home/ai-conceptions/workspace && source venv/bin/activate && cd 00_MUTAGEN_GANK_CHALLENGE_1 && echo "50" | python train_mutagen_real_hbn.py 
INFO:__main__:
🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 
INFO:__main__:MUTAGEN GANK: RandomForest → Pure Python
INFO:__main__:CHALLENGE 1: Response Time Prediction from CCD Task EEG
INFO:__main__:🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 

INFO:__main__:📂 HBN Dataset: /home/ai-conceptions/workspace/HBN_EEG_Dataset
INFO:__main__:   Challenge 1: CCD task data (17,913 trials)
INFO:__main__:================================================================================
INFO:__main__:LOADING REAL CCD TRIAL DATA WITH RESPONSE TIMES
INFO:__main__:================================================================================
INFO:__main__:📋 Loading labels from: /home/ai-conceptions/workspace/HBN_EEG_Dataset/ccd_labels.csv
INFO:__main__:   ✅ Found 17913 trials with response time labels
INFO:__main__:   📊 Response time range: [0.008s, 2.992s]
INFO:__main__:   📊 Mean RT: 1.544s ± 0.570s
INFO:__main__:
📁 Loading from processed trials: /home/ai-conceptions/workspace/HBN_EEG_Dataset/processed_ccd_data
INFO:__main__:   Loaded 1000 trials with real RT labels...
INFO:__main__:   Loaded 2000 trials with real RT labels...
INFO:__main__:   Loaded 3000 trials with real RT labels...
INFO:__main__:   Loaded 4000 trials with real RT labels...
INFO:__main__:   Loaded 5000 trials with real RT labels...
INFO:__main__:   ✅ Loaded 5000 trials with REAL response time labels
INFO:__main__:
================================================================================
INFO:__main__:REAL CCD TRIAL DATASET LOADED ✅
INFO:__main__:================================================================================
INFO:__main__:Total samples: 1,500,000
INFO:__main__:Channels: 129
INFO:__main__:Trials: 5000
INFO:__main__:REAL response time range: [0.0078s, 2.9922s]
INFO:__main__:REAL response time mean: 1.5493s ± 0.5522s
INFO:__main__:EEG amplitude range: [-3.76e-01, 3.74e-01] V
INFO:__main__:================================================================================
INFO:__main__:
📊 Data splits:
INFO:__main__:   Training: 1,200,000 samples
INFO:__main__:   Validation: 300,000 samples

How many forests? (50=test, 2187=full): INFO:quantum_evolution_forest:Quantum Evolution Forest initialized
INFO:quantum_evolution_forest:  Target forests: 50
INFO:quantum_evolution_forest:  CPU cores: 46
INFO:__main__:
🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 
INFO:__main__:STAGE 1: MASS GENERATION
INFO:__main__:🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 🧬 
INFO:quantum_evolution_forest:
======================================================================
INFO:quantum_evolution_forest:STAGE 1: MASS GENERATION - Training 2,187 forests
INFO:quantum_evolution_forest:======================================================================
INFO:quantum_evolution_forest:
✅ Stage 1 complete in 238.0s
INFO:quantum_evolution_forest:   Total trees: 250
INFO:quantum_evolution_forest:   Avg coherence: 0.7777
INFO:__main__:
⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ ⚡ 
INFO:quantum_evolution_forest:
======================================================================
INFO:quantum_evolution_forest:STAGE 2: COHERENCE FLOOD - Survival of the fittest
INFO:quantum_evolution_forest:======================================================================
INFO:quantum_evolution_forest:  Before: 250 trees, avg coherence 0.7777
INFO:quantum_evolution_forest:  Threshold: 0.7987
INFO:quantum_evolution_forest:  After: 75 trees, avg coherence 0.8052
INFO:quantum_evolution_forest:  Improvement: 3.5%
INFO:__main__:
🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 🔧 
INFO:quantum_evolution_forest:
======================================================================
INFO:quantum_evolution_forest:STAGE 3: ERROR CORRECTION + CROSS-VALIDATION
INFO:quantum_evolution_forest:======================================================================
INFO:quantum_evolution_forest:  Applying pentaverse error correction...
INFO:quantum_evolution_forest:  Cross-validating on validation set...
INFO:quantum_evolution_forest:  Reranking by coherence + CV score...
INFO:quantum_evolution_forest:  Before: 75 trees
INFO:quantum_evolution_forest:  After: 37 trees, avg score 0.8494
INFO:__main__:
🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 🧪 
INFO:quantum_evolution_forest:
======================================================================
INFO:quantum_evolution_forest:STAGE 4: MUTATION FLOOD - Quantum evolution
INFO:quantum_evolution_forest:======================================================================
INFO:quantum_evolution_forest:  Introducing quantum mutations...
INFO:quantum_evolution_forest:  Before: 37 trees
INFO:quantum_evolution_forest:  After: 22 trees
INFO:quantum_evolution_forest:  Avg mutations: 2.0
INFO:__main__:
🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 🏆 
INFO:quantum_evolution_forest:
======================================================================
INFO:quantum_evolution_forest:STAGE 5: FINAL COHERENCE STUDY - Top of the crop
INFO:quantum_evolution_forest:======================================================================
INFO:quantum_evolution_forest:  Performing deep coherence analysis...
INFO:quantum_evolution_forest:  Initial candidates: 250
INFO:quantum_evolution_forest:  Final selection: 22
INFO:quantum_evolution_forest:  Avg coherence: 0.9127
INFO:quantum_evolution_forest:  Avg generations: 4.0
INFO:quantum_evolution_forest:  Avg survival stages: 4.0
INFO:__main__:
💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 
INFO:__main__:THE GANK: Exporting to Pure Python
INFO:__main__:💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 💾 
INFO:quantum_evolution_forest:
======================================================================
INFO:quantum_evolution_forest:EXPORTING EVOLVED FOREST - Pure Python (NO PICKLE)
INFO:quantum_evolution_forest:======================================================================
INFO:quantum_evolution_forest:  Converting 22 trees to Python...
INFO:quantum_evolution_forest:    Converted 20/22 trees...
INFO:quantum_evolution_forest:
✅ Converted 22 trees to pure Python!
INFO:quantum_evolution_forest:📄 Output: /home/ai-conceptions/workspace/00_MUTAGEN_GANK_CHALLENGE_1/evolved_challenge1_forest_50forests.py
INFO:quantum_evolution_forest:📏 File size: 19.42 KB
INFO:quantum_evolution_forest:📊 Lines of code: 238
INFO:quantum_evolution_forest:🔥 THE GANK IS COMPLETE - RandomForest → Pure Python!
INFO:__main__:
================================================================================
INFO:__main__:MUTAGEN GANK TRAINING COMPLETE! 🔥
INFO:__main__:================================================================================
INFO:__main__:Total runtime: 255.7s (4.3 minutes)
INFO:__main__:Training data: REAL CCD task EEG with REAL response time labels
INFO:__main__:Trials used: 5000
INFO:__main__:Initial forests: 50
INFO:__main__:Initial trees: ~250
INFO:__main__:Final elite: 22
INFO:__main__:Survival rate: 8.80%
INFO:__main__:
📈 Coherence evolution:
INFO:__main__:   Initial: 0.7777
INFO:__main__:   Final: 0.9127
INFO:__main__:   Improvement: +17.4%
INFO:__main__:
📄 Output: /home/ai-conceptions/workspace/00_MUTAGEN_GANK_CHALLENGE_1/evolved_challenge1_forest_50forests.py
INFO:__main__:   File size: 19.42 KB
INFO:__main__:   Format: Pure Python (NO PICKLE)
INFO:__main__:   Transparency: 100% readable by humans and judges
INFO:__main__:
✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ ✅ 
INFO:__main__:RandomForest → Pure Python COMPLETE!
INFO:__main__:Challenge 1 elite trees ready for submission integration!
INFO:__main__:================================================================================
(venv) ai-conceptions@instance-20251019-024953:~/workspace/00_MUTAGEN_GANK_CHALLENGE_1$ 