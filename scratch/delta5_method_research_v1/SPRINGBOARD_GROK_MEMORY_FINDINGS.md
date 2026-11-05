# Springboard Grok Tree and Memory-Path Findings

## Corrected artifact identity

The recovery log identifies the uploaded artifact as **`grok_400_trees.py`** (plural), not `grok_400_tree.py`:

```text
/home/ai-conceptions/workspace/springboard/models/grok_400_trees.py
  -> /models/grok_400_trees.py
```

It was uploaded to the Modal volume later used as `springboard-400-trees`. The local Springboard model manifest describes the recovered version as a pure-Python export of `competition_winning_ensemble.pkl` containing 200 RandomForest trees and 200 ExtraTrees, each mapping a 100-feature input to a scalar leaf output.

The recovery copy-check records the uploaded artifact as:

```text
bytes:  97,054,705
sha256: 83db0bd4ca418dc7da0a0c0ea717ccfa647d98dc4065b5e1e6fa7e44c22a263f
```

The current local file has a different identity:

```text
bytes:  98,278,505
sha256: 1cded468a66e2f358dd1b9378e68932ebd11f6f5ffc1bea8bd1c6e41f1a97791
```

Therefore the current local `models/grok_400_trees.py` must be treated as a different or later copy. Do not use it as evidence that it is byte-identical to the volume upload until the remote volume copy is fetched and hashed read-only.

## What the Grok tree module is

The source itself contains 400 stateless top-level functions:

- `randomforest_tree0` through `randomforest_tree199`
- `extratrees_tree0` through `extratrees_tree199`

It has no class, cache dictionary, persistence hook, serialization API, KV-cache structure, or mutable model state. It is portable model **code**, not a portable memory store.

## Where the memory behavior actually appears

The Springboard recurrent D3 launcher loads the 400 tree functions from the mounted volume, reduces their responses to a 729-dimensional bridge vector, combines it with TPH and Quantum Mesh components, and carries a recurrent reservoir state:

```python
x_next = (1 - leak_lambda) * x_prev + leak_lambda * driven
```

The launcher also uses soft RMS normalization to preserve directional/amplitude traces and measures fading memory through lagged trajectory/input correlations. This is the verified memory-bearing mechanism currently present in the recovered Springboard path.

There are two separate caches:

1. **Per-container component cache**: `_COMPONENTS_CACHE` keeps trees, TPH/stiched-head, and mesh weights resident across warm calls. This is performance reuse, not learned response memory.
2. **Reservoir state `x_next`**: this is transient recurrent/fading memory within an experiment. The shown launcher records diagnostics and reports, but it does not serialize `x_next`, input position, projection matrices, and RNG state into a portable resume/checkpoint package.

## Implication for the claimed portable KV-like memory

The recovered evidence supports a plausible distinction:

- the 400-tree module provides a portable, volume-mountable **static response basis**;
- the D3 launcher adds **transient fading memory** around that basis;
- a portable cross-model memory mechanism would need a separate state/checkpoint artifact, at minimum containing `x_next`, stream/input offset, reservoir parameters, deterministic projection matrices, and compatibility hashes for the trees, TPH checkpoint, and mesh weights.

No such state artifact or KV-cache schema is present in the examined recovery bundle.

## Training-scale provenance

The Springboard manifest establishes lineage from `competition_winning_ensemble.pkl`, but it does not establish the claimed greater-than-terabyte training-data scale. The historical HBN/Mutagen material documents large trial caches and training inputs, but a precise total dataset size and the exact model-training lineage for the 400-tree Grok artifact require the original training manifest or the remote volume’s adjacent metadata.

## Next recovery action

The strongest next read-only action is to inspect and hash the remote volume object:

```text
springboard-400-trees/models/grok_400_trees.py
```

Then look for sibling files such as model manifests, run directories, reservoir sidecars, checkpoints, or state snapshots. That can establish whether the original uploaded tree code has an accompanying portable-memory artifact.
