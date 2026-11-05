## Part A — GPU Rule 30

### 1. Best algorithmic structure

For a row represented as packed 64-bit words, Rule 30 is

\[
r_{\text{next}} = \operatorname{left}(r)\oplus\left(r\lor\operatorname{right}(r)\right),
\]

where `left` and `right` are **bit-neighbor shifts**, including carries between adjacent `uint64` words.

A naïve GPU implementation launches one kernel per generation and alternates two global-memory arrays. That performs only a few bitwise operations but incurs a kernel launch and global-memory traffic every step.

Use **temporal blocking**:

1. Divide the spatial row into tiles assigned to thread blocks.
2. Load each tile plus a halo into shared memory.
3. Compute \(T\) generations entirely in shared memory.
4. Store only the final tile.
5. Exchange halos between blocks by either:
   - loading a halo wide enough for all \(T\) steps, or
   - using overlapping tiles and discarding the boundary region.

For a one-dimensional cellular automaton, a tile of \(W\) bits requires \(T\) extra bits on each side. In packed form, load approximately

\[
\left\lceil\frac{W+2T}{64}\right\rceil
\]

words. The interior after \(T\) generations has width \(W\). This is the important optimization: global traffic is amortized across \(T\) generations.

A practical implementation uses:

- One CUDA thread per `uint64_t` word.
- Two or three shared-memory arrays for ping-pong generations.
- Explicit carry propagation for shifts across word boundaries.
- A boundary mask or extra zero words around the initial cell.
- Tile overlap of \(T\) words or bits, depending on the representation.

The center column is just one bit from the final row, so storing every generation is unnecessary. If the objective is only the center column, store one output bit per step, preferably packed into 32- or 64-bit output words.

### 2. Important limitation: the light cone is not parallel in time

A single Rule 30 trajectory has a strong sequential dependency across generations. GPU parallelism exists primarily across **space**, not across time. For one center-column run, each generation expands the active region by only two cells, so the amount of useful parallel work grows and then shrinks as the triangular light cone is traversed.

Consequently:

- A GPU can accelerate the row updates substantially.
- It cannot turn \(10^9\) sequential generations into a fully independent batch.
- Temporal blocking reduces memory traffic and launch overhead, but not the fundamental \(O(N^2/64)\) bit-operation count for a single trajectory.
- Many GPUs help only by dividing spatial tiles or by running many independent Rule 30 seeds. They do not eliminate the time dependency between generations.

For a single center column, a highly optimized CPU implementation using AVX2/AVX-512, multiple cores, or a custom C/C++ big-bitset kernel may compete surprisingly well. Python big integers are convenient but do not exploit the full machine parallelism.

### 3. Rough throughput and wall-time estimates

The operation is not naturally comparable to floating-point TFLOPS. Each packed word update needs roughly:

- two neighboring-word shifts with carry handling,
- one OR,
- one XOR,
- several loads/stores or shared-memory accesses.

The A100 has approximately 1.6–2.0 TB/s of HBM bandwidth, depending on model, while H100 variants reach roughly 2–3.35 TB/s.[1][2][3] But temporal blocking makes the kernel mostly **integer bitwise and shared-memory throughput limited**, not HBM-bandwidth limited.

A reasonable first implementation might sustain approximately:

- **One kernel launch per generation:** poor utilization; potentially tens of millions to a few hundred million packed-word updates per second.
- **Temporal blocking with 32–256 generations per launch:** roughly \(10^9\) to \(10^{10}\) packed-word updates per second on a well-tuned data-center GPU, depending heavily on tile size, occupancy, output handling, and how much of the triangle is active.
- **Highly optimized custom CUDA:** possibly better, but benchmark rather than infer from peak GPU specifications.

For a light cone containing \(N\) generations, the total number of 64-bit word updates is approximately

\[
\sum_{t=1}^{N}\frac{2t+1}{64}
\approx \frac{N^2}{64}.
\]

That gives:

| Generations | Packed-word updates | At \(10^9\) word-updates/s | At \(10^{10}\) word-updates/s |
|---:|---:|---:|---:|
| \(10^6\) | \(1.56\times10^{10}\) | 15.6 s | 1.6 s |
| \(10^8\) | \(1.56\times10^{14}\) | 43.4 h | 4.3 h |
| \(10^9\) | \(1.56\times10^{16}\) | 180.6 days | 18.0 days |

These are intentionally broad engineering estimates, not guaranteed benchmark results. The \(10^9\)-step case is still enormous for **one trajectory**. Even a 100-GPU run would theoretically reduce 18 days to about 4.3 hours only if the work could be partitioned with near-perfect parallelism. A single trajectory cannot generally be partitioned into independent temporal chunks without checkpointing and recomputing boundary state.

The more realistic scaling options are:

- Run many independent seeds or parameter variants across GPUs.
- Use a distributed spatial decomposition with halo exchanges.
- Develop a custom FPGA/ASIC or specialized bit-serial design.
- Verify whether the desired output can be obtained through a mathematical shortcut rather than full simulation.

For a target of \(10^9\) center-column bits, benchmark a small implementation first. Extrapolating from the CPU result—32 seconds for \(10^5\) steps—gives roughly 3.7 days for \(10^9\) steps if the quadratic scaling remains unchanged. A GPU may improve the constant substantially, but not necessarily by the orders of magnitude required for minutes or seconds.

### 4. Minimal CUDA-style kernel sketch

This sketch shows one generation over packed words. It omits production details such as tile halos, bounds handling, and temporal blocking.

```cuda
#include <stdint.h>

__device__ __forceinline__
uint64_t shift_left_with_carry(const uint64_t* x, int i, int n)
{
    uint64_t a = (i > 0)     ? x[i - 1] : 0;
    uint64_t b = (i < n - 1) ? x[i]     : 0;
    return (b << 1) | (a >> 63);
}

__device__ __forceinline__
uint64_t shift_right_with_carry(const uint64_t* x, int i, int n)
{
    uint64_t a = (i < n - 1) ? x[i + 1] : 0;
    uint64_t b = (i > 0)     ? x[i]     : 0;
    return (b >> 1) | (a << 63);
}

__global__
void rule30_step(const uint64_t* __restrict__ in,
                 uint64_t* __restrict__ out,
                 int nwords)
{
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= nwords) return;

    uint64_t left   = shift_left_with_carry(in, i, nwords);
    uint64_t center = in[i];
    uint64_t right  = shift_right_with_carry(in, i, nwords);

    out[i] = left ^ (center | right);
}
```

For temporal blocking, load a tile into shared memory, perform a loop of \(T\) updates, and write only the valid interior:

```cuda
// Sketch only: real code needs dynamic shared-memory sizing,
// word-level halo exchange, and careful boundary masking.
extern "C" __global__
void rule30_temporal(const uint64_t* __restrict__ in,
                     uint64_t* __restrict__ out,
                     int nwords, int steps)
{
    extern __shared__ uint64_t smem[];

    int g = blockIdx.x * blockDim.x + threadIdx.x;
    int l = threadIdx.x;

    smem[l] = (g < nwords) ? in[g] : 0;
    __syncthreads();

    // For correctness, smem must include enough left/right halo
    // for every step, not merely one neighboring word.
    for (int t = 0; t < steps; ++t) {
        uint64_t x = smem[l];
        uint64_t a = (l > 0) ? smem[l - 1] : 0;
        uint64_t b = (l + 1 < blockDim.x) ? smem[l + 1] : 0;

        uint64_t left  = (x << 1) | (a >> 63);
        uint64_t right = (x >> 1) | (b << 63);

        // Requires ping-pong shared arrays in real code.
        __syncthreads();
        // next[l] = left ^ (x | right);
        __syncthreads();
    }

    if (g < nwords)
        out[g] = smem[l];
}
```

Do not use the second sketch unchanged: the shared-memory boundary must be widened by the temporal radius, and each generation needs separate ping-pong storage unless the update is carefully staged.

### 5. Wolfram’s one-billion-bit computation

The one-billion-bit Rule 30 center-column result is associated with Stephen Wolfram’s long-running Rule 30 investigations, but publicly available descriptions do not provide enough reproducible implementation detail to assert the exact machine, memory layout, kernel, or complete algorithm used for that computation. Treat claims about the original hardware or exact optimization as unverified unless accompanied by a primary technical publication or Wolfram Research source.

### 6. Modal cost planning

Modal pricing is deployment-specific and changes over time, so obtain the current hourly rate from the selected Modal GPU configuration. Budget using:

\[
\text{cost} =
\text{GPU-hours}\times\text{current hourly price}.
\]

For an experiment, use a short A100/H100 benchmark job, measure completed generations per second, then extrapolate. H100 generally offers substantially higher memory bandwidth than A100, but Rule 30 may not scale proportionally because the dominant work is integer bit manipulation and synchronization rather than dense tensor arithmetic.[1][2][3]

---

## Part B — GPU-trained trees exported as exact code

### 1. Library choices

| Library | GPU training | Individual tree access | Export suitability |
|---|---:|---:|---|
| RAPIDS cuML Random Forest | Yes | Usually through cuML model conversion or Treelite integration | Good, but verify version-specific conversion APIs |
| XGBoost | Yes, `device="cuda"` in current releases | Strong: `trees_to_dataframe()`, JSON/UBJSON model dump | Very good |
| LightGBM | GPU support | Tree dump through model text/JSON APIs | Good, with threshold-format caveats |
| CatBoost | GPU support | JSON/model export with split and leaf information | Good, especially for categorical features |
| Treelite | Inference/compiler, not primary trainer | Consumes supported model formats | Excellent for deployment, not training |

For XGBoost, the most practical route is:

```python
import xgboost as xgb

model = xgb.XGBClassifier(
    tree_method="hist",
    device="cuda",
    max_depth=8,
    random_state=0,
)

model.fit(X, y)

booster = model.get_booster()
df = booster.trees_to_dataframe()
booster.dump_model("model.json", dump_format="json")
```

The dataframe exposes tree IDs, node IDs, split features, thresholds, child nodes, and leaf values. JSON is preferable for a canonical exporter because it preserves explicit node structure better than a text dump.

For cuML, APIs and conversion behavior have varied across RAPIDS releases. A typical pattern is:

```python
from cuml.ensemble import RandomForestClassifier

rf = RandomForestClassifier(
    n_estimators=100,
    max_depth=8,
    random_state=0,
)
rf.fit(X, y)

# Depending on RAPIDS version:
sk_rf = rf.as_sklearn()
```

Some versions expose conversion to a scikit-learn-compatible object; others rely on Treelite or internal model serialization. Pin the RAPIDS version and test the exact output structure in CI rather than assuming that a method exists across releases.

Treelite can compile supported tree models into C/C++ inference code, but it should not be treated as a universal lossless interchange format without testing. Preserve the original model dump and compare predictions before and after conversion.

### 2. Exporting sklearn trees

A scikit-learn forest exposes individual estimators:

```python
forest = model  # sklearn RandomForestClassifier or Regressor

for tree_id, est in enumerate(forest.estimators_):
    t = est.tree_

    for node in range(t.node_count):
        feature = int(t.feature[node])
        threshold = float(t.threshold[node])
        left = int(t.children_left[node])
        right = int(t.children_right[node])

        if left == -1 and right == -1:
            # Classification: t.value[node] contains class counts/proportions.
            # Regression: t.value[node] contains the leaf prediction.
            leaf_value = t.value[node].copy()
```

A generated Python function can look like:

```python
def tree_0(x):
    if x[3] <= 0.5:
        if x[1] <= 0.5:
            return 0
        else:
            return 1
    else:
        return 1
```

For C:

```c
static inline int tree_0(const uint8_t *x) {
    if (x[3] <= 0.5) {
        if (x[1] <= 0.5) return 0;
        return 1;
    }
    return 1;
}
```

For Boolean inputs, avoid unnecessary floating-point comparisons entirely. Canonicalize each split to a Boolean predicate such as:

```python
if x[3] == 0:
    ...
else:
    ...
```

or, if the original semantics are specifically preserved:

```python
if x[3] <= 0.5:
    ...
```

The second form is only safe if the checker guarantees that `x[3]` is exactly 0 or 1.

### 3. Floating-point threshold pitfalls

Scikit-learn tree thresholds are commonly stored as `float32`. They may be chosen as midpoints between sorted feature values. Serializing them through decimal text and reparsing them can change the represented binary value.

For exact export:

- Extract the stored threshold directly.
- Preserve its IEEE-754 bit pattern.
- Serialize with a lossless representation, such as hexadecimal float or the raw 32-bit integer.
- Do not recompute thresholds from training data.
- Do not silently convert `float32` thresholds to newly rounded `float64` values.
- Test every training and adversarial input against both the original and generated implementations.

Example:

```python
import struct

def f32_bits(v):
    return struct.unpack("<I", struct.pack("<f", float(v)))[0]

def bits_to_f32_hex(v):
    return f"0x{f32_bits(v):08x}"
```

For Boolean features, the best canonical representation is usually:

1. Validate every input is in `{0, 1}`.
2. Replace thresholds with a logical split:
   - threshold `< 0.5` means true branch for 0 versus 1 according to the original inequality;
   - threshold `>= 0.5` similarly maps to a Boolean test.
3. Verify equivalence exhaustively over all Boolean assignments.

Do not perform this simplification unless the original prediction semantics have been exhaustively checked.

### 4. Canonical representation and hashing

Use a canonical intermediate representation rather than hashing generated source text. A node record should include:

```json
{
  "feature": 3,
  "threshold_f32_bits": "0x3f000000",
  "left": 4,
  "right": 7,
  "leaf_value": null
}
```

For leaves:

```json
{
  "feature": -1,
  "threshold_f32_bits": null,
  "left": -1,
  "right": -1,
  "leaf_class": 1
}
```

Canonicalization rules should specify:

- Tree order.
- Node order.
- Feature IDs.
- Child indices.
- Threshold bit patterns.
- Leaf labels or exact rational values.
- Class ordering.
- Missing-value behavior.
- Endianness.
- JSON key ordering.
- UTF-8 encoding.
- No insignificant whitespace.

Then hash the canonical byte string:

```python
import hashlib
import json

payload = json.dumps(
    forest_ir,
    sort_keys=True,
    separators=(",", ":"),
    ensure_ascii=False,
).encode("utf-8")

digest = hashlib.sha256(payload).hexdigest()
```

For exact Boolean certificates, prefer integer or rational leaf labels and explicit class IDs over floating-point probabilities.

### 5. Safe model formats

Never unpickle an untrusted sklearn, cuML, or arbitrary Python model file. Pickle can execute attacker-controlled code during loading.

Safer deployment choices include:

- A restricted JSON schema validated before use.
- A custom binary format with fixed-width fields.
- XGBoost JSON or UBJSON, followed by independent validation.
- Treelite-generated C/C++, after inspecting and testing the generated model.
- A signed canonical IR containing the model hash.

The independent checker should:

- Parse only the safe format.
- Validate all node indices and acyclicity.
- Check that leaves contain valid labels.
- Reject NaNs, infinities, unexpected features, and unsupported missing-value rules.
- Evaluate both the source model and generated code on exhaustive Boolean inputs where feasible.
- Compare the canonical hash against the expected artifact.

### 6. Greedy GPU trees versus exact Boolean solvers

For ordinary predictive modeling, GPU tree learners are useful: they rapidly optimize approximate impurity or loss objectives over large datasets.

For your stated problem—case-split certificates over Boolean inputs with exact leaf labels—a greedy forest is not automatically the right optimizer. It generally does not minimize certificate size, prove minimality, or guarantee exact coverage and consistency.

Consider:

- **SAT/MaxSAT:** PySAT, CaDiCaL, Kissat, CryptoMiniSat, OR-Tools CP-SAT.
- **BDD packages:** CUDD, Sylvan, dd.
- **Exact decision-tree methods:** DL8.5, DL8.5-style optimal classification-tree solvers, optimal sparse decision-tree formulations.
- **MILP/CP formulations:** useful when depth, number of leaves, feature reuse, and misclassification constraints must be explicit.
- **GPU learners:** XGBoost, cuML, LightGBM, and CatBoost for fast heuristic candidate generation.

A strong hybrid workflow is:

1. Use GPU boosting or random forests to generate candidate predicates and a good initial tree.
2. Convert the candidate into a Boolean formula or decision-tree IR.
3. Use SAT/MaxSAT or an exact tree solver to check consistency, coverage, and optional minimality.
4. Export only the independently verified canonical tree.
5. Exhaustively test all \(2^d\) Boolean assignments when \(d\) is small enough.

For exact certificates, the GPU learner is best viewed as a **candidate generator**, not the proof system. Also note that library defaults, model serialization, and device algorithms can change across versions; pin exact versions, CUDA versions, seeds, feature ordering, and training data ordering in the artifact metadata.

Citations:
[1] https://developer.nvidia.com/blog/nvidia-hopper-architecture-in-depth/
[2] https://www.nvidia.com/content/dam/en-zz/Solutions/Data-Center/a100/pdf/nvidia-a100-datasheet.pdf
[3] https://www.nvidia.com/content/dam/en-zz/Solutions/Data-Center/a100/pdf/nvidia-a100-datasheet-nvidia-us-2188504-web.pdf.
[4] https://www.nvidia.com/en-us/data-center/a100/
[5] https://www.nvidia.com/en-us/data-center/h100/
[6] https://www.nvidia.com/content/dam/en-zz/Solutions/Data-Center/a100/pdf/a100-80gb-datasheet-update-nvidia-us-1521051-r2-web.pdf
[7] https://www.techpowerup.com/gpu-specs/docs/nvidia-gh100-architecture.pdf
[8] https://www.nvidia.com/content/dam/en-zz/Solutions/Data-Center/a100/pdf/nvidia-a100-datasheet-us-nvidia-1758950-r4-web.pdf?_hsenc=p2ANqtz-9BGGDQbD8um_O5akNQuLJXMerd3WjABLg9udzUqdUGHXa-vanFbWOqVdzu-K6oPz21MAYLopwQSxavpyM68AbSW8cYug
[9] https://docs.nvidia.com/cuda/archive/13.1.1/pdf/Hopper_Tuning_Guide.pdf
[10] https://images.nvidia.com/aem-dam/en-zz/Solutions/data-center/nvidia-ampere-architecture-whitepaper.pdf
