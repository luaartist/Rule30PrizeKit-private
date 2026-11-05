# Research & Implementation Guide: $\Delta \in \{9, 10, 11\}$ Kernel-Verified Lean 4 Slice Certificate Checkers & Modal Execution Handoff

## 1. Executive Summary

This document records the architecture, kernel-reduction analysis, top-down state-sharing implementation (`checkCertTreeTopDown11`), and Modal / WSL Comparator execution instructions for the standalone Lean 4 Branch A slice certificate checkers:

- [`Rule30Delta9SliceCertificateChecker.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/Rule30Delta9SliceCertificateChecker.lean) — **VERIFIED** (`EXIT=0`, `65.1s` local / Modal `.olean` cached, `0 sorryAx`, `0 native_decide`, axioms: `[propext, Classical.choice, Quot.sound]`)
- [`Rule30Delta10SliceCertificateChecker.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/Rule30Delta10SliceCertificateChecker.lean) — **VERIFIED** (`EXIT=0`, `51.3s` local / Modal `.olean` cached, `0 sorryAx`, `0 native_decide`, axioms: `[propext, Classical.choice, Quot.sound]`)
- [`Rule30Delta11SliceCertificateChecker.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/Rule30Delta11SliceCertificateChecker.lean) — **VERIFIED** (`EXIT=0`, `204.4s` local / **`171.5s` on Modal** (`5808.2 MB` peak RSS, `.olean` cached at `/work/build/Rule30Delta11SliceCertificateChecker.olean`), `0 sorryAx`, `0 native_decide`, axioms: `[propext, Classical.choice, Quot.sound]`, Top-Down State-Sharing Architecture `checkCertTreeTopDown11Fast`)

All three files are generated deterministically by [`generate_delta9_10_11_ports.py`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/delta9_10_11_lean_ports_20261101_v1/generate_delta9_10_11_ports.py) from the Wolfram BFS row outlines in:
- [`delta9_bfs_rows.csv`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/parallel_modal_verification_20261028_v1/outlines/delta9_bfs_rows.csv) (`499` nodes across `3` Golden-Mean branches `1000`, `1001`, `1010`; `64` roots/branch)
- [`delta10_bfs_rows.csv`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/parallel_modal_verification_20261028_v1/outlines/delta10_bfs_rows.csv) (`421` nodes across `5` Golden-Mean branches `10000`..`10101`; `32` roots/branch)
- [`delta11_bfs_rows.csv`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/parallel_modal_verification_20261028_v1/outlines/delta11_bfs_rows.csv) (`1,367` nodes across `5` Golden-Mean branches `10000`..`10101`; `64` roots/branch)

---

## 2. Kernel WHNF Reduction Analysis: Why $\Delta = 11$ Requires Top-Down State Sharing

### 2.1 Period Growth Across $\Delta = 9, 10, 11$

| Slice $\Delta$ | Initial Carrier Prefix Length | Active GM Branches | Root Modulus | Total Tree Nodes | Terminal Leaves | Max Stage $s_{\max}$ | Max Certified Period $p_{\max}$ | Leaf Period Sum $\sum_{\text{leaves}} p$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $\Delta = 9$ | $4$ (`u1..u4`) | $3$ (`1000, 1001, 1010`) | $64$ | $499$ | $281$ | $11$ | $65,536$ | $1,283,136$ |
| $\Delta = 10$ | $5$ (`u1..u5`) | $5$ (`10000..10101`) | $32$ | $421$ | $239$ | $8$ | $4,096$ | $174,912$ |
| $\Delta = 11$ | $5$ (`u1..u5`) | $5$ (`10000..10101`) | $64$ | $1,367$ | $806$ | $13$ | $524,288$ | $8,274,688$ |

### 2.2 Two Bottlenecks in Naive Leaf-by-Leaf Checking for $\Delta = 11$

1. **Ancestor Re-Stepping Across 806 Leaves**:
   - In the leaf-by-leaf evaluator (`checkCertTree` + `runStagesToLeaf11`), each of the $806$ terminal leaves independently recomputes `initD11Full` and steps `stepPeriodicCol` from Stage $0$ to Stage $s_{\text{leaf}}$.
   - In `delta11TreeFFF16` (branch `10000`, root $16 \bmod 64$), $50$ tree nodes reach Stage $13$ ($p = 524,288$), causing the same intermediate `PTree` states of size $2^{16}..2^{18}$ to be recomputed dozens of times.
2. **Lazy Thunk Duplication vs. Full-Tree Normalization (`normPTree`)**:
   - When `negPTree (.node l r)` is defined lazily as `.node (negPTree l) (negPTree r)`, `stepPeriodicCol` duplicates unreduced `negPTree` thunks inside `PTree.node per1 per1` at every period-doubling stage, leading to $2^s$ thunk blowup in Lean 4's call-by-name kernel reducer.
   - Conversely, calling a full recursive `normPTree` inside `withPair` on both `p0` and `p1` twice per stage adds $4$ full tree traversals per stage and destroys DAG pointer sharing of `PTree.node per1 per1`.

### 2.3 The Solution: Strict `negPTreeFast` + Top-Down Tree Evaluator (`checkCertTreeTopDown11Fast`) + Symbolic Projection Isolation (`mk_validStageState11`)

1. **Strict Single-Pass `negPTreeFast` & `stepPeriodicColFast`**:
   - Instead of calling `normPTree` on already-normalized trees, `negPTreeFast` forces its two recursive children via `withPTreeHead` (which pattern-matches only the top constructor `.leaf false | .leaf true | .node l r`) before constructing `.node l' r'`.
   - `stepPeriodicColFast` uses `withList`, `withBool`, `withNat`, and `withPTreeHead` so that every `ColPairState` tuple `(p, trans0, per0, trans1, per1)` has WHNF components at every stage while preserving DAG sharing of `PTree.node per1 per1`.
2. **Exact Invariant of Internal Nodes in `delta11_bfs_rows.csv`**:
   - Across all $561$ internal (`survives`) nodes $(s, M, r)$ in `delta11_bfs_rows.csv`, the divisibility condition $(2M) \bmod p_{\text{even}} = 0$ and depth bound $\delta_{\text{even}} \le 2 r_{\text{eff}} + 11 + s$ (where $r_{\text{eff}} = r + M$ if $r < 2$ else $r$) hold **at the parent modulus $M$ before splitting $M \to 2M$ or $4M$**.
   - Consequently, at every `.step1`, `.split2`, and `.split4` node, `advanceStageStatePair11LiftFast s M r st` computes the next stage state `st'` **once** at $(s, M, r)$ and passes that shared `st'` directly to all child subtrees (`c`, `c0/c1`, or `c0..c3`).
3. **Symbolic Projection Isolation (`mk_validStageState11` & `stepPair_preserves_valid'`)**:
   - In `ValidStageState11 u s st`, the field `pair` has type `ValidPeriodicPair u (10 + 2 * s) st.1`. When constructing `ValidStageState11 (relCarrier a n) 0 (initD11Full (relCarrier a n 3) (relCarrier a n 4) (relCarrier a n 5))` via `⟨initD11Pair_valid ..., rfl⟩`, Lean 4's kernel projection reducer (`reduce_proj` inside `whnf_core`'s `while (true)` loop) reduces `(initD11Pair b3 b4 b5, b5).1` to `initD11Pair b3 b4 b5` and then immediately calls `whnf(initD11Pair b3 b4 b5)` on **symbolic** arguments `(relCarrier a n 3..5)`—unfolding 9 nested stages of `stepPeriodicCol` ($5^9 = 1,953,125$ symbolic terms)!
   - By introducing `mk_validStageState11 (u : Nat → Bool) (s : Nat) (pair : ColPairState) (b5 : Bool)` where `pair` is an abstract free variable (`fvar`), `whnf((pair, b5).1)` reduces `(pair, b5).1` to the `fvar` `pair` and halts in 1 nanosecond. Likewise, making `{s : ColPairState}` implicit in `stepPair_preserves_valid'` prevents structure eta-expansion of `?s : Prod ...` during elaboration. This reduced the entire symbolic soundness proof checking time from $> 60\text{s}$ to **$0.8\text{s}$**.
4. **40-Way Parallel Octet Decomposition (`checkOctetTopDown11Fast`)**:
   - Each 64-root branch (`FFF`, `FFT`, `FTF`, `TFF`, `TFT`) is partitioned into 8 top-level `theorem` declarations (`delta11_forest{tag}_oct{0..7}_sem_valid`, 8 roots per theorem). Because Lean 4 checks top-level `theorem` proof tasks in parallel across CPU worker threads, the heaviest trees (`FFF16` in `oct2`, `FFF35` in `oct4`, `FTF18` in `oct2`, `FTF50` in `oct6`, `TFF58/59` in `oct7`) are verified concurrently rather than sequentially.
5. **Measured Kernel Benchmark (`bench_fff16.lean` & `test_topdown_sound.lean`)**:
   - Symbolic soundness foundation (`checkCertTreeTopDown11_sound`, `checkCertTreeTopDown11Fast_eq`, `reusable_slice_certificate_topdown11_sound_mod64`): **7.22s** (`RC = 0`).
   - Single heaviest tree in $\Delta = 11$ (`delta11TreeFFF16`, $50$ nodes up to Stage $13$, $p = 524,288$): **105.79s** (`RC = 0`).
   -Across all $320$ trees ($5 \times 64$) in $\Delta = 11$, total work is $\sum p_{\text{survives}} + \sum p_{\text{gm}} = 3,576,576 + 1,366,784 = 4,943,360$ period-units ($\approx 110\text{s}$ wall-clock time when the 40 octet theorems are checked in parallel by Lean 4).

### 2.4 Breakdown of Work by Branch in $\Delta = 11$

| Branch Prefix | Tag | Boolean Args `(b3 b4 b5)` | Total Nodes | $\sum_{\text{survives}} p$ | $\sum_{\text{GM}} p$ | Heaviest Root Tree | Est. Single-Thread Time |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `10000` | `FFF` | `false false false` | $379$ | $1,782,784$ | $614,144$ | `root=16` ($105.7\text{s}$) | $116\text{s}$ |
| `10001` | `FFT` | `false false true` | $158$ | $20,096$ | $8,320$ | `root=46` ($0.4\text{s}$) | $1.4\text{s}$ |
| `10010` | `FTF` | `false true false` | $259$ | $740,608$ | $380,416$ | `root=18` ($22.8\text{s}$), `root=50` ($19.2\text{s}$) | $54\text{s}$ |
| `10100` | `TFF` | `true false false` | $402$ | $989,184$ | $346,880$ | `root=58` ($18.2\text{s}$), `root=59` ($12.9\text{s}$) | $65\text{s}$ |
| `10101` | `TFT` | `true false true` | $169$ | $43,904$ | $17,024$ | `root=15` ($1.2\text{s}$) | $3.0\text{s}$ |

---

## 3. How Another Agent Can Regenerate & Run on Modal or Locally

### 3.1 Regenerate the Lean 4 Files from the CSV Outlines

```powershell
python "C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\delta9_10_11_lean_ports_20261101_v1\generate_delta9_10_11_ports.py"
Copy-Item "C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\delta9_10_11_lean_ports_20261101_v1\Rule30Delta*SliceCertificateChecker.lean" "C:\Users\walla\source\repos\Rule30PrizeKit-private\" -Force
```

### 3.2 Run Kernel Verification & Build `.olean` on Modal (`modal_lean_check.py`)

The Modal app [`modal_lean_check.py`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/delta7_lean_port_handoff_20261028_v1/modal_lean_check.py) mounts the persistent Modal volume `rule30-lean-work` (with `leanprover/lean4:v4.35.0` pre-bootstrapped) and automatically syncs the local `.lean` source file (`[local-sync]`) into `/work/<name>` before running `lean -o /work/build/<module>.olean`:

```powershell
# Optional explicit volume sync (also performed automatically by modal_lean_check.py [local-sync])
modal volume put rule30-lean-work "C:\Users\walla\source\repos\Rule30PrizeKit-private\Rule30Delta11SliceCertificateChecker.lean" /Rule30Delta11SliceCertificateChecker.lean --force

# Verify and build Delta = 9 on Modal
$env:PYTHONUTF8="1"; modal run "C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\delta7_lean_port_handoff_20261028_v1\modal_lean_check.py" --build --name Rule30Delta9SliceCertificateChecker.lean

# Verify and build Delta = 10 on Modal
$env:PYTHONUTF8="1"; modal run "C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\delta7_lean_port_handoff_20261028_v1\modal_lean_check.py" --build --name Rule30Delta10SliceCertificateChecker.lean

# Verify and build Delta = 11 on Modal
$env:PYTHONUTF8="1"; modal run "C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\delta7_lean_port_handoff_20261028_v1\modal_lean_check.py" --build --name Rule30Delta11SliceCertificateChecker.lean
```

### 3.3 Run Full Dual-Profile Stack on Modal (`modal_fullstack_lean_platform.py`)

To verify against both Profile A (`wolfram-supplied`) and Profile B (`fullstack-mathlib-torchlean-physlean`):

```powershell
$env:PYTHONUTF8="1"; modal run "C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\comparator_lane_b_20261028_v1\modal_fullstack_lean_platform.py" --profile wolfram-supplied --mode build
```

### 3.4 Run Local `lean.exe` or WSL `comparator`

```powershell
# Direct local Lean 4 kernel verification
C:\Users\walla\.elan\bin\lean.exe "C:\Users\walla\source\repos\Rule30PrizeKit-private\Rule30Delta11SliceCertificateChecker.lean"

# Rebuild comparator-project tarball and run landrun-sandboxed Comparator in WSL
python "C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\comparator_lane_b_20261028_v1\make_project.py"
wsl -d Ubuntu -- bash "scratch/comparator_lane_b_20261028_v1/run_wsl_comparator_all.sh" --profile wolfram-supplied
```
