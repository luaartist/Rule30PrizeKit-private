# Isolated `AxiomMath/Stacks` + `Mathlib` 64 GB Modal Laboratory Plan

## 1. Purpose & Isolation Policy

- Local clone: [`c:\Users\walla\source\repos\Stacks`](file:///c:/Users/walla/source/repos/Stacks) (`leanprover/lean4:v4.34.0-rc2`, Mathlib `16edf57de7`, `62,986` files across `StacksCore` and `StacksFrontier`).
- Cloud laboratory runner: [`modal_stacks_runner.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/stacks_modal_lab_20261104_v1/modal_stacks_runner.py) (`rule30-axiommath-stacks-64gb-lab`).
- **Strict Separation Rule**:
  1. Never import `Stacks` or `Mathlib` inside the core-only `Rule30PrizeKit-private/lean` runner (`modal_lean_runner.py`).
  2. Use `modal_stacks_runner.py` when testing algebraic geometry / commutative algebra / $\mathbb{F}_2[x,y]$ polynomial ideal or profinite inverse-limit formulations of Problem 1 (`CQ01` / `CQ01Empty`).
  3. Only port a self-contained elementary reduction back to the core-only package once a concrete theorem closes in this isolated lab.

## 2. How to Run a Probe in the Isolated 64 GB Stacks Lab on Modal

```powershell
$env:PYTHONUTF8="1"; $env:PYTHONIOENCODING="utf-8"; $env:PYTHONUNBUFFERED="1"
& "C:\Users\walla\AppData\Local\Programs\Python\Python312\Scripts\modal.exe" run `
  Rule30PrizeKit-private/scratch/stacks_modal_lab_20261104_v1/modal_stacks_runner.py `
  --target "Rule30StacksLabSmoke.lean"
```

