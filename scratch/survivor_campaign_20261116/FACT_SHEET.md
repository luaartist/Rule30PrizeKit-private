# Survivor Campaign — Fact Sheet (read this first; it overrides earlier swarm claims)

All definitions below are quoted from source in `lean/Ruliology/CellularAutomata/`. Data files are in `data/`.

## Definitions (exact)
- `rule a b c = a xor (b || c)` (Rule30Jen.lean:32).
- `drv c x` (Rule30Ether.lean:387): `drv 0 p = if p = 0 then c 0 else x p`; `drv (t+1) 0 = c (t+1)`;
  `drv (t+1) (p+1) = rule (drv t p) (drv t (p+1)) (drv t (p+2))`.
- `altCol t = (t % 2 == 0)` (Rule30PeriodTwoCoupled.lean:40). `empty = fun _ => false` (Sideways:459).
- `u R s = drv altCol R (2s+1) 1` (Sideways:280). Write `v s := u empty s`.
- `recon a 0 t = false`, `recon a 1 t = a t`, `recon a (k+2) t = recon a (k+1) (t+1) xor (recon a (k+1) t || recon a k t)` (ZeroBoundary:507).
- `lam a k = recon a k 0`; `alt f t = if t even then true else f (t/2)`; `Theta f = lam (alt f)`; `InX L = ∀ s, zrow L (2s) 1 = true`.
- `Psi R = Theta (fun s => !u R s)`; `CQ01Empty := ¬ FinSupp (Psi empty)`, `FinSupp L := ∃ W, ∀ k, W < k → L k = false`.
- `survivorDriver t = zrow (Psi empty) t 1 = alt (!v) t`: `d(2s) = true`, `d(2s+1) = !v(s)`.
- `Q01` ⇔ no finitely supported `L` with `InX L` ⇔ `∀ f, ¬ FinSupp (Theta f)` (via `inX_iff`). **Q01 is OPEN.**
  Hierarchy: `Q01 ⇒ CQ01 ⇒ CQ01Empty`. A finite constrained start would refute Q01, so do NOT expect one.

## Proved tools (kernel-checked in this tree)
- `realization`, `history_eq_recon`, `lam_driver_eq_psi` (scratch), `recon_local` (depth k at time t reads a(t..t+k-1)),
  `recon_aff` (`recon a (k+1) t = a(t+k) xor F(a(t..t+k-1))`), `tri_even`/`tri_odd`, `two_step_shift`
  (`zrow (Theta f) 2 = Theta (f ∘ succ)`), `free_not_eventuallyPeriodic` (ZeroBoundary:1137: finite + InX ⇒ free bits not eventually periodic),
  `not_finSupp_Psi_of_eventuallyPeriodic` (Sideways:314).
- `occurs010AtRow_forces_black`: row-(t+1) `010` at depths K+1..K+3 ⇒ row-t depth K+4 black.
- `cq01Empty_of_recurrence` / `cq01Empty_of_survivorRow1Unbounded010`: **3A** (`∀ N ∃ K ≥ N, recon d (K+1) 1 = F ∧ recon d (K+2) 1 = T ∧ recon d (K+3) 1 = F`) ⇒ `CQ01Empty`.
- `recon_4_odd_false_of_gaps` (RecurrenceTarget.lean): IF `v s = true → v (s+1) = false` for s ≥ 146 THEN `recon d 4 (2s+1) = false` for s ≥ 146.

## Upstream facts cited but NOT present in this tree (assumptions until reproduced)
- `u_empty_gaps` (Rule30GateTrap, absent): from s = 146, consecutive black cells of v are at distance 3 or 5.
- `u_empty_146`, period-7 window on s ∈ [1,145] (`EmptyRightClockWindow274.lean` in scratch has `u_empty_period7_window_1_145`, `u_empty_146_ne_153`).

## Ground truth computed exactly from the definitions above (`data/survivor_ground_truth.py`)
The right half grows by ≤ 1 cell per step, so arbitrary-precision ints are exact (no window). This REPLACES the
earlier `forest_baremetal/uempty.py` reconstruction, which used a shrinking window and contradicted `u_empty_gaps`.
- Consistency with upstream: `v(0..2) = 1,0,0` ✓; `v` is 7-periodic on [1,145] and first breaks at s = 146 ✓; from s = 146
  **all 4243 gaps up to s = 20000 are in {3,5}** (681 threes, 3562 fives) ✓.
- `v` is NOT low-complexity: tail factor complexity p(n) = 2,3,4,6,7,8,10,…,48 (n=24) > n; gap-word (over {3,5})
  complexity 2,4,7,9,12,16,22,…,553 (n=20) — positive-entropy-like. Eventual periodicity / Sturmian structure is data-refuted.
- `Psi empty` computed to depth 39998: 20100 black cells, last black at depth 39997, density ≈ 0.51 in last quarter.
  (Every cutoff W < 39997 is refuted by computation; this is NOT a proof for all W.)
- Row 1 of the actual survivor: 5017 occurrences of `010` up to K = 39993 (3A is consistent with data).

## Corrections to earlier swarm reports (binding)
1. `SurvivorBeyondFrontierBlackHypothesis` (H2 in Avoid010SurvivorObstruction.lean) is **logically equivalent to CQ01Empty**
   (take t = 0 and use `lam_driver_eq_psi`). `cq01Empty_of_survivorBeyondFrontierBlack` removed **zero** assumptions.
2. H1 (`SurvivorMultiRow010Hypothesis`) and its row-1 case are the repo's existing 3A target, not new.
3. The Mutagen/classifier thread has no bearing on the survivor question. Do not use it.
4. Counting theorems, receipts, or passing tests is not progress. Progress = hypotheses eliminated or assumptions removed.

## Calibration probes already run (do not repeat unchanged; extend)
- `data/probe_gap_periodic_3A.py`: 8 periodic gap words over {3,5} → row-1 `010` keeps occurring to K = 12000 (no counterexample; not a proof).
- `data/probe_gap_game_value.py`: from 40 random actual-history starts (black index in [300,6000]), the full tree of gap-law
  continuations was **exhausted**: every continuation hits a row-1 `010` within ≤ 98 depths (mean 20.1). Results in `data/gap_game_spans_40.json`.
- Exact anti-diagonal recurrence (validated 0 mismatches vs packed recon over 797 depths):
  `D_n[k] = recon a k (n-k)`, `D_n[1] = a(n-1)`, `D_n[k+2] = D_n[k+1] xor (D_{n-1}[k+1] || D_{n-2}[k])`; row 1 depth n-1 = `D_n[n-1]`.

## The stated question
**Q (GapForces3A).** Does the survivor gap law (from some index S, consecutive blacks of v at distance 3 or 5), together with the
unconditional skeleton `d(2s) = true, d(2s+1) = !v(s)`, force 3A (row-1 `010` at arbitrarily large depth) for the driver `d = alt(!v)`?
- YES (proof) + local proof of `u_empty_gaps` ⇒ `CQ01Empty` via the already-compiled `cq01Empty_of_recurrence`.
- NO (exact counterexample: a gap-law v with provable eventual row-1 `010` avoidance) ⇒ eliminates every "gap law suffices" route;
  any 3A proof must use more of v than the gap law.
