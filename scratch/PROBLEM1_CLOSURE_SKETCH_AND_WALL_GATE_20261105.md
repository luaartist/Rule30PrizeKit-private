# Problem 1 Closure Sketch, Formal Barrier Map, and the "Wall vs. Excuse" Gate (2026-11-05)

## 1. Purpose

To prevent ungrounded expansion ("giving excuses to expand without any foundation of connecting the closing statements"), every computational or formal test across **Lean 4.35.0**, **Wolfram Engine 14.2**, **Python / `mpmath`**, and **Perplexity** must explicitly declare:
1. **Which link in the Problem 1 closing chain it targets**,
2. **Which proved mathematical wall (`Wall B1`, `Wall B2`, or `Wall B3`) it avoids**, and
3. **What exact pass/fail outcome would falsify or advance that link**.

---

## 2. The Exact Problem 1 Closing Spine in `Rule30PrizeKit-private`

The repository already contains the kernel-verified top-level reductions for Stephen Wolfram's **Problem 1** (`Rule30Prize.Problem1 : ¬ EventuallyPeriodic center`):

```
                    Rule30Prize.Problem1
               (¬ EventuallyPeriodic center)
                             ▲
                             │
        ┌────────────────────┴────────────────────┐
        │                                         │
Rule30StripCertificates.                  Rule30Coupled.
  problem1_iff_no_word                      problem1_of_CQ
(∀ w ≠ [], ¬ EventuallyWord w)            (∀ periodic nonzero ω, CQ ω)
                                                  ▲
                                                  │
                       ┌──────────────────────────┴──────────────────────────┐
                       │                                                     │
        Case P = 2 (ω = altCol = 101010...)                   General Period P ≥ 1 (word w, |w| = P)
        Rule30Coupled.CQ_altCol_iff_CQ01                      WS3 / WS4 Center-Wire Triangle &
        Rule30PeriodTwoSideways.CQ01_iff_Psi                  Sideways Fiber Architecture
        (∀ R, FinSupp R → ¬ FinSupp (Psi R))                  (1) Exact center-wire triangle
                       ▲                                          compatibility (N(P) survivors)
                       │                                      (2) Exact 2^w right-open fiber per
          ┌────────────┴────────────┐                             valid center-wire triangle
          │                         │                         (3) T2 periodicity propagation
     Milestone:                Full P = 2:                        from center period P to columns
     CQ01Empty                 Arbitrary FinSupp R                -1, +1 (period P_1 | P · 2^P)
(¬ FinSupp (Psi empty))        via right-driver stream        (4) Elimination of periodic coupled
                               u(R) = drv altCol R                pairs via WS1/WS2/WS5
```

### 2.1 Exact Lean 4 Anchors on the Closing Spine
1. **Global Periodicity $\Longleftrightarrow$ Finite Strip Words**:
   - [`Rule30StripCertificates.problem1_iff_no_word`](../lean/Ruliology/CellularAutomata/Rule30StripCertificates.lean#L96-L100):
     $$\text{Problem1} \iff \forall w \neq [],\ \neg \text{EventuallyWord}(w).$$
2. **Global Periodicity $\Longleftarrow$ Coupled Half-Line Impossibility (`CQ ω`)**:
   - [`Rule30Coupled.problem1_of_CQ`](../lean/Ruliology/CellularAutomata/Rule30Coupled.lean#L202-L213):
     $$\bigl(\forall \omega,\ (\exists P > 0,\ \forall t,\ \omega(t+P)=\omega(t)) \to (\exists t,\ \omega(t)=\text{true}) \to \text{CQ}(\omega)\bigr) \implies \text{Problem1}.$$
   - Here `CQ ω` asserts that no finite-support left configuration `L` and finite-support right configuration `R` can simultaneously satisfy `InX_general ω L` and `InY_general ω (drv ω R)`.
3. **Period-2 Reduction (`P = 2`, $\omega = \text{altCol}$)**:
   - [`Rule30Coupled.CQ_altCol_iff_CQ01`](../lean/Ruliology/CellularAutomata/Rule30Coupled.lean#L150-L151) and [`Rule30PeriodTwoSideways.CQ01_iff_Psi`](../lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L302-L310):
     $$\text{CQ}(\text{altCol}) \iff \text{CQ01} \iff \forall R,\ \text{FinSupp}(R) \to \neg \text{FinSupp}(\Psi(R)).$$
   - Here $\Psi(R) = \text{recon}(\neg u(R))$ is the sideways reconstruction row at depth $k=0$ driven by the right-half trace $u_R(s) = \text{drv}(\text{altCol}, R)(2s+1)$.
   - **Concrete Milestone (`R = empty`)**: [`Rule30PeriodTwoSideways.CQ01Empty`](../lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L351-L352) ($\neg \text{FinSupp}(\Psi(\text{empty}))$).

---

## 3. The Three Proved Mathematical Walls (Formal Barriers in Repo)

Before running any experiment or formalization, we check whether the proposed approach collides with one of the three barriers already proved in the codebase:

### Wall B1: The Finite-Abstraction Ranking Wall
- **Lean Theorems**:
  - [`Rule30ZeroBoundaryBarriers.no_finite_abstract_ranking`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryBarriers.lean#L254)
  - [`Rule30PeriodTwoSideways.no_finite_abstract_ranking_coupled`](../lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L505-L550)
- **What It Proves**: Because the explicitly constructed initial configurations `c7cut n` produce $n$ consecutive alternating center bits (`alternates_long`), **no well-founded ranking function that factors through a finite abstraction of configurations can strictly decrease at every double step**.
- **Consequence**: Any test that looks for a bounded-window Lyapunov function, a finite-state potential, or a fixed-depth local invariant to rule out long alternating center segments **hits Wall B1**. A valid proof must use the *unbounded* structure of the configuration (such as the full `FinSupp` tail or the global evolution of `u(R)`).

### Wall B2: The Edge-Region / Near-Wall Completion Wall
- **Lean Theorems**:
  - [`Rule30ZeroBoundary.complete_near_wall`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L327-L352)
  - [`Rule30ZeroBoundary.edge_region_barrier`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L357-L361)
- **What It Proves**: Given *any* far-left configuration `z` beyond depth $d$ ($k > d$) and *any* target sequence $g(0), \dots, g(d-1)$ at column $-1$, there exists a unique near-wall completion on $1 \le k \le d$ that realizes $g$ for $d$ steps while matching `z` beyond $d$.
- **Consequence**: The left-half double-step map is a **full one-sided shift** on the free bits (`two_step_shift` in [`Rule30ZeroBoundary.lean`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L465)). Any test that inspects only the far left edge or a finite prefix of the left half without coupling to the right half **hits Wall B2**.

### Wall B3: Post-Reset Determinism Without Driver Control
- **Lean Theorems**:
  - [`SidewaysResetWords.certified_uncertainty_automaton_12_states_24_edges`](sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean)
  - [`SidewaysResetWords.recon_upper_zero_cone_of_lower_zero_tail`](sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean)
- **What It Proves**:
  1. Once an upper-driver word $w$ contracts the 4-state sideways uncertainty mask $15 = \{00,01,10,11\}$ to a singleton $\{8, 4, 2, 1\}$, all subsequent transitions stay inside the 4-state singleton subsystem (`1 → 1` and `8 → 8` under driver bit `0`). Thus, finite-word resets alone provide *deterministic continuation*, not unconditional future black bits.
  2. Conversely, by `recon_upper_zero_cone_of_lower_zero_tail`, a zero tail at row $k_0$ from time $K_0$ forces an **expanding upper zero cone**:
     $$\forall k \ge K_0,\ \text{recon}(a, k, t) = \text{false} \implies \forall h,\ \forall k \ge K_0 + h,\ \text{recon}(a, k, t+h) = \text{false}.$$
- **Consequence**: Expanding the library of finite reset words without connecting them to **what patterns actually occur in the specific right-driver stream $a = \neg u(R)$** (or how the expanding zero cone contradicts the top boundary $a(k) = \neg u_R(k)$ at height $h = t$) **hits Wall B3**.

---

## 4. Sketch of the Closure Mechanisms for Problem 1

### 4.1 Closing the Period-2 Case (`CQ01Empty` and `CQ01`) via the Zero-Cone Contradiction
Assume toward a contradiction that for some finite-support right start $R$ (in particular $R = \text{empty}$), the bottom sideways row $\Psi(R)(k) = \text{recon}(\neg u(R), k, 0)$ has finite support:
$$\exists K_0,\ \forall k \ge K_0,\ \text{recon}(\neg u(R), k, 0) = \text{false}.$$

1. **Upward Zero-Cone Forcing (Proved in WS1 Section 9)**:
   By [`recon_upper_zero_cone_of_lower_zero_tail`](sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean) with $t = 0$, every higher sideways row $h \ge 0$ must vanish from index $K_0 + h$ onward:
   $$\forall h \ge 0,\ \forall k \ge K_0 + h,\ \text{recon}(\neg u(R), k, h) = \text{false}.$$
2. **Diagonal Boundary Compression**:
   Because `recon a k k = a k` (the diagonal boundary identity `recon_diag` in [`Rule30PeriodTwoSideways.lean`](../lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean)), the triangular domain between the zero cone $k \ge K_0 + h$ and the diagonal $k = h$ has **constant horizontal width $K_0$** for all heights $h \ge 0$:
   - At every height $h \ge 0$, the values $\text{recon}(\neg u(R), h + j, h)$ for $j \ge K_0$ are **all `false`**.
   - Therefore, the entire state of row $h$ between the diagonal $k = h$ and the zero cone $k = h + K_0$ is compressed into a **finite state vector of width $K_0$**:
     $$V(h) = \bigl(\text{recon}(\neg u(R), h, h),\ \text{recon}(\neg u(R), h+1, h),\ \dots,\ \text{recon}(\neg u(R), h + K_0 - 1, h)\bigr) \in \{0,1\}^{K_0}.$$
3. **Why This Bypasses Walls B1–B3 (The Key Structural Lemma to Formalize Next)**:
   - Under the assumption that row $0$ vanishes beyond $K_0$, the transition from $V(h+1)$ to $V(h)$ is constrained at the right endpoint $j = K_0$: the cell at $(h+K_0, h)$ and $(h+K_0+1, h)$ must both be `0`, while the driver input at the left endpoint $(h, h)$ is $a(h) = \neg u_R(h)$.
   - Consequently, **if $\text{FinSupp}(\Psi(R))$ holds with bound $K_0$, then the driver stream $a(h) = \neg u_R(h)$ must be accepted by a finite-state transducer of size at most $2^{K_0}$** (equivalently, the sideways evolution restricted to the strip $0 \le k - h < K_0$ with zero right boundary at $k - h \ge K_0$).
   - By contrast, on the right half-plane, $u_R(h) = \text{drv}(\text{altCol}, R)(2h+1)$ is generated by an expanding forward Rule 30 cone of width $2h+1$ (or, under the 728-periodic depth-14 truncation in WS5, has minimal period $728$ with coprime ones count $389$).
   - **Closure Target for $P=2$**: The **Constant-Width Diagonal Strip Zero-Boundary Lemma** (`recon_strip_zero_boundary_of_zero_tail`) and its direct `Psi R` contrapositive (`Psi_not_zero_from_of_upper_cone_witness`) are now kernel-verified in [`SidewaysResetToRecon.lean`](sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean): if `recon a k 0 = false` for all $k \ge K_0$, then for every $h$, `reconPair a (h + K_0) h = (false, false)`, which forces a finite-automaton constraint of state size $\le 2^{K_0}$ directly on the top boundary $a(h) = \text{recon}(a, h, h)$. The remaining step to close `CQ01Empty` is proving that no finite width $K_0$ can absorb the diagonal stream $a(h) = \neg u_{\text{empty}}(h)$ into `(false, false)` at offset $K_0$ for all $h \ge 0$.

### 4.2 Closing General Period $P$ (`problem1_of_CQ`)
For a general period-$P$ candidate center column $\omega$ (`|w| = P`):
1. **WS4 Center-Wire Triangle Filter**: Narrows the $4^P$ depth-2 boundary pairs to the exact compatible center-wire triangles $N(P)$ (`3, 3, 7, 3, 18, 9, ...`).
2. **WS3 $2^w$ Gate Fiber & `T2` Periodicity Propagation**: Every valid center-wire triangle has an exact $2^w$ fiber at depth $w$, and by theorem `T2` (since sideways step `G_R` is bijective on the right bit and `G_L` is bijective on the left bit for fixed center), periodicity of the center column with period $P$ forces every fixed column $\pm d$ in a coupled finite-support solution to be eventually periodic with period dividing $P \cdot 2^{P d}$.
3. **WS5 Coprime Block-Sum Minimal Period (`minimal_period_of_coprime_block_sum`)**: Certified in Lean that whenever a periodic sequence has period $P$ and block sum $S$ with $\gcd(P, S) = 1$, no smaller period $q < P$ can exist unless $P \mid q$.

---

## 5. Audit of the 5 Uploaded Visual Diagrams Against the Repo

| Image | Content Summary | Exact Repo / Mathematical Counterpart | Classification (`Kernel-Backed` vs. `Heuristic Analogy`) |
| :--- | :--- | :--- | :--- |
| **Image 2** (`media_1793864205397_d7cac7e0.jpg`) | *"The Bilateral Dynamical Skeleton Unifying Rule 30, Collatz, and Mahler's 3/2 Problem"*: Free Side (Full Shift Bijection) + Central Boundary Hinge (Alternating Wall) + Constrained Side (Entropy Squeeze). | Directly matches [`Rule30Coupled.lean`](../lean/Ruliology/CellularAutomata/Rule30Coupled.lean) and [`Rule30PeriodTwoSideways.lean`](../lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean):<br>• **Free Side** = Left half ZBL (`two_step_shift` in `Rule30ZeroBoundary.lean` is a full shift bijection on free bits $f$).<br>• **Central Boundary Hinge** = `altCol` (`1,0,1,0,...`).<br>• **Constrained Side** = Right half `drv altCol R` producing trace $u_R(s)$ and forcing $f(s) = \neg u_R(s)$. | **Kernel-Backed Structural Diagram** (for the top Rule 30 row). |
| **Image 4** (`media_1793864232514_083e2c7d.png`) | *"Rule 30 Middle-Column Random Walk and the Lean 4.35.0 Prize Kit Architecture"*: Plots $S(k) = \sum_{t=0}^{k-1}(2c_t - 1)$ for $k=1\dots 16$ with record-high step indices $a(1)=1, a(2)=2, a(3)=5, a(4)=6$ and label `OEIS A400323` / `a(2574) = 1,696,264`. | • $S(k)$ is the **exact discrepancy $D_k = 2 A_k - k$** formalized in [`CenterFrequencyAnd729Ledger.lean`](center_frequency_and_729_orbit_20261104_v1/CenterFrequencyAnd729Ledger.lean) (`discrepancy_16 = 2` matches $S(16)=2$ on the plot).<br>• Note from Perplexity/OEIS audit: the canonical OEIS sequence for the center column $c_t$ is **A051023**; `A400323` is a custom/unindexed label for record-high times of $S(k)$. | **Kernel-Backed Observable ($D_k = S(k)$)** (keep OEIS numbering distinction noted). |
| **Image 1 & 3** (`media_1793864199242_30078f71.jpg`, `media_1793864211637_8cef34f6.jpg`) | Walter Russell spiral (*"The Winding of the Cosmic Clock Spring"*) alongside `Flavor_001` / `Flavor_006` interference plots and chat text mentioning *"729 interference patterns / heartbeats"*. | In our Lean bench, **729** appears strictly as $729 = 1 + 728$, the exact state-count horizon where the 14-cell truncated state `DepthState14` completes its 1-step transient (`step 0 → step 728`) and locks into its **728-step periodic orbit** (`ws5_orbit_closure_1_to_729`). | **Heuristic Visual Analogy** (do not conflate 2D wave-interference renders with the discrete `DepthState14` 728-cycle). |
| **Image 5** (`media_1793864316951_97d94c87.png`) | 16-ray polar interference starburst overlaid on a discrete binary cellular grid with annotations *"vector (the square with 4 parts)"* and *"smoothness"*. | Visualizes a polar projection / continuous smoothing overlay on top of a discrete 4-state (`2×2` / pair-mask) grid. In our formal work, the 4-part local state is captured discretely by the 4-bit pair mask `Mask4 = Fin 16` (`{00, 01, 10, 11}`) in [`SidewaysResetToRecon.lean`](sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean). | **Heuristic Visual Analogy** (use `Mask4` / 12-state automaton for formal proofs). |

---

## 6. The Mandatory "Wall vs. Excuse" Gate for All Future Tests

Before running any new Wolfram script, Python/Modal search, or Lean formalization, it must pass all three checks below:

1. **Gate Q1 (Closing-Spine Link)**: *Which explicit node in Section 2 does this test advance?*
   - Allowed answers: `recon_strip_width_of_lower_zero_tail` (diagonal strip compression from `recon_upper_zero_cone_of_lower_zero_tail`), `CQ01Empty`, `CQ01`, `T2` column-periodicity formalization, or `problem1_of_CQ`.
   - Rejected ("Excuse to expand"): Computing larger tables of reset words or longer orbits without a theorem connecting them to `recon`, `Psi`, or `CQ`.
2. **Gate Q2 (Barrier Avoidance)**: *Why does this test not hit Wall B1, Wall B2, or Wall B3?*
   - Must verify that it does not rely on a finite-state forward ranking function (B1), a left-only local suffix condition (B2), or post-reset determinism without right-driver constraints (B3).
3. **Gate Q3 (Falsifiable Verdict in <60s via Wolfram / Python before Lean)**:
   - Every proposed lemma must first be checked in **Wolfram Engine 14.2** or **Python** on finite horizons ($K_0 \le 8, h \le 200$) with an explicit pass/wall verdict before writing Lean proof terms.
