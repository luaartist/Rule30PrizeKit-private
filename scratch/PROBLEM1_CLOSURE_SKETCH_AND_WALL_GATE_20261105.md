# Problem 1 Closure Sketch, Formal Barrier Map, Cross-Agent Audit, and the "Wall vs. Excuse" Gate (2026-11-05)

## 1. Purpose

To prevent ungrounded expansion ("giving excuses to expand without any foundation of connecting the closing statements"), every computational or formal test across **Lean 4.35.0**, **Wolfram Engine 14.2**, **Python / `mpmath`**, and **Perplexity** must explicitly declare:
1. **Which of the four Problem 1 candidate routes (`Routes A–D`) and which closing node it targets**,
2. **Which proved mathematical wall (`Wall B1`, `Wall B2`, `Wall B3`, or `Wall B4`) it avoids**, and
3. **What exact pass/fail outcome in `<60s` would falsify or advance that link**.

---

## 2. The Exact Problem 1 Closing Spine & Four Candidate Routes

### 2.1 Top-Level Reductions in `Rule30PrizeKit-private/lean`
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
        Case P = 2 (ω = altCol = 101010...)                   General Period P ≥ 3 (word w, |w| = P)
        Rule30Coupled.CQ_altCol_iff_CQ01                      Route B (All-Period Witness) /
        Rule30PeriodTwoSideways.CQ01_iff_Psi                  WS3 & WS4 Sideways Fiber Architecture
        (∀ R, FinSupp R → ¬ FinSupp (Psi R))
                       ▲
                       │
          ┌────────────┴────────────────────────┐
          │                                     │
     Milestone: CQ01Empty                 Eventual Periodicity Branch:
   (¬ FinSupp (Psi empty))                Rule30PeriodTwoSideways.
   Reduced in upstream Rule30GateTrap       not_finSupp_Psi_of_eventuallyPeriodic
   (R30-20261027-230bc7) via:             (EventuallyPeriodic (u R) → ¬ FinSupp (Psi R))
   CQ01Empty_of_Q01Gap : Q01Gap → CQ01Empty
```

### 2.2 The Four Candidate Routes in the Repository Ecosystem

| Route | Working Object | Proved in Repo / Upstream Kit | The Exact Missing Step |
| :--- | :--- | :--- | :--- |
| **A. Coupled / Sideways (`CQ01` & `Q01Gap`)** | Transducer row $\Psi(R)$, right trace $u_R$, 829-window gate trap (`Rule30GateTrap`) | [`CQ01_iff_Psi`](../lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L302-L310), [`not_finSupp_Psi_of_eventuallyPeriodic`](../lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L314-L322), [`certified_uncertainty_automaton_12_states_24_edges`](sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean#L571), upstream [`CQ01Empty_of_Q01Gap`](../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30GateTrap.lean#L341-L342) & [`Rule30SpacingRenormalization`](../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30SpacingRenormalization.lean) | Discharge **`Q01Gap`** (`∀ L, FinSupp L → InX L → ¬ ∃ s0, ∀ s ≥ s0, GapOK (fun s => !zrow L (2*s+1) 1) s`) to close `CQ01Empty`, then lift to arbitrary finite `R`. |
| **B. All-Period Witness ($P \ge 3$)** | Phase-aligned pairs $(t, u)$, band agreement $W$, center-wire triangles | `problem1_of_period_ge_three_exclusion`, light-cone shrinkage, WS4 center-wire triangle filter, WS3 $2^w$ gate fiber | Prove `SubconeContinuationOrDiscrepancyWitness T P` for every $P \ge 3$ (or formalize `T2` neighbor-periodicity elimination). |
| **C. Anti-Diagonal Forced Continuation** | `AD y k 0 k` / `scanN` (`Rule30ZeroBoundaryLanes`), `AntidiagState` | [`Rule30ZeroBoundaryLanes.scanN_AD`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryLanes.lean#L219), [`Rule30ZeroBoundaryWidth52`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryWidth52.lean) (`Q01` for $W \le 52$), [`Rule30ZeroBoundaryStripeFourComplete`](../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryStripeFourComplete.lean) | Prove a well-founded termination/obstruction measure on reachable anti-diagonal states for arbitrary width $W > 52$ (subject to Wall B1). |
| **D. Algebraic / Hankel / Equivalences** | Hankel matrices $H_n = (c(i+j))$ over $\mathbb{F}_2$ (`LinearRelations.lean`) | Equivalence $\text{Problem1} \iff \operatorname{rank}(H_n) \to \infty$ in `Rule30Equivalents` | No inductive rank-growth lemma exists beyond finite checks ($n \le 256$). |

---

## 3. The Four Proved Mathematical Walls (Formal Barriers in Repo)

Before running any experiment or formalization, we check whether the proposed approach collides with one of the four formal barriers proved in the codebase:

### Wall B1: The Finite-Abstraction Ranking Wall
- **Lean Theorems**:
  - [`Rule30ZeroBoundaryBarriers.no_finite_abstract_ranking`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryBarriers.lean#L254)
  - [`Rule30PeriodTwoSideways.no_finite_abstract_ranking_coupled`](../lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L505-L550)
- **What It Proves**: Because `c7cut n` produces $n$ consecutive alternating center bits (`alternates_long`), **no well-founded ranking function that factors through a finite abstraction of configurations can strictly decrease at every double step**.

### Wall B2: The Edge-Region / Near-Wall Completion Wall
- **Lean Theorems**:
  - [`Rule30ZeroBoundary.complete_near_wall`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L327-L352)
  - [`Rule30ZeroBoundary.edge_region_barrier`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L357-L361)
  - [`Rule30ZeroBoundary.two_step_shift`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L714)
- **What It Proves**: Given *any* far-left configuration `z` beyond depth $d$ ($k > d$) and *any* target sequence $g(0), \dots, g(d-1)$ at column $-1$, there exists a unique near-wall completion on $1 \le k \le d$ that realizes $g$ for $d$ steps while matching `z` beyond $d$. The left-half double-step map is a full shift on the free bits.

### Wall B3: Post-Reset Determinism & Spacing-3/5 Counterexample (`gate31`)
- **Lean Theorems**:
  - [`SidewaysResetWords.certified_uncertainty_automaton_12_states_24_edges`](sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean#L571)
  - [`Rule30SpacingGapCounterexample.no_uniform_gap_bound_sixteen`](../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30SpacingGapCounterexample.lean#L74-L80)
- **What It Proves**:
  1. Once an upper-driver word $w$ contracts the 4-state sideways uncertainty mask $15 = \{00,01,10,11\}$ to a singleton $\{8, 4, 2, 1\}$, subsequent transitions stay inside the 4-state singleton subsystem (`1 → 1` and `8 → 8` under driver bit `0`).
  2. For a gate $G$ whose black cells have gaps only $3$ or $5$ (`Next35`), **no uniform 16-cell initial-row black witness exists**: the periodic gap-$3/5$ gate `gate31` (gaps `3,3,3,3,3,3,3,5,5`, period 31) has 17 consecutive white cells in `recon (boundary gate31) k 0` at depths $528 \dots 544$ (`seventeen_white`). Thus, **no bounded-window reset argument on a generic gap-$3/5$ sequence can prove `Q01Gap` without using global finiteness (`FinSupp L`) or further right-half structure**.

### Wall B4: One-Step Spacing Renormalization vs. Second-Step Failure
- **Lean Theorems**:
  - [`Rule30SpacingRenormalization.reconstruction_translate`](../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30SpacingRenormalization.lean#L101-L112)
  - [`Rule30SpacingRenormalization.transform_spaced_iff`](../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30SpacingRenormalization.lean#L131-L132)
  - [`Rule30ExactReturn.transformed_exactReturn_iff`](../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30ExactReturn.lean#L99-L101)
  - [`Rule30GateTrap.u_empty_transform_not_spaced`](../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30GateTrap.lean#L298-L306)
- **What It Proves**:
  - Under `Spaced G` (which holds for `emptyGate r = u empty (146 + r)` and for every `GapOK` sequence), shifting sideways reconstruction by 8 columns is exact:
    $$\text{recon}(\text{boundary}(G), m + 9, t) = \text{recon}(\text{boundary}(\text{transform}(G)), m + 1, t), \qquad \text{transform}(G)(r) = G(r+2) \oplus G(r+4).$$
  - However, by `transform_spaced_iff` and `transformed_exactReturn_iff`, this 8-column return **never iterates a second time** unless $G(r+5) = \text{false}$ for all $r$. In particular, for `emptyGate`, `¬ Spaced (transform emptyGate)` holds (`u_empty_transform_not_spaced`).

---

## 4. Cross-Agent Audit & Exact Correction of Section 4.1 (`recon_diag_false` and the Direction of `free_not_eventuallyPeriodic`)

### 4.1 Correction 1: Killing the False `recon_diag` Anchor (`recon a k k = a k`)
An independent kernel audit rightly flagged that our earlier draft of §4.1 and the parenthetical comment in [`SidewaysResetToRecon.lean:944`](sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean#L940-L968) wrote `recon a k k = a k`.
- **Kernel Fact**: In [`Rule30ZeroBoundary.lean:507`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L507-L511), `recon` is defined by:
  $$\text{recon}(a, 0, t) = \text{false}, \qquad \text{recon}(a, 1, t) = a(t), \qquad \text{recon}(a, k+2, t) = \text{recon}(a, k+1, t+1) \oplus (\text{recon}(a, k+1, t) \lor \text{recon}(a, k, t)).$$
  Thus the input boundary `a` sits on the **vertical line $k = 1$** (`recon a 1 t = a t`), **not** on the diagonal $k = t$.
- At $k = 2, t = 2$, `recon a 2 2 = xor (a 3) (a 2) ≠ a 2`. Both theorems are now recorded and kernel-checked in [`SidewaysResetToRecon.lean`](sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean#L958-L968):
  - `recon_diag_two (a : Nat → Bool) : recon a 2 2 = xor (a 3) (a 2)`
  - `recon_diag_false : ∃ a : Nat → Bool, recon a 2 2 ≠ a 2`

### 4.2 Correction 2: The True Direction of the Periodicity Implication (`FinSupp (Psi R) ⟹ ¬ EventuallyPeriodic (u R)`)
When we replace the false diagonal $k = h$ with the true vertical boundary $k = 1$:
- Under a zero tail on row $t = 0$ (`∀ k ≥ K0, recon a k 0 = false`), [`recon_upper_zero_cone_of_lower_zero_tail`](sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean#L930-L938) gives `recon a k h = false` for all $k \ge K_0 + h$.
- Because the input boundary is at $k = 1$ while the zero cone starts at $k = K_0 + h$, the active horizontal region at time $h$ has **linearly growing width $K_0 + h - 1$** (and in anti-diagonal coordinates [`Rule30ZeroBoundaryLanes.AD y k 0 k`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryLanes.lean#L172-L175), the $k$-th anti-diagonal has linearly growing length $k$).
- **Crucial Correction to the Other Agent's Proposed Contrapositive**:
  - The other agent hypothesized: *"zero cone at bound $K_0 \implies$ the strip is a finite deterministic system $\implies$ the driver $a(h)$ is eventually periodic. Contrapositive: $a$ not eventually periodic $\implies$ no zero cone."*
  - **In fact, the Lean kernel already proves the EXACT OPPOSITE implication** in [`Rule30ZeroBoundary.free_not_eventuallyPeriodic`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L1137-L1149) (via `jen_clock`) and [`Rule30PeriodTwoSideways.not_finSupp_Psi_of_eventuallyPeriodic`](../lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L314-L322):
    $$\text{FinSupp}(\Psi(R)) \implies \neg \text{EventuallyPeriodic}(u(R)),$$
    and contrapositively:
    $$\text{EventuallyPeriodic}(u(R)) \implies \neg \text{FinSupp}(\Psi(R))!$$
  - **Why?** Because if `Psi R` has finite support with last black cell at depth $m \ge 1$, then by `zrow_edge` (`Rule30ZeroBoundary.lean:388`), the last black cell at time $t$ marches outward along the diagonal $k = m + t$ (`zrow (Psi R) t (m + t) = true`, and `false` beyond $m + t$). If the boundary column $a(t)$ (i.e. $u(R)$) were eventually periodic with period $P$, then `recon_local` would make `zrow (Psi R) (T + P)` and `zrow (Psi R) T` agree at depth $m + T + P$, forcing `true = false` (`jen_clock`, [`Rule30ZeroBoundary.lean:1098-1110`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L1098-L1110))!
  - **Bottom Line on Periodicity of `u_empty`**:
    - If `u_empty` were eventually periodic, `CQ01Empty` would already follow immediately from `not_finSupp_Psi_of_eventuallyPeriodic`.
    - Because `u_empty` is *not* eventually periodic on inspected horizons (it enters the 829-state trap of `Rule30GateTrap` at $t = 293$ where the 16-column window is driven by the expanding columns $\ge 17$), closing `CQ01Empty` requires either **`Q01Gap`** (`Rule30GateTrap.CQ01Empty_of_Q01Gap`) or proving that the specific right-driven stream $u_{\text{empty}}$ forces unbounded black cells in `Psi empty`.

### 4.3 How `Q01Gap`, `Rule30SpacingRenormalization`, and `SidewaysResetToRecon` Connect
In [`Rule30GateTrap.lean`](../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30GateTrap.lean):
1. From $s = 146$ onward, `emptyGate r = u empty (146 + r)` has gaps between consecutive `true` bits equal only to **3 or 5** (`u_empty_gaps`), so `Spaced emptyGate` holds (`u_empty_spaced`).
2. By [`Rule30SpacingRenormalization.reconstruction_translate`](../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30SpacingRenormalization.lean#L101-L112), for any `Spaced G`, the first 8 sideways steps ($k = 1 \dots 9$) perform an exact lossless renormalization:
   $$\text{recon}(\text{boundary}(G), m + 9, t) = \text{recon}(\text{boundary}(\text{transform}(G)), m + 1, t), \qquad \text{transform}(G)(r) = G(r+2) \oplus G(r+4).$$
   And by `finite_transfer` (`Rule30SpacingRenormalization.lean:124`),
   $$\text{FinSupp}(\text{lam}(\text{boundary}(G))) \implies \text{FinSupp}(\text{lam}(\text{boundary}(\text{transform}(G)))) \quad (\text{support bound drops from } W \text{ to } W - 8).$$
3. **Where Our Reset Automaton Enters**:
   - At depth $k = 1$, `Spaced G` prevents `010` from occurring in `boundary G` (since no two ones of $G$ are adjacent).
   - At depth $k = 9$ (`m = 0` of `boundary (transform G)`), **every gap of 3 in $G$** ($G(r+2)=1, G(r+3)=0, G(r+4)=0, G(r+5)=1$) produces **two consecutive ones** in $G_1 = \text{transform}(G)$ ($G_1(r) = 1, G_1(r+1) = 1$), so `boundary (transform G)` has `(0, 1, 0)` along time $(2r, 2r+1, 2r+2)$ at depth $k = 9$!
   - However, because `gate31` (`Rule30SpacingGapCounterexample`) shows that a purely periodic gap-$3/5$ sequence can still have long finite white stretches at $t = 0$, proving `Q01Gap` (that $\text{FinSupp}(L)$ is impossible for *every* gap-$3/5$ sequence) requires combining the anti-diagonal / 8-column renormalization with the **global finite-support tail constraint** (`recon (boundary G) k 0 = false` for all $k > W$).

---

## 5. Audit of the 5 Uploaded Visual Diagrams Against the Repo

| Image | Content Summary | Exact Repo / Mathematical Counterpart | Classification |
| :--- | :--- | :--- | :--- |
| **Image 2** (`media_1793864205397_d7cac7e0.jpg`) | *"The Bilateral Dynamical Skeleton Unifying Rule 30, Collatz, and Mahler's 3/2 Problem"*: Free Side (Full Shift Bijection) + Central Boundary Hinge (Alternating Wall) + Constrained Side (Entropy Squeeze). | Matches [`Rule30Coupled.lean`](../lean/Ruliology/CellularAutomata/Rule30Coupled.lean) and [`Rule30PeriodTwoSideways.lean`](../lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean):<br>• **Free Side** = Left half ZBL ([`two_step_shift`](../lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L714)).<br>• **Central Boundary Hinge** = `altCol`.<br>• **Constrained Side** = Right half `drv altCol R` (entering the 829-window trap of [`Rule30GateTrap.lean`](../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30GateTrap.lean)). | **Kernel-Backed Structural Diagram** (for the top Rule 30 row). |
| **Image 4** (`media_1793864232514_083e2c7d.png`) | *"Rule 30 Middle-Column Random Walk... OEIS A400323"*: Plots $S(k) = \sum_{t=0}^{k-1}(2c_t - 1)$ for $k=1\dots 16$. | $S(k)$ is the exact discrepancy $D_k = 2 A_k - k$ in [`CenterFrequencyAnd729Ledger.lean`](center_frequency_and_729_orbit_20261104_v1/CenterFrequencyAnd729Ledger.lean) (`certified_dyadic_checkpoint_ledger`, $D_{16} = 2$). Canonical OEIS sequence for $c_t$ is **A051023**. | **Kernel-Backed Observable ($D_k = S(k)$)**. |
| **Images 1, 3, 5** (`30078f71.jpg`, `8cef34f6.jpg`, `97d94c87.png`) | Walter Russell spiral, `Flavor_001`/`006` interference plots, 16-ray polar overlay. | In our formal bench, **729** is strictly $729 = 1 + 728$ (`ws5_orbit_closure_1_to_729_eq_true` and `coprime_389_728`), and the 4-part state is `Mask4 = Fin 16`. | **Heuristic Visual Analogy**. |

---

## 6. The Mandatory "Wall vs. Excuse" Gate for All Future Tests

Before running any new Wolfram script, Python/Modal search, or Lean formalization, it must pass all three checks below:

1. **Gate Q1 (Closing-Spine Link)**: *Which explicit node on Routes A–D in Section 2 does this test advance?*
   - Primary target on Route A: **`Q01Gap`** (`Rule30GateTrap.CQ01Empty_of_Q01Gap`) and its interaction with `Rule30SpacingRenormalization.finite_transfer` (`W ↦ W - 8`).
2. **Gate Q2 (Barrier Avoidance)**: *Why does this test not hit Walls B1–B4?*
   - Must verify that it does not rely on a finite-abstraction ranking (`Wall B1`), a left-only prefix (`Wall B2`), a bounded-depth gap-$3/5$ window claim refuted by `gate31` (`Wall B3`), or iterating `Spaced` a second time (`Wall B4`).
3. **Gate Q3 (Falsifiable Verdict in <60s via Wolfram / Python before Lean)**:
   - Every candidate lemma for `Q01Gap` must first be tested against **both** true ZBL finite starts (`L` with `FinSupp L` and `InX L`) **and** the periodic counterexample `gate31` (`Rule30SpacingGapCounterexample`) to ensure it distinguishes finitely supported ZBL starts from infinite-support periodic gates.
