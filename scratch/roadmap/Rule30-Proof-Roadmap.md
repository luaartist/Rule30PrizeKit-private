# Rule 30 Proof-Obligation Roadmap
**Baseline:** user-reported private commit `95d72b2`, with a 148-line `ROADMAP.md`. **Public comparison:** `WolframInstitute/Rule30PrizeKit` at `5ad29d6bfb38d6b66db72619234c7442a66eb4c0`. **Assessment date:** November 5, 2026.

The immediate implementation target is exact finite-state correspondence, not another search for a pigeonhole theorem. The mathematical separation is equally important: a theorem about reconstruction **assuming an eventually periodic boundary** does not establish a property of the actual empty-right driver, and neither establishes the uniform all-period prize statement. The public catalog still identifies Problem 1 and the relevant period-2 generalizations as open.[^1][^2]
## Roadmap plots
![](images/image_1.png)
The main plot separates conditional infrastructure, the missing genuine-driver premise, the L1 support target, and the two alternative L2 routes. Solid arrows within the infrastructure identify proposed proof dependencies, not already proved implications; dashed arrows explicitly warn about applicability or mark the project's work-order policy.
![](images/image_2.png)
The second plot records actual implication directions. In particular, `CQ01` implies `CQ01Empty`; there is no displayed reverse implication from the empty-right case to arbitrary finite right halves.
![](images/image_3.png)
The third plot isolates the correspondence contract: preserve the transient, encode two adjacent reconstructed columns, and justify the final temporal sample by the periodic wrap.
## Evidence and limits
The two compiled prerequisites, the three unfinished implementation items, and the private commit identifier are accepted here **as the supplied baseline**, not as an independently reproduced build. The private `ROADMAP.md` and `Rule30FadedMemoryReservoir.lean` were not retrieved, so their exact declarations, import closure, and build status cannot be certified by this report. No Lean compiler was available for a fresh compilation or kernel replay.

The public comparison is a clean, pinned source checkout, not a replacement for the private branch. Its `pigeonhole_gen` declaration was directly inspected in `Rule30ZeroBoundaryBarriers.lean`; it appears at line 167 in that public revision, whereas the supplied private baseline reports line 163. Different line numbers do not indicate a missing declaration. [Pinned source](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryBarriers.lean#L166-L180).

**Status vocabulary matters:** source-inspected is not compiled; compiled is not independently replayed; a conditional implication is not its premise; a successful finite calculation is not a quantified theorem. The official checker separately tests kernel replay, the exact official statement, and permitted axioms.[^3][^4]
## The obligation ledger
| Obligation | Baseline status | Acceptance condition |
|---|---|---|
| Common cutoff and period at every reconstruction depth | Reported compiled: `recon_tail_periodic` | Inspect the exact type; retain common witnesses rather than depth-dependent witnesses |
| Boundary period from eventual periodicity of free bits | Reported compiled | Track cutoff, period conversion, phase, and positivity |
| Exact finite representation of `S_k` | Not done | Decode both complete temporal columns from the stored words |
| `stepState S_k = S_(k+1)` | Not done; next implementation task | Prove every sample, including the final wrap |
| Repeated state gives a repeating tail | Not done | Propagate equality by induction, then use exact decoding |
| Collision existence | Local lemma available; application pending | Enumerate all pair states and prove membership before applying `pigeonhole_gen` |
| Actual-driver applicability | Not supplied by the finite-state theorem | Discharge the hypothesis for the genuine driver or replace the route |
| L1 `CQ01Empty` | Open target | Unconditional proof of `¬ FinSupp (Psi empty)` |
| L2 `Problem1` | Open target | Uniform exclusion of every positive period and every transient |

The last two rows are not interchangeable: the official statement concerns the single-seed center column, while `CQ01Empty` concerns the support of one specially reconstructed candidate. The public sideways module distinguishes the empty-right milestone from the quantified statement over all finite right halves. [Pinned sideways source](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L285-L320).[^1]
## Correct implication directions
The string `CQ01Empty ⊂ CQ01 ⊂ period-2 exclusion ⊂ Problem1` should not be used as a proved chain of strict logical implications. If its symbols mean task scope, label it as scope; if they mean implication, replace it with a graph. Strictness requires separation arguments, and the finite-configuration and single-seed quantifiers do not form the proposed linear chain. This distinction follows from the actual definitions and theorem types, not from a stylistic preference. [Finite-configuration source](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean#L329-L346).

Let \(E_2\) denote exclusion of an eventually 2-periodic center column for the single seed. The inspected source gives the following separate arrows:

\[
Q01 \Longrightarrow CQ01 \Longrightarrow CQ01Empty,
\qquad
CQ01 \Longrightarrow E_2,
\qquad
Problem1 \Longrightarrow E_2.
\]

It also gives \(Q01\Longrightarrow Q01Gap\Longrightarrow CQ01Empty\). These arrows do **not** establish `CQ01Empty → CQ01`, `E_2 → CQ01`, or `Problem1 → CQ01`. [Coupled period-2 source](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30PeriodTwoCoupled.lean#L46-L62); [gap source](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30GateTrap.lean#L319-L342).

There is a useful stronger identification: `CQ01` is equivalent to period-2 exclusion for **every nonzero finite configuration**, with arbitrary transient, not merely the single seed. That broader quantifier explains why it must not be silently substituted for the seed-only period-2 target. [Exact equivalence](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean#L329-L346).
## Exact reconstruction contract
Write \(R_k(t)=\operatorname{recon}(a,k,t)\). The public reconstruction starts with \(R_0(t)=0\), \(R_1(t)=a(t)\), and obeys

\[
R_{k+2}(t)=R_{k+1}(t+1)\mathbin{\oplus}
\bigl(R_{k+1}(t)\mathbin{\lor}R_k(t)\bigr).
\tag{1}
\]

This is reconstruction in **depth**, using complete temporal columns; it is not the forward-time update of a finite spatial window. The source also proves that the zero-boundary evolution of the reconstructed initial row realizes these columns. [Reconstruction and realization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L511-L562).

For the finite representation, the proposed contract is

\[
P>0,
\qquad
\forall k\,\forall t\ge T,\quad R_k(t+P)=R_k(t).
\tag{2}
\]

The witnesses \(T,P\) must be shared by **all** depths. A statement with a different \(T_k,P_k\) at each depth does not provide one finite state space for the depth orbit. This is a mathematical requirement of the construction; the exact private type of `recon_tail_periodic` remains to be checked against it.

Set \(N=T+P\), and define the temporal representative

\[
\pi(t)=
\begin{cases}
t,&t<T,\\
T+((t-T)\bmod P),&t\ge T.
\end{cases}
\tag{3}
\]

For any column satisfying (2), its entire infinite sequence is recovered from the samples at \(0,\ldots,N-1\) by evaluating at \(\pi(t)\). The transient must remain in the encoding: retaining only the \(P\)-bit cycle would lose the initial-row values at time zero when \(T>0\). This is an original mathematical specification, not a claim of completed Lean implementation.
## Why two columns matter
Use the state

\[
S_k=(u_k,v_k),\qquad
u_k(i)=R_k(i),\quad v_k(i)=R_{k+1}(i),
\quad 0\le i<N.
\tag{4}
\]

Two adjacent columns are necessary for this direct recurrence because (1) reads both \(R_k\) and \(R_{k+1}\). Equality of a single sampled bit, or of one temporal word alone, is not equality of the state needed to propagate the second-order depth recurrence.

The first implementation theorem should establish decoding for **each** component at **every** time, not merely that the stored list has the expected length. Function-valued words such as `Fin N → Bool` are a possible proof-facing representation; lists may remain the enumeration-facing representation. This design does not require a Mathlib `Fintype` instance.

The public kit already provides the list-indexed pigeonhole interface, so missing finiteness infrastructure is not the relevant bottleneck. The user-reported `pigeonhole_fin` is also accepted as baseline information, but its private declaration was not independently inspected. [Public list-indexed lemma](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryBarriers.lean#L166-L180).
## The correspondence proof
Define the successor on sample indices by

\[
\sigma(i)=
\begin{cases}
i+1,&i+1<N,\\
T,&i=N-1.
\end{cases}
\]

Then define the autonomous depth transition

\[
F(u,v)=(v,w),\qquad
w(i)=v(\sigma(i))\mathbin{\oplus}(v(i)\mathbin{\lor}u(i)).
\tag{5}
\]

The correspondence target is exactly \(F(S_k)=S_{k+1}\). For an interior index, unfold the definitions and use (1); for the last index, the update asks for the sample at time \(T+P\), and (2) replaces it by the sample at time \(T\). The wrap is **not** to zero unless \(T=0\).

The following are separate proof obligations, even if some become short arithmetic lemmas: \(N>0\); \(T<N\); \(\sigma(i)<N\); \(\pi(t)<N\); and \(\pi(t+1)=\sigma(\pi(t))\). The last identity connects the decoder to the actual time increment and helps prevent phase mistakes. These are proposed statements for the private implementation, not verified local names.

The edge cases are \(T=0\), \(P=1\), \(N=1\), and the transient-to-cycle boundary. In particular, a zero period must not be admitted merely because \(R_k(t+0)=R_k(t)\) is true: that equality imposes no restriction on an arbitrary infinite tail and cannot justify the encoding.
## Collision propagation first
Once \(F(S_k)=S_{k+1}\) is proved, a supplied collision \(S_\mu=S_\nu\) propagates by a single induction:

\[
\forall q\ge0,\qquad S_{\mu+q}=S_{\nu+q}.
\tag{6}
\]

The induction step applies the same function \(F\) to both sides and rewrites by correspondence. It needs no pigeonhole argument and no choice principle. Crucially, deterministic evolution suffices; the function need not be injective.

For comparison, the finite map is **not** generally injective. With \(T=0,P=1\), the two pair states \(((0),(1))\) and \(((1),(1))\) both map to \(((1),(0))\). Wolfram verified this finite counterexample, so backward recovery of arbitrary states would be an invalid strengthening of the forward-collision theorem.

This separation gives a clean interface: a candidate verifier consumes a proposed collision and checks its consequences; an existence theorem later supplies a collision. The verifier must not depend on the search strategy that happened to discover the candidate.
## Collision existence and decoding
There are \(2^N\) Boolean words of length \(N\), so the pair-state universe has size

\[
M=(2^N)^2=2^{2N}.
\tag{7}
\]

One can enumerate pairs of length-\(N\) words, or flatten each pair into a length-\(2N\) word. In either case, prove that every \(S_k\) occurs in the enumeration before applying the inspected `pigeonhole_gen`; the resulting indices satisfy \(\mu<\nu\le M\). [Existing pigeonhole interface](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryBarriers.lean#L166-L180).

Now combine (6) with exact decoding and put \(d=\nu-\mu>0\). The desired output is

\[
\forall k\ge\mu\;\forall t\ge0,\qquad R_{k+d}(t)=R_k(t).
\tag{8}
\]

The periods in this construction belong to different axes: \(P\) is the assumed **temporal** period of each reconstructed column; \(d\) is the derived **spatial/depth** period of the reconstruction tail. Equation (8) is conditional on (2), and even a fully proved version must not be relabeled as a theorem about the true driver without a separate applicability argument.
## A shorter support route
There is a useful original deduction for the immediate support question: the finite map (5) has a **unique predecessor of the zero pair**, although it is not injective globally. If \(F(u,v)=(0,0)\), its first component forces \(v=0\), and then its second component is \(w=u\), forcing \(u=0\). Wolfram checked the underlying Boolean identities; a word-level Lean proof still needs extensionality and correspondence.

This can bypass collision existence when the only target is a conditional non-finite-support theorem. Assume (2) and suppose the reconstructed row \(L(k)=R_k(0)\) is finitely supported beyond depth \(W\). At each fixed time \(i<N\), the public finite-propagation theorem makes the reconstructed evolution white beyond \(W+i\); therefore both words of a sufficiently deep state, for example \(S_{W+N}\), are zero. Repeatedly apply the zero-predecessor property to deduce \(S_0=(0,0)\), hence \(a=0\) after exact decoding. [Finite propagation and realization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L175-L187); [realization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L523-L562).

Thus the proposed conditional result is: a **nonzero eventually periodic boundary** has a reconstructed initial row that is not finitely supported. Nonzero is essential: the all-zero boundary reconstructs the all-zero row, so an unrestricted statement would be false. This is an original proof plan, not a compiled addition to the repository; its conclusion remains conditional on boundary periodicity.

The public library already has another route to the same kind of consequence: a nonzero finite zero-boundary start cannot have an eventually periodic depth-one column. Consequently, **if the sole purpose of the finite-state machinery is this support consequence**, it may be redundant. The generic lasso theorem remains useful only if a later obligation actually consumes its stronger, complete depth-tail conclusion. [Existing nonperiodicity theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L1274-L1303).
## The genuine-driver gap
For the period-2 sideways reduction, `u R` is an observable of the right half driven by the alternating column; `Psi R` is the uniquely forced compatible left candidate. A theorem that starts by assuming eventual periodicity of the free bits or boundary describes one class of candidate inputs. It does not prove that the actual sequence `u empty` belongs to that class. [Sideways construction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L285-L320).

The inspected public source already supplies `not_finSupp_Psi_of_eventuallyPeriodic`: eventual periodicity of `u R` implies non-finite support of `Psi R`. If route 3A intends to prove `EventuallyPeriodic (u empty)`, this existing theorem is a direct consumer. If 3A intends a different recurrence, its exact conclusion must be stated before deciding whether the new finite-state theorem is genuinely on the critical path. [Conditional absorption theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L313-L323).

A particularly dangerous substitution is to replace the genuine driver by a periodic completion of an observed prefix. The completion has periodicity by construction; it is not thereby equal to the actual driver beyond the observed interval. Likewise, a finite observer driven by an infinite external input is not automatically an autonomous finite-state system. To use an autonomous collision argument, prove closure and sufficient-state correspondence for the genuine orbit, not merely recurrence of an abstraction.

The roadmap should therefore expose a named bridge obligation: **what theorem, with what premises, allows the actual driver to enter this finite-state model?** Until that theorem is proved, the infrastructure branch remains a conditional reconstruction result. No percentage-complete estimate is justified by counting its supporting lemmas.
## The support alternative
Route 3B has a concrete existing interface: prove `Q01Gap`, then apply `CQ01Empty_of_Q01Gap`. The premise excludes finite constrained zero-boundary starts whose complemented free bits eventually have successive black gaps of 3 or 5; the actual empty-right gate is known to satisfy the corresponding gap behavior. The reduction is proved, but its general gap premise remains open. [Gap definition and implication](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30GateTrap.lean#L312-L342).[^1]

There is also a specific stop sign for a tempting renormalization route. The public gate theorem proves that the relevant initial gate is spaced but its transformed gate is **not** spaced, so the eight-column translation cannot simply be iterated under the same hypothesis. Any repeated-renormalization proof must supply a new invariant class or a different argument. [Non-iteration theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30GateTrap.lean#L287-L307).

The finite-state barriers also need their precise scope preserved. A collision in an arbitrary abstraction does not provide exact correspondence, and finite abstract ranking obstructions for all zero-boundary starts do not automatically refute a driver-specific theorem using additional coupling information. The public barrier module explicitly distinguishes these quantifiers. [Barrier scope](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryBarriers.lean#L7-L33).
## Alternative all-period routes
Route 5A is genuinely seed-specific: `SeedTraceShiftFree` states that no positive time shift of a restarted seed orbit has the same complete future center trace as an earlier restart. The public source proves an equivalence between this proposition and `Problem1`; it does **not** prove the proposition. `EdgeObservable` is a stronger open hypothesis that implies it. [Definitions and exact equivalence](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30TraceEdge.lean#L166-L208).

Route 5B uses `problem1_of_canonical_CQ`. Its premise covers every positive-period driver anchored black at time zero and containing a white value; the coupled question quantifies over finite left and right starts. The inspected canonical theorem does **not** require Problem 2. A different density-based reduction should not be imported into its statement. [Canonical all-period theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5ad29d6bfb38d6b66db72619234c7442a66eb4c0/lean/Ruliology/CellularAutomata/Rule30Coupled.lean#L320-L333).

| Route | What must actually be proved | Quantifier cost | Existing interface |
|---|---|---|---|
| 5A | `SeedTraceShiftFree` | Every transient and positive shift on the one seed orbit | Exact equivalence to `Problem1` |
| Global 5A sufficient premise | `EdgeObservable` | All finite nonzero configurations with equal infinite traces | Implication to 5A and the prize statement |
| 5B | Canonical all-period coupled premise | All canonical nonconstant periodic drivers and finite halves | Sufficient implication to `Problem1` |

These are alternatives, not mandatory stages. Waiting to attempt L2 until L1 closes is a legitimate **project policy**, but it is not a mathematical dependency: a seed-specific all-period proof can bypass `CQ01Empty` and `CQ01`. The two route interfaces are stated in the pinned source linked above.
## Wolfram verification scope
The bounded diagnostic tested the proposed encoding and transition for every Boolean boundary word with \(T\in\{0,1,2\}\) and \(P\in\{1,2,3\}\), at nine consecutive depth transitions per word. This covers 98 boundary words and 882 update checks, with zero update failures; the index-map tests also reported zero failures. These results check the specified model on a finite domain, not the private Lean implementation and not the genuine-driver bridge.

| T | P | Boundary words | Update checks | Failures |
|---:|---:|---:|---:|---:|
| 0 | 1 | 2 | 18 | 0 |
| 0 | 2 | 4 | 36 | 0 |
| 0 | 3 | 8 | 72 | 0 |
| 1 | 1 | 4 | 36 | 0 |
| 1 | 2 | 8 | 72 | 0 |
| 1 | 3 | 16 | 144 | 0 |
| 2 | 1 | 8 | 72 | 0 |
| 2 | 2 | 16 | 144 | 0 |
| 2 | 3 | 32 | 288 | 0 |

All entries in this diagnostic table come from the same Wolfram evaluation, not independent confirmations. The supplied CSV and reproducible Wolfram Language script preserve the domain and expected counts; the script is a reproducibility aid, not a Lean certificate.

An initial aggregation produced an unevaluated conjunction of Boolean lists, so that expression was **not** accepted as a pass. The corrected diagnostic flattened the individual checks and counted every result other than literal `True` as a failure. Failed syntax evaluations likewise contributed no mathematical evidence. This preserves the roadmap's instrument-failure rule: an uncomputed or truncated result is not a positive finding.

The reported Boolean tautologies and finite noninjectivity witness are separate checks with narrow conclusions. They support the algebra of the proposed transition; they do not establish all-depth correspondence in Lean, the actual driver's periodicity, `Q01Gap`, or any prize theorem.
## Acceptance gates
The next implementation milestone is a replayed correspondence theorem under explicit common-period hypotheses. Its evidence should include the exact source revision, complete theorem type, module build, and checker verdict; the main module should not be promoted merely because a helper lemma compiles. The checker accepts partial results of arbitrary theorem type, so a partial-result pass still requires a human reading of the premises.[^3]

A suitable local sequence is: exact encoding and decoding; successor-index lemmas; update correspondence; the small zero-predecessor support lemma if it serves a live target; collision propagation; and only then collision existence plus decoded depth periodicity if that stronger result has a named consumer. This ordering is a proposed implementation plan. It preserves the user-requested priority while allowing the concentration rule to stop redundant infrastructure work.

For L1, acceptance means an unconditional proof of the actual support statement, with no unproved recurrence or gap premise remaining. For L2, acceptance means a theorem of the exact official `Rule30Prize.Problem1` type, excluding every positive period with arbitrary transient, followed by the official replay and axiom checks. The kit distinguishes these official targets from arbitrary partial headlines.[^5][^3]

A failure-resistant search record should enumerate the intended repository files completely, save the full result before previewing it, record command errors and exit codes, and distinguish 'no match in this searched snapshot' from 'not present anywhere.' A shallow public checkout cannot establish absence from private history. This is an operational recommendation arising from the supplied truncation incident, not a claim that the private branch was exhaustively searched.

The decisive planning question is therefore not how many words, periods, widths, or certificates a line of work covers. It is **which named obligation becomes unconditional when that work succeeds**. If no downstream theorem consumes the result without reinstating the same open premise, log the result as infrastructure or a reduction and stop expanding that branch.

---

## References

1. [Rule30PrizeKit/lean/README.md at main · WolframInstitute/Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/README.md) - |Period 2|Reduced to Q01, a statement about the zero-boundary left half.

2. [Wolfram Rule 30 Prizes](https://www.rule30prize.org/) - ## Problem 1 Does the center column always remain non-periodic?

3. [Rule30PrizeKit/Check.lean at main · WolframInstitute/Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/Check.lean) - 3. **Axioms.** Each headline theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

4. [Rule30PrizeKit/README.md at main - WolframInstitute - GitHub](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/README.md) - 3. **Axioms.** The headline uses only `propext`, `Classical.choice` and `Quot.sound`.

5. [GitHub - WolframInstitute/Rule30PrizeKit: Reference Lean ...](https://github.com/WolframInstitute/Rule30PrizeKit) - 1. **Kernel replay.** Every constant of the module goes through the kernel again, from an environmen...

