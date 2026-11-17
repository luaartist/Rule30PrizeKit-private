import json
import time
from pathlib import Path
import modal

OUT_DIR = Path(__file__).resolve().parent
JSON_PATH = OUT_DIR / "gemma4_12agents_round2.json"
MD_PATH = OUT_DIR / "gemma4_12agents_round2.md"

SYSTEM_PROMPT = """You are an adversarial Rule 30 formal-mathematics researcher working on resolving Q (`GapForces3A`) / `CQ01Empty` in Lean 4.35.0 (`Rule30PrizeKit-private`).

EXACT DEFINITIONS:
- rule(a, b, c) = xor a (b || c).
- Anti-diagonal reconstruction:
  recon d 0 t = false
  recon d 1 t = d t
  recon d (k+2) t = xor (recon d (k+1) (t+1)) (recon d (k+1) t || recon d k t)
- Zero-boundary left half: zrow L 0 (k+1) = L (k+1), zrow L t 0 = false, zrow L (t+1) (k+1) = rule (zrow L t (k+2)) (zrow L t (k+1)) (zrow L t k).
- lam a k := recon a k 0; alt f t := if t % 2 == 0 then true else f (t / 2); Theta f := lam (alt f).
- Psi R := Theta (fun s => !u R s), where u R s := drv altCol R (2*s+1) 1 and aPsi := alt (fun s => !u empty s).
- recon aPsi k 0 = Psi empty k; RowZeroFinite a W := forall k > W, recon a k 0 = false; CQ01Empty := not FinSupp (Psi empty).
- Gap driver representation: for G : Nat -> Bool, boundary G t := if t % 2 == 0 then !(G (t / 2)) else true.
  Let emptyGate r := u empty (146 + r), sinkGate r := u empty (157 + r).
  Spaced G := forall r, G r = true -> G (r+1) = false and G (r+2) = false.
  Stage-1 renormalization transform: transform G r := xor (G (r+2)) (G (r+4)), giving recon (boundary G) (m+9) t = recon (boundary (transform G)) (m+1) t and W -> W - 8.
- VERIFIED NEW FINDING (`Sink1570`, `invariant_W16_T311_1570.json`): From t0 = 311 (s >= 155), columns 1..16 of `drv altCol empty` stay inside a closed 1,570-state sink SCC forever, where ALL {3,5} gap words of `u_empty` FORBID both '33' and '3553' forever! (Note: the unique '33' in u_empty >= 146 occurs at 151->154->157 before Sink1570 stabilizes at s >= 155.)

PROVED DEAD ENDS / FORMAL WALLS (DO NOT PROPOSE THESE AS ROUTES):
1. Wall B1 (`no_finite_abstract_ranking`, `no_finite_abstract_ranking_coupled`): No finite-state abstraction ranking or bounded DFA potential can prove Q01, CQ01, or arbitrary-cutoff T(D0) termination.
2. Wall B2 (`complete_near_wall`, `FrontierSelection.lean`): `alt_even` (`d(2s)=true`) alone is insufficient (`D := not B and C` and `f1000` give infinite 010-avoiding paths); `r[k] = d(k) xor phi_k` has unbounded memory footprint m = k/2 - 1.
3. Wall B3 (`gate31 = [3,3,3,3,3,3,3,5,5]` in `Rule30SpacingGapCounterexample`): Generic {3,5} admits 17 consecutive white row-0 cells (depths 528..544), blocking uniform 16-cell bounded-window reset on generic {3,5}. HOWEVER, `gate31` relies on six consecutive '33' pairs, which `Sink1570` ('33' & '3553' forbidden) strictly eliminates on `u_empty` for s >= 155!
4. Wall B4 (`u_empty_transform_not_spaced`): 8-column `Rule30SpacingRenormalization` (`transform G`) cannot be iterated a second time as `Spaced`, so advancing past k = 9 requires a Stage-2 renormalization specific to `transform(Sink1570)`.
5. Sub-25 (`not_periodicCenterSub25Witness`), light-cone majority loss, and spectral contraction rho(W) < 1 (`EC-DF-2` sign flip): all formally dead.

Classify your answer strictly as PROOF_SKETCH, COUNTEREXAMPLE_CANDIDATE, or UNRESOLVED_OBSTACLE, state exact quantifiers/hypotheses, and provide explicit Python/SAT/Lean-checkable claims."""

WORKER_ROLES = [
    ("Worker 1", "Stage-2 Renormalization Beyond Wall B4 (Explicit Action of transform on L_sink Motifs)"),
    ("Worker 2", "Stage-2 Column Algebra k=9..16 (Bounded Window or Exact ANF Under no-'33' and no-'3553')"),
    ("Worker 3", "Bypassing Wall B4 via Non-Spaced Stage-2 Equivalence or Parity-Locked Invariants"),
    ("Worker 4", "Testing Wall B3 After Killing gate31: Constructing or Refuting Long Row-0 White Runs in L_sink"),
    ("Worker 5", "Uniform Window Black-Forcing on L_sink ({3,5} without '33','3553') vs gate31 Mechanism"),
    ("Worker 6", "1,570-State Sink Automaton Direct Coupling to Columns k=1..12 of boundary(sinkGate)"),
    ("Worker 7", "Pathwise Charging / Entropy Budget on Non-Autonomous r[k] = d(k) xor phi_k (ENTROPY_AND_GAP_METHODS)"),
    ("Worker 8", "Refining the r[k] = d(k) xor phi_k Footprint Under 6-Step (gap 3) and 10-Step (gap 5) L_sink Blocks"),
    ("Worker 9", "Charging Each First-Occurrence / BAD5-Avoidance Constraint Against Fixed-Budget Transitions in L_sink"),
    ("Worker 10", "StrategyTests Dichotomy: Ruling Out EventuallyAllBlack(boundary G) for G in L_sink"),
    ("Worker 11", "StrategyTests Dichotomy: Ruling Out RowZeroFinite(boundary G) via zrow_fin + finite_transfer_8"),
    ("Worker 12", "Combining UnboundedRow1Black v EventuallyAllBlack with Z_odd Fixed-Point Preimages 0^inf / 1^inf"),
]

PROMPTS = [
    # Workers 1-3: Bypassing Wall B4 (Stage-2 Algebraic Renormalization on G1 = transform(G) for G in L_sink)
    """[Worker 1 - Stage-2 Renormalization Beyond Wall B4: transform(G) on L_sink Motifs]
Given G : Nat -> Bool representing black positions in s >= 157 (`sinkGate`) with gaps strictly in {3,5} and BOTH '33' and '3553' forbidden forever (`L_sink`), define G_1(r) = (transform G)(r) = xor (G(r+2)) (G(r+4)).
Task:
1. Compute the exact bit-patterns emitted by G_1(r) on the fundamental L_sink building blocks (`5`, `35`, `3535`, `55535`, `35553`). Notice how in generic {3,5} a gap-3 causes '11' in G_1 (`Wall B4`: G_1 is NOT Spaced!).
2. What exact adjacent-'1' runs and zero-gap constraints hold for G_1 when '33' and '3553' are forbidden in G? Specifically, can G_1 EVER have '111' or '11...11' close together?
3. Derive recon (boundary G_1) k t for small k = 1,2,3,4,5 (corresponding to k = 9,10,11,12,13 of boundary G) as Boolean/ANF expressions in G_1, and identify whether a shifted/folded second-stage renormalization rule exists for G_1 in L_sink that bypasses Wall B4!""",

    """[Worker 2 - Stage-2 Column Algebra k=9..16 Under L_sink]
Remember Wall B4 proves `transform G` is not `Spaced`, so `Rule30SpacingRenormalization` cannot blindly iterate a second time for `k = 9 -> 17`.
However, `u_empty` does not just satisfy `Spaced`: inside `Sink1570` (`s >= 155`), `'33'` and `'3553'` are completely banned, meaning G contains NO `1001001` (`33`) and NO `10010000100001001` (`3553`)!
Task:
1. Check whether `recon (boundary G) k t` at k = 10, 11, 12, 13, 14, 15, 16 (and parity t % 2 = 0 vs 1) collapses onto a SMALLER dependency window of G or G_1 when `'33'` and `'3553'` are forbidden (e.g., when OR-gates `1 || _ = 1` fire systematically at deterministic phases after every `3` or `5`!).
2. State an explicit Stage-2 algebraic congruence or conditional translation formula `recon (boundary G) (m + Delta) t = ...` valid at black anchor indices r where G(r)=1 or between consecutive '3' blocks!
3. Give a concrete finite test our Modal Shards 4-6 can run across all length-28 Sink1570 paths to verify your candidate identity.""",

    """[Worker 3 - Non-Spaced Stage-2 Renormalization vs Phase-Twist on G_1]
Compare `boundary(G_1)` when G has gap 3 vs gap 5 vs `3535...`:
In `boundary(G)(2r) = !G(r), boundary(G)(2r+1) = true`, Stage 1 moves depth k=1 to k=9 (`+8` steps), mapping `G` to `G_1(r) = G(r+2) xor G(r+4)`.
Task:
1. For a gap-5 stretch `G = [1,0,0,0,0,1,...]`, track what G_1 looks like (`0,0,1,0,1,...` -> isolated 010/101? Check exact bit positions!) and compute how `boundary(G_1)` drives `k = 9..16`. Note what happens when `G` is pure `5^inf` (`v(s) = (s % 5 == 0)`): we ALREADY know `5^inf` hits period-155 row-1 attractor with 010s! Track exact `k = 9..16` for `5^inf` vs `35^inf` (`10010000` period 8).
2. Does `555...` create an autonomous deterministic lane in `recon (boundary G_1) k t` while `35...` injects a localized kick? Compute the exact transfer action of `G` = `5` vs `35` on `(recon (boundary G) k t)` at `k = 9..16`, looking for a Stage-2 closure modulo a fixed offset Delta in {6, 8, 10, 12} that bypasses Wall B4!""",

    # Workers 4-6: Testing Wall B3 After Killing gate31
    """[Worker 4 - Testing Wall B3 After Killing gate31: Long White Runs on L_sink?]
In upstream `Rule30SpacingGapCounterexample.lean`, `gate31` has gap cycle `[3,3,3,3,3,3,3,5,5]` (period 31) and produces **17 consecutive white cells** (`false`) at row t=0 (`lam(boundary gate31) k = false` for k = 528..544), establishing Wall B3 against uniform 16-cell bounded-window black witnesses on generic {3,5}.
Notice `gate31` uses **six consecutive '33' overlaps**, which are IMPOSSIBLE inside `Sink1570` (`s >= 155`, `'33'` and `'3553'` forbidden forever)!
Task:
1. Analyze mathematically WHY `gate31 = 3^7 5^2` was able to cancel black forcing across 17 columns (`528..544`): which property of `'33'` (six 3s in a row -> period 3 phase alignment in G_1) caused destructive XOR interference?
2. Under `L_sink` (`no '33'`, `no '3553'`), is it STILL possible for a periodic or aperiodic L_sink word to construct long white runs >= 17 on row 0 (a `Wall B3'` replacement inside `L_sink`), OR does forbidding `'33'` and `'3553'` enforce a strictly bounded max consecutive white run on row 0 `lam (boundary G)` for all `k >= K0`?
3. Formulate explicit candidate extremal L_sink words maximizing consecutive white cells on row 0 for Shards 0-3 to test up to L = 72.""",

    """[Worker 5 - Uniform Window Black-Forcing Lemma on L_sink ({3,5} \ {'33','3553'})]
Suppose G has `{3,5}` gaps AND forbids `'33'` and `'3553'` (so EVERY `3` is flanked by `5`: `...5 3 5...`, and `55` CANNOT lie between two `3`s!). Notice that every valid L_sink word decomposes into runs of `5` (length >= 3 between separate `35...53` blocks) alternating with `3(53)^m` chains!
Task:
1. Check small reset windows at row 1 and row 0 under `L_sink`: since `'33'` is forbidden, at every `3`, `G` MUST emit `5 3 5` (13 steps of s, or `3 5 3 5` = 16 steps). Compute the exact segment of `boundary(G)` (`26` bits) and `boundary(transform G)` (`k = 9`!) determined by `5 3 5` (`G` indices `r..r+13`).
2. Does EVERY `5 3 5` or `5 5 5` motif inside `L_sink` force at least one `true` bit on row 0 inside a uniform window of width M (say M <= 32), OR force `G_1 = transform G` to trigger a known reset word (`010`, `0100`, `0101`, `011110`) at depth `k = 9` or `k <= 16`? Check explicitly whether `Wall B3'` fails or holds on L_sink!""",

    """[Worker 6 - Direct Coupling of 1,570-State Sink1570 Memory to boundary(sinkGate)]
Remember `Sink1570` (`w = 16, t0 = 311`) tracks columns `1..16` of the RIGHT half `drv altCol empty` with col-17 nondeterministic inflow `x in {0,1}`, not just a syntactic regex on `v(s)`: at every odd step `t = 2s+1`, `(par=1, c, col16..col1)` determines `v(s)` (`c=0`) and constrains future gap choices in a tight `1,570`-state graph (`173` `c=0` nodes; allowed gap counts len `1..10` = `[2,3,5,7,11,16,25,37,57,85]`).
Task:
1. Explain cleanly why pairing `Sink1570` directly (not merely `'33'/'3553'` avoidance) with finite left-column `recon` depth windows (`k = 1..K`) avoids Wall B1 when proving FINITE-HORIZON properties OR fails Wall B1 if aiming at infinite `CQ01Empty` directly. Wait: CAN `Sink1570` alone force a uniform row-0 black window bound `W_sink` (refuting Wall B3 on `Sink1570`!) even if it cannot by itself yield a finite-state ranking for `CQ01Empty` (`Wall B1`)?
2. Design the exact product graph `(sink_state, phase) -> {forced row-0 black within M steps}` to check whether `Sink1570` has a finite universal row-0 black window bound (unlike generic `{3,5}` with `gate31`).""",

    # Workers 7-9: Pathwise Charging / Budget & r[k] = d(k) xor phi_k (ENTROPY_AND_GAP_METHODS + NONTERMINAL_CLOSURE)
    """[Worker 7 - Pathwise Charging / Budget Argument Beyond Wall B1 & EC-DF-2]
In `ENTROPY_AND_GAP_METHODS.md`, prior attempts died because fixed-width transfer bounds gave constant margins while the demand grew linearly with horizon (`Wall B1` / `rigidity_shortfall_of_demand`), and spectral contraction `rho(W) < 1` had the wrong sign (`EC-DF-2`). The proposed rescue was a **pathwise charging / global budget** argument inspired by logarithmic embeddings: charge each distinguishable demand against a growing supply/budget!
Task:
1. Formulate a candidate charging / amortized potential scheme specifically on `(theta = Psi empty, u = v)` under `{3,5}` + `Sink1570` (`no '33', no '3553'`) + `RowZeroFinite(aPsi, W)` (`recon aPsi k 0 = false` for all `k > W`).
2. Explicitly test your candidate charging inequality against Wall B1 (`c7cut`: finite truncations of period-7 Ether `(0000001)^inf` or `(0011)^inf`) and against `f1000` (`gaps {4}`, `C5` `{3,4}`, `C6` `{4,5}`): WHAT prevents a counterexample from paying its charges forever in `{3,4}` / `{4,5}` that BREAKS in `{3,5} \ {'33','3553'}`?""",

    """[Worker 8 - Exploiting r[k] = d(k) xor phi_k Footprint Under L_sink]
`NONTERMINAL_CLOSURE.md` proves cleanly:
  `r[k] = recon d k 1 = d(k) xor phi_k`, where `phi_k` depends ONLY on `d(1..k-1)`, giving:
  `r[2n] = true xor phi_{2n}` (`= !phi_{2n}`, INDEPENDENT of `v(n)`!)
  `r[2n+1] = !(v n) xor phi_{2n+1}`.
Warning from `NONTERMINAL_CLOSURE.md`: `phi_k` depends on `v(0 .. k/2 - 1)` with unbounded footprint, so NO finite case split on `(r[2n], phi_{2n+1})` can work directly!
Task:
1. However, inside `L_sink`, whenever `v(n) = 1`, we ALREADY KNOW deterministically:
   `v(n+1) = 0, v(n+2) = 0` (`d(2n+1)=0, d(2n+2)=1, d(2n+3)=1, d(2n+4)=1, d(2n+5)=1, d(2n+6)=1`)!
   That pins **FOUR OR SIX consecutive bits** of `d` ahead of `2n+1` (`1 1 1 1 1` starting at `2n+2`)!
2. Compute algebraically what a forced run of five `1`s (`d[2n+2..2n+6] = 1,1,1,1,1`, gap 3) or nine `1`s (`d[2n+2..2n+10] = 1^9`, gap 5) in the UPPER driver `d` does to `recon d k t` along columns `k = 1..6` and to `phi_k` via `01^5` / `01^9` OR-gate clamping (`1 || _ = 1`)! Does OR-clamping by `d = 1^5 / 1^9` crush dependency of deep cells `phi_{2n+j}` cleanly?""",

    """[Worker 9 - Charging First-Occurrence Factors & BAD5 Exits Against L_sink Transition Budget]
Notice `StrategyTests.lean` verified on `Psi empty` (`200,000` depths) that `010` (`BAD5`) occurs `25,160` times (`gap <= 82`) and `011110` occurs `3,042` times (`gap <= 568`), while `CQ01Empty` requires infinite support of row 0 (`Psi empty`), which follows immediately if EVERY sufficiently long `L_sink` block `w` emits at least one black cell OR forces row 1 `true`.
Wait: `L_sink` has strictly lower topological entropy (`log2 lambda_sink`, where words of len 1..10 = `[2,3,5,7,11,16,25,37,57,85]`, growth `~1.53`) than general `{3,5}` (`1.618` / `1.466`).
Task:
1. Estimate the exact topological entropy of `L_sink` per s-step vs per row-0 bit (`2` bits per s-step).
2. Under `RowZeroFinite a W` (so `zrow (lam a) t k = false` for ALL `k > W + t` — ZERO entropy in the tail!), show how the light-cone entropy budget on `k <= W + t` scales vs the invariant constraints of `L_sink` (`Sink1570`). Can `RowZeroFinite(boundary sinkGate, W)` create an explicit linear/logarithmic pigeonhole contradiction in `W` with `Sink1570` + `no '33'`? Be exact about where finite truncation `c7cut` (Wall B1) is or is not ruled out!""",

    # Workers 10-12: StrategyTests Dichotomy (UnboundedRow1Black v EventuallyAllBlack) & Zero-Tail/Black-Tail Preimages
    """[Worker 10 - StrategyTests Dichotomy: Disproving EventuallyAllBlack(boundary G) Inside L_sink]
`StrategyTests.lean` (`CQ01Empty_iff_row1Black_or_blackTail`) proves:
  `CQ01Empty <-> UnboundedRow1Black aPsi OR EventuallyAllBlack aPsi`.
More generally, for ANY driver `a`, `row1_white_black_forever` proves that if `recon a (j+1) 1 = false` for all `j >= W`, then `row 0` either hits all `false` (`RowZeroFinite a W`) OR hits all `true` from some `j+1` onward (`EventuallyAllBlack a`, because one `true` on row 0 with white row 1 locks every subsequent row-0 cell to `true`!).
Task:
1. Prove (give a complete Lean-ready proof sketch!) whether `EventuallyAllBlack (boundary G)` is **unconditionally impossible** for ANY `{3,5}` gap driver `G` (or even any `Spaced G`, or `d(2s)=1` driver)! Look at what `recon d (k+2) 0 = xor (recon d (k+1) 1) (recon d (k+1) 0 || recon d k 0)` says: if `recon d k 0 = true` for all `k > W` AND `recon d (k+1) 1 = false` for all `k >= W`, what does `zrow (all 1s tail) t k` force at column `-1 = d`?! Remember Condrey (2026) Theorem 3 for `1^inf`: `1^inf` on the left forces center column constant `1^inf`, NOT `altCol` (`d(2s)=1, d(2s+1)=!v(s)`)! Check the exact 2-step identity!
2. If you can eliminate `EventuallyAllBlack` easily, then `CQ01Empty` becomes **strictly equivalent** to `UnboundedRow1Black aPsi` (single black cell on row 1, much weaker than `010`)! Write down the exact Lean lemma eliminating `EventuallyAllBlack`!""",

    """[Worker 11 - StrategyTests Dichotomy: Eliminating RowZeroFinite(boundary G, W) Under L_sink + zrow_fin]
Suppose `RowZeroFinite (boundary G) W` holds for some `W` and some `G in L_sink` (or `G = sinkGate`). By `recon_fin`:
  `recon (boundary G) k t = false` for ALL `t >= 0` and ALL `k > W + t`!
Notice this does NOT assume `010`-free on row 1 — it is the **EXACT OPPOSITE hypothesis** (`true` target negation of `CQ01Empty`): `lam (boundary G) k = false` past `W`, which in `zrow` means ALL of row 0 beyond `W` is `false`!
Furthermore, by `finite_transfer_8` (`Rule30SpacingRenormalization`), `RowZeroFinite (boundary G) (W + 8) -> RowZeroFinite (boundary (transform G)) W`.
Task:
1. Trace `zrow_fin` backwards from the diagonal frontier `k = W + t` (`recon = 0` to the right, unknown `<= W + t`)! Note that at EVERY time `t`, `recon (boundary G) (W + t) t = true` (if exact cutoff is minimal `W_last`, the leading-1 frontier marches linearly at speed `+1`: `recon d (W_last + t) t = true`!).
2.Wait: `d(2s) = true` (`altCol`) vs `RowZeroFinite d W_last`: in `Rule30ZeroBoundary.free_not_eventuallyPeriodic` (`jen_clock`), how does `W_last + t` marching linearly along `+1` interact with the `{3,5}` / `Sink1570` transitions of `G`? Can a `W_last`-supported `L = boundary G` with `lam L = row 0` stay white beyond `W` if `G in L_sink`? Explain why naive finite `W_last` bounds fail for general periodic/aperiodic `d` vs where `Sink1570` constrains `G`!""",

    """[Worker 12 - Backward Preimage of Fixed Points 0^inf / 1^inf & StrategyTests Weakest Witness (Row-1 = 1)]
Look carefully at StrategyTests Theorem B & G (`recon_row1_black_forces`):
To rule out `RowZeroFinite (boundary sinkGate) W`, we do **NOT** need the 3-cell pattern `010` (`Occurs010`, which happens only 25.1% of row-0 blacks); we ONLY need **a SINGLE `1` on row 1** (`UnboundedRow1Black`: `recon (boundary sinkGate) (j+1) 1 = true` infinitely often)! (Once `EventuallyAllBlack` is ruled out by Worker 10, `UnboundedRow1Black` is EQUIVALENT to `CQ01Empty`!).
Meanwhile, avoiding a SINGLE `1` on row 1 (`∀ j >= W, recon a (j+1) 1 = false`) means row 0 `lam a` from `W` onward must belong to `F^{-1}(0^inf)` (NOT all of `Y` which had `lambda_Y = 1.755`!!).
WAIT A SECOND: What IS `F^{-1}(0^inf)`?! Check `BAD` for a SINGLE row-1 `1` (`01?`? No: `zrow L 1 (j+1) = false`!).
Compute the **EXACT automatan / subshift `Y_black1 = { x : F(x) = 0^inf past W }`**, its entropy / periodic orbits (`Z` had `{0^inf, 1^inf, (00111)^inf}` — wait what are ALL infinite sequences `x` whose ENTIRE `F(x)` is `0^inf`?! Solve `x_{k+2} = x_{k+1} || x_k` -> ANY `x` starting with `1` MUST stay `1^inf`, and `0^inf` stays `0^inf`!! There are LITERALLY ONLY TWO SEQUENCES `0^inf` and `1^inf` in `F^{-1}(0^inf)` past `W`!).
STOP AND VERIFY THIS: If row 1 is `0^inf` past `W`, row 0 past `W` is EITHER `0^inf` OR `1^inf` (`row1_white_black_forever` proves this!).
Now explain to Shards 7-9: Why then did naive `T_W` look huge for `010` (`lambda_Y = 1.755`) whereas avoiding ANY row-1 `1` reduces row 0 directly to `0^inf` or `1^inf`? Wait — in `recon d k t`, `lam d k = false` past `W` (`RowZeroFinite d W`) ALREADY implies `recon d k 1 = false` past `W+1` (`zrow_fin`)! So ruling out `RowZeroFinite d W` IS ruling out `0^inf`! Analyze the **exact SAT/combinatorial bottleneck** between ruling out `(Row 1 = 010)` vs ruling out `(Row 0 = 0^inf)`, so we stop conflating `Occurs010`-avoidance with `RowZeroFinite`!""",
]

assert len(PROMPTS) == 12, f"Expected strictly 12 prompts, got {len(PROMPTS)}"


def main():
    t0 = time.time()
    print(f"[Gemma4] Calling Modal Gemma4SwarmModel().generate.remote with {len(PROMPTS)} prompts (<=12 budget)...")
    cls = modal.Cls.from_name("gemma4-swarm-engine", "Gemma4SwarmModel")
    raw = cls().generate.remote(
        prompts=PROMPTS,
        system_prompt=SYSTEM_PROMPT,
        max_tokens=2560,
        temperature=0.2,
        use_chat_template=True,
    )
    elapsed = round(time.time() - t0, 2)
    print(f"[Gemma4] Completed in {elapsed}s, return type={type(raw).__name__}")

    # Normalize output items carefully regardless of whether raw is dict or list
    if isinstance(raw, dict):
        items = raw.get("outputs") or raw.get("responses") or raw.get("results") or []
    elif isinstance(raw, list):
        items = raw
    else:
        items = [{"raw": repr(raw)}]

    payload = {
        "dispatched_at": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        "elapsed_sec": elapsed,
        "slot_count": len(PROMPTS),
        "max_tokens": 2560,
        "temperature": 0.2,
        "system_prompt": SYSTEM_PROMPT,
        "roles": [{"worker": w, "focus": f} for w, f in WORKER_ROLES],
        "prompts": PROMPTS,
        "raw_response": raw,
    }
    JSON_PATH.write_text(json.dumps(payload, indent=2, default=str), encoding="utf-8")

    md_lines = [
        "# Round 2 Gemma-4-26B-A4B-it Cloud Reasoning (12 Barrier-Screened Slots)",
        "",
        f"- **Model / Engine:** `gemma4-swarm-engine` (`Gemma4SwarmModel`, H100, 12/24 concurrent slots used)",
        f"- **Elapsed:** `{elapsed}s`",
        "",
    ]
    for i, (w, focus) in enumerate(WORKER_ROLES):
        resp_obj = items[i] if i < len(items) else None
        if isinstance(resp_obj, dict):
            text = resp_obj.get("text") or resp_obj.get("response") or resp_obj.get("output") or json.dumps(resp_obj, indent=2)
        else:
            text = str(resp_obj)
        md_lines += [
            f"## {w}: {focus}",
            "",
            text.strip(),
            "",
            "---",
            "",
        ]
    MD_PATH.write_text("\n".join(md_lines), encoding="utf-8")
    print(f"[Gemma4] Saved {JSON_PATH} and {MD_PATH}")


if __name__ == "__main__":
    main()
