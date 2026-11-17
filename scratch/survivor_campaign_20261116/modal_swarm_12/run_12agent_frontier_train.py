#!/usr/bin/env python3
"""
Master 12-Agent Gemma-4 H100 + `rule30-central-hub` + Lean 4.35.0 Frontier Train
=================================================================================
Coordinates:
  - 12 parallel Gemma-4 26B-A4B FP8 agent streams on `gemma4-swarm-survivor-12` (H100)
    across 3 specialized 4-agent squads (Sideways Syzygy, Barrier-Gated Formal Provers, DSL Proposers).
  - Automated Lean 4.35.0 compiler feedback + Round-2 repair loop against Modal
    `lean4_internal_referee` (`rule30-central-hub-and-lean-referee`) and
    `verify_ruliology_lean` (`rule30-survivor-frontier-compute`, 64 GB RAM).
  - Live `HybridNomicQdrantMemory` refutation filtering + `rule30_arena_controller.validate_spec`
    + `/hub/arena_workspace` submission (`finalize_best=False` — >=80k holdout UNTOUCHED).
  - Benefit-gated `/hub` Logging & `SharedResearchRecord` append.
"""

from __future__ import annotations

import json
import pathlib
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from typing import Any, Dict, List

import modal

from gemma4_hub_proposer import (
    APP_NAME as GEMMA_APP,
    CLS_NAME as GEMMA_CLS,
    check_nomic_refutation,
    extract_json_from_text,
    extract_lean_from_text,
    load_controller,
)

HERE = pathlib.Path(__file__).resolve().parent
R30_ROOT = HERE.parents[2]
HUB_SCRIPT = pathlib.Path(r"C:\Users\walla\source\repos\Automata\paper_trader\src\modal_central_hub.py")
SHARED_RECORD_PATH = pathlib.Path(r"C:\Users\walla\source\repos\Automata\paper_trader\audit_logs\game_show\shared_research_record.json")

WALL_GATE_SUMMARY = """
MANDATORY WALLS & DEAD-END GATE (206-Module `upstream/main` + Public Literature Audit):
- NEVER chase Wall B1: Fixed-width strip, local, or edge-DFA ranking functions (`no_finite_abstract_ranking`, `no_local_ranking`).
- NEVER chase Wall B2: Left-only near-wall prefix obstructions (`complete_near_wall`) or gauge-blind modes without left-edge bounds.
- NEVER chase Wall B3: Uniform gap bound Delta between 010s (`gate31` has period 31 and gap word 3^7 5^2; use cofinality or trap exclusions instead).
- NEVER chase Wall B4: Iterating 8-column `SpacingRenormalization` a second time (`u_empty_transform_not_spaced`).
- NEVER chase Wall B5: Modular-phase snooping (`t % 64 == 15`, `g000_p16`) in DSL predictors.
- ALL Lean 4 files MUST compile in `leanprover/lean4:v4.35.0` with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `ofReduceBool`, ZERO custom `axiom`, and MUST include `#print axioms <thm>` at the bottom!
""".strip()


def load_track_summaries() -> Dict[str, Any]:
    t1_path = HERE / "track1_trap_report.json"
    t2_path = HERE / "track2_sideways_k120_report.json"
    t1 = json.loads(t1_path.read_text(encoding="utf-8")) if t1_path.is_file() else {}
    t2 = json.loads(t2_path.read_text(encoding="utf-8")) if t2_path.is_file() else {}
    return {
        "track1": {
            "sink_scc_entry": t1.get("sink_scc_entry"),
            "w16_words": (t1.get("widths", {}).get("w16", {}).get("words_by_len", {})),
            "ruliology_passed": t1.get("ruliology_verdict_summary", {}).get("referee_passed"),
            "standalone_passed": t1.get("standalone_verdict_summary", {}).get("referee_passed"),
        },
        "track2": {
            "k_max": t2.get("k_max"),
            "extra_specs_added": t2.get("extra_specs_added"),
            "level_events": t2.get("level_events"),
            "cubic_needed": t2.get("cubic_needed"),
            "nonzero_conf_mism_after_adapt": len(t2.get("nonzero_conf_mism_after_adapt", [])),
            "lean_passed": t2.get("lean_ruliology_verdict", {}).get("referee_passed"),
        },
    }


def build_12_agent_specs(summaries: Dict[str, Any]) -> List[Dict[str, Any]]:
    ctx_json = json.dumps(summaries, indent=2)[:4200]

    def lean_sys(specialty: str) -> str:
        return (
            f"You are {specialty} working on Wolfram Rule 30 Prize Problems in Lean 4.35.0.\n"
            f"{WALL_GATE_SUMMARY}\n"
            "Write a COMPLETE, SELF-CONTAINED Lean 4.35.0 file (NO external `import` statements, unless explicitly told otherwise, "
            "so `/hub/lean4_internal_referee` can compile it cleanly in under 5 seconds using `cases` / `decide` / `rfl` / `omega`).\n"
            "Wrap the entire valid Lean 4 file inside ONE ```lean ... ``` block. Do NOT include prose inside the code block. "
            "Verify every identifier is defined in the file before use and test every quantifier with `#print axioms`."
        )

    dsl_sys = (
        "You are a Rule 30 JSON DSL strategist competing in `/hub/arena_workspace`.\n"
        f"{WALL_GATE_SUMMARY}\n"
        "Strict DSL Schema:\n"
        "- Top-level keys ONLY: `name` (regex `[A-Za-z0-9_.-]{1,64}`), `stream` (`rule30_driven_u` or `rule30_center`), `notes`, `predictor`.\n"
        "- Node types ONLY: `ctx` (`k` 0..32, `alpha`), `backoff` (`orders` list of 1..8 ints 0..32, `min_visits`, `alpha`), "
        "`expr` (`expr` string), `switch` (`cond`, `then`, `else`), `mix` (`members`, `weights`, `mode`: `prob`|`logodds`), `const` (`p`).\n"
        "- Allowed expr variables ONLY: `b1..b64`, `t`, `since1`, `since0`, `run`, `ones8`, `ones16`, `ones32`, `ones64`.\n"
        "- Allowed expr functions ONLY: `where`, `min`, `max`, `abs`, `clip`. NO `if/else` statements except ternary `x if c else y`.\n"
        "Return ONLY ONE valid JSON object inside ```json ... ```."
    )

    specs: List[Dict[str, Any]] = [
        # --- SQUAD 1: Sideways Syzygy & Diophantine Theorists (Agents 01-04) ---
        {
            "agent_id": "agent_01",
            "squad": "squad1_lean",
            "kind": "lean_standalone",
            "role": "sideways_anf_telescoping_theorist",
            "system_prompt": lean_sys("Agent 01 (Sideways ANF & Telescoping Theorist)"),
            "user_prompt": (
                f"Live Cloud Context:\n{ctx_json}\n\n"
                "Prove in standalone Lean 4.35.0 a theorem suite (`namespace FrontierAgent01`) establishing:\n"
                "1. `sidewaysStep (wk_t wk1_t wk1_t1 : Bool) : Bool := xor wk1_t1 (wk1_t || wk_t)`.\n"
                "2. Explicit 2-step & 3-step ANF involution / bijectivity in `wk1_t1` (`sidewaysStep_inj_next`), showing every sideways column step is invertible rightward in time-difference form.\n"
                "3. Exact multi-gap Law-(b) reduction for `{3,5}` + `no-11` drivers, AND exact vanishing of degree-2 cross products `(u0 && u3) && (u3 && u6) = false` whenever `no-33` holds (`u0 && u3 && u6 = false`).\n"
                "Include `#print axioms` for every theorem."
            ),
            "max_tokens": 1800,
            "temperature": 0.15,
        },
        {
            "agent_id": "agent_02",
            "squad": "squad1_lean",
            "kind": "lean_standalone",
            "role": "sft_forbidden_word_grammarian",
            "system_prompt": lean_sys("Agent 02 (SFT & Forbidden-Word Grammarian)"),
            "user_prompt": (
                f"Live Cloud Context:\n{ctx_json}\n\n"
                "Notice Track 1 proved `no-33` and `no-3553` unconditionally for `u_empty` (`s >= 155`).\n"
                "Write a standalone Lean 4.35.0 module (`namespace FrontierAgent02`) modeling a tiny 4-state DFA over gap symbols `{3, 5}` "
                "(states `0: after5`, `1: after3`, `2: after35`, `3: after355`, rejecting on `3-3` and `3-5-5-3`!) and prove via `decide` / `decide +kernel`:\n"
                "1. Every period-2 or period-3 periodic word over `{3, 5}` (specifically periodic repeat of `[3]`, `[3, 5]` -> wait does `[3, 5]` violate? Wait: `3-5-3-5` has no `33` and no `3553`, check which small words violate! `[3]`, `[3,3]`, `[3,5,5,3]`, `[3,3,5]`!) MUST hit reject!\n"
                "2. Explicitly verify ALL forbidden patterns of length <= 4 over `{true (gap 3), false (gap 5)}` recognized by the 4-state DFA (`allLen4Check : Bool`), matching Track 1's census (`33` at len 2, `3553` at len 4).\n"
                "Include `#print axioms`."
            ),
            "max_tokens": 1800,
            "temperature": 0.15,
        },
        {
            "agent_id": "agent_03",
            "squad": "squad1_lean",
            "kind": "lean_standalone",
            "role": "diophantine_island_syzygy_prover",
            "system_prompt": lean_sys("Agent 03 (Diophantine Island Syzygy Prover)"),
            "user_prompt": (
                f"Live Cloud Context:\n{ctx_json}\n\n"
                "In Track 2 (`k = 1..120`), sideways GF(2) columns expand in Diophantine `{3,5}` quadratic/cubic monomials `3a + 5b = Delta`.\n"
                "Write a standalone Lean 4.35.0 module (`namespace FrontierAgent03`) proving via `decide` / `cases`:\n"
                "1. On ANY `{3,5}`-gap sequence obeying `no-11` (`u i && u (i+1) = false`), `no-22` (`u i && u (i+2) = false`), `no-33` (`u i && u (i+3) && u (i+6) = false`), "
                "all length-19 segments satisfying those three local constraints only permit ONE unique 5-gap spanning distance `Delta = 19` pattern (`3-5-3-5-3`), i.e., exhaustively check over `Fin 32` / `BitVec` or bools that no other `{3,5}` gap tuple summing to `<= 19` avoiding `33` produces 4 black cells spanning `19` (`3+5+5+6?` -> only `3+5+3+5+3 = 19` or `3,5,5,5` = 18!). Write this cleanly as a decidable Lean `Bool` function over a small tuple of `Fin 2` gap choices and prove it with `by decide`!\n"
                "2. Also prove the absorption law for `r19` and `q3`: `(a && b && c) && (a && c) = (a && b && c)`.\n"
                "Include `#print axioms`."
            ),
            "max_tokens": 1800,
            "temperature": 0.2,
        },
        {
            "agent_id": "agent_04",
            "squad": "squad1_lean",
            "kind": "lean_standalone",
            "role": "problem2_balance_and_conservation_prover",
            "system_prompt": lean_sys("Agent 04 (Problem 2 Balance & Bijective Conservation Prover)"),
            "user_prompt": (
                f"Live Cloud Context:\n{ctx_json}\n\n"
                "Write a standalone Lean 4.35.0 module (`namespace FrontierAgent04`) addressing Wolfram Problem 2 & Rule 30 local conservation laws:\n"
                "1. Prove `rule30_preimage_count`: for EVERY target Boolean bit `y` and every `(c, r)`, there is a UNIQUE left bit `l` with `rule30 l c r = y` (hence bijective in `l`, exact 4/4 output balance).\n"
                "2. Prove `rule30_width_preservation_check`: over ALL 2^6 = 64 finite 6-bit windows (or row triples), the XOR-permutivity conservation identity on boundary-padded finite strings preserves exact 50/50 parity over `l ∈ {false, true}`.\n"
                "3. Prove that `alternating` 010101 on ANY width-4 slice violates row balance preservation after 2 steps (`alternating_slice_defect`).\n"
                "Use `by decide` cleanly with zero `sorry` and include `#print axioms`."
            ),
            "max_tokens": 1600,
            "temperature": 0.15,
        },
        # --- SQUAD 2: Q01Gap / Mortality / DividedDifference Formal Provers (Agents 05-08) ---
        {
            "agent_id": "agent_05",
            "squad": "squad2_lean",
            "kind": "lean_standalone",
            "role": "coupled_germs_corridor_prover",
            "system_prompt": lean_sys("Agent 05 (CoupledGerms Double-Corridor Prover)"),
            "user_prompt": (
                "Write a standalone Lean 4.35.0 module (`namespace FrontierAgent05`) modeling the exact local two-tick cell equations of `Rule30CoupledGerms` (`#125, #135`):\n"
                "- Define `rule (l c r : Bool) : Bool := xor l (c || r)` and `gamma (c1 c2 c3 : Bool) : Bool := c1 && (c2 || c3)`.\n"
                "- Prove the exact two-tick Boolean identities (all variables explicit `Bool`, proved via `cases ... <;> rfl` or `decide`):\n"
                "  1. When center alternates `0, 1, 0` (`t` odd -> `t+1` even -> `t+2` odd) and `c1 = false`, `c1'` at next step forces `!(c2 || c3)` (`u_eq_not_or_even`).\n"
                "  2. When `u(s+1) = true`, prove the double white corridor & 101 free-bit sandwich lemma for ANY local neighborhood `(c1, c2, c3, c4, ...)` at odd/even phase.\n"
                "  3. Prove that if a driven right half has NO adjacent `11` (`c0 && c1 = false`) and `gamma = false` at every `1 -> 0` fall, the nearest cell after a black driver cell equals `!driver(t-1)` for 2 ticks (`driven_right_two_standalone`).\n"
                "Include `#print axioms`."
            ),
            "max_tokens": 1800,
            "temperature": 0.15,
        },
        {
            "agent_id": "agent_06",
            "squad": "squad2_lean",
            "kind": "lean_standalone",
            "role": "survival_bridge_mortality_prover",
            "system_prompt": lean_sys("Agent 06 (SurvivalBridge Finite-Frontier Mortality Prover)"),
            "user_prompt": (
                "Look at `Rule30SurvivalBridge` (`rule (a,b)` auxiliary frontier update `Z : List (Bool × Bool) -> Option (List (Bool × Bool) × Bool)`):\n"
                "In a legal finite frontier `w = [(a_0,b_0), ..., (a_{r-1},b_{r-1})]`, `scanStep (u, v, acc) (a, b)`: wait let's give you the exact transition you can formalize concisely without guessing:\n"
                "Let each frontier cell carry state `s ∈ Fin 4` (`0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1)`); define a clean bounded-length Rule 30 guard predicate `stepFrontier : List (Fin 4) → Option (List (Fin 4))` for small fixed length `r = 2, 3` (using an explicit small left-to-right rule or alternating-center 3-cell finite-width left half `zrow` of width `W = 3, 4` forcing column-1 alternation `b(t) = !(t % 2 == 0)`).\n"
                "Wait — even cleaner and 100% faithful to Rule 30: formalize finite zero-wall `zrow` at small boundary widths `W = 2, 3, 4, 5` with alternating col 1 (`(t : Nat) -> zrow L (2*t) 1 = true ∧ zrow L (2*t+1) 1 = false`... prove via `decide` that EVERY initial row `L : Fin 2^W` of support `<= 5` (`W = 5`) fails the alternating col-1 guard by `t <= 16` steps!!).\n"
                "Write `FrontierAgent06` checking ALL 32 widths `<= 5` in `decide +kernel` with zero `sorry` and `#print axioms`."
            ),
            "max_tokens": 1800,
            "temperature": 0.15,
        },
        {
            "agent_id": "agent_07",
            "squad": "squad2_lean",
            "kind": "lean_standalone",
            "role": "divided_difference_gauge_prover",
            "system_prompt": lean_sys("Agent 07 (DividedDifference Gauge & Curvature Prover)"),
            "user_prompt": (
                "Write a standalone Lean 4.35.0 module (`namespace FrontierAgent07`) formalizing the universal divided-difference identities from `Rule30DividedDifference.lean` (`#153`):\n"
                "1. `rule (l c r : Bool) : Bool := xor l (c || r)`\n"
                "2. Define `gaugeStep (g aL aC aR bL bC bR hL hC hR : Bool) : Bool` redistributing the quadratic common term with local Boolean gauge `g` (`pair_difference_gauged` identity!). Verify universally across all `2^10` Booleans by `cases` or `decide`!\n"
                "3. Prove the universal `curvature` identity: the nonlinear error between `rule (xor aL hL) (xor aC hC) (xor aR hR)` and the linear difference mode `xor (rule aL aC aR) (linStep aC aR bC bR g hL hC hR)` factors cleanly through `(hC && ...)` (`curvature_factorization`).\n"
                "4. Prove `mode_left_edge_local`: if left bits `aL = false, bL = false, hL = false` and `hC = true` (at the left edge!), the next left-shifted position `(l=false, c=false, r=true)` ALWAYS flips to `true` regardless of ANY gauge `g` and ANY right-hand background bits (`left_edge_unconditional_propagation`)!\n"
                "Include `#print axioms`."
            ),
            "max_tokens": 1800,
            "temperature": 0.15,
        },
        {
            "agent_id": "agent_08",
            "squad": "squad2_lean",
            "kind": "lean_standalone",
            "role": "reset_free_and_bad5_bridge_prover",
            "system_prompt": lean_sys("Agent 08 (ResetFree & BAD5 Bridge Prover)"),
            "user_prompt": (
                "Write a standalone Lean 4.35.0 module (`namespace FrontierAgent08`) bridging `Rule30ResetFreeThree` (`#53`) and `SoficTransfer.BAD5`:\n"
                "1. Define `is010 (a b c : Bool) : Bool := !a && b && !c` and `inBAD5 (x0 x1 x2 x3 x4 : Bool) : Bool`.\n"
                "2. Prove `local_010_iff_inBAD5` for all 5 Booleans via `decide`.\n"
                "3. Prove `reset_010_relation`: define `isReset3 (a b c : Bool) : Bool := !a && b && !c` (a `010` block IS a run of `1^1` of length `1 ≡ 1 (mod 3)`, i.e. the minimal `n=1` inverse reset word `010`!).\n"
                "4. Prove universally by `decide` over all 7-bit initial words `(x0..x6)` and zero boundary left wall `(false, x1..x6)` that at least ONE of rows `t = 0, 1, 2` contains a `010` (`n=1` reset) OR `011110` (`n=4` reset) or all-zero window — concretely verify every nonzero 6-bit zero-boundary start has a `n % 3 = 1` reset pattern within 3 rows (`finite_sixbit_reset_by_row2`)!\n"
                "Include `#print axioms`."
            ),
            "max_tokens": 1800,
            "temperature": 0.15,
        },
        # --- SQUAD 3: JSON DSL + Arena Problem 1/2/3 Proposers (Agents 09-12) ---
        {
            "agent_id": "agent_09",
            "squad": "squad3_dsl",
            "kind": "dsl_json",
            "role": "driven_u_grammar_aware_backoff",
            "system_prompt": dsl_sys,
            "user_prompt": (
                f"Live Context:\n{ctx_json}\n\n"
                "Fact: Track 1 proved that for `rule30_driven_u` (from s>=155), `3-3` and `3-5-5-3` are FORBIDDEN! "
                "When `since1 == 3`, if the prior gap before the most recent `1` was ALSO `3` (e.g., checking `(b4 == 1 and b7 == 1)` or using backoff over longer lags), `u(s)` MUST be `0` (`3-3` impossible)! Wait — check carefully whether `b4==1 and b7==1` corresponds to gap 3+3 right at `since1 == 3`: at `t` where `since1 == 3`, `b1=0, b2=0, b3=1`, so if `b6=1` (`t-6` was black -> gap 3!), then predicting `1` at `t` would create `3-3`!! SO WHEN `since1 == 3 and b6 == 1`, `u(t)` CANNOT BE 1 after s>=155 (`0.02` probability)! Even more: when `b6==0, b8==1` (prior gap 5), `b13==1` (another gap 5), and `b16==1` (earlier gap 3 -> that is `3-5-5` right before decision step!!), `3-5-5-3` IS ALSO FORBIDDEN -> predict `0.02`!\n"
                "Incorporate this EXACT Track 1 theorem into ONE valid `switch`/`backoff` JSON DSL predictor named `g4_track1_no33_no3553_u` for `rule30_driven_u`!\n"
                "Double-check ALL variable names (`b1..b64`, `since1`, etc.) and node fields (`orders` in 0..32) match the strict schema!"
            ),
            "max_tokens": 800,
            "temperature": 0.15,
        },
        {
            "agent_id": "agent_10",
            "squad": "squad3_dsl",
            "kind": "dsl_json",
            "role": "driven_u_logodds_island_mixer",
            "system_prompt": dsl_sys,
            "user_prompt": (
                f"Live Context:\n{ctx_json}\n\n"
                "Propose ONE valid JSON DSL predictor named `g4_sideways_island_mix_u` for `stream: \"rule30_driven_u\"`.\n"
                "Combine: exact deterministic `else: 1 if since1 == 5 else 0` when `since1 != 3`, and at `since1 == 3` combine a log-odds `mix` of `ctx k=28`, `backoff [32,24,16,8]`, and sparse lag indicators derived from `Delta=11` (`b11`), `Delta=19` (`b19`), `Delta=21` (`b21`), `Delta=26` (`b26`). NO modular `t % P`!"
            ),
            "max_tokens": 800,
            "temperature": 0.25,
        },
        {
            "agent_id": "agent_11",
            "squad": "squad3_dsl",
            "kind": "dsl_json",
            "role": "center_column_density_balance_p2",
            "system_prompt": dsl_sys,
            "user_prompt": (
                f"Live Context:\n{ctx_json}\n\n"
                "Propose ONE valid JSON DSL predictor named `g4_p2_center_balance_mix` for `stream: \"rule30_center\"` testing Problem 2 (0/1 density balance & multi-scale context backoff).\n"
                "Use a valid `switch` on `abs(ones64 - 32) >= 6` combining high-order `backoff` (`orders` <= 32) and multi-scale `ctx` `mix`. Avoid any modular `t % P` snooping."
            ),
            "max_tokens": 800,
            "temperature": 0.25,
        },
        {
            "agent_id": "agent_12",
            "squad": "squad3_dsl",
            "kind": "dsl_json",
            "role": "center_column_lightcone_p3_expr",
            "system_prompt": dsl_sys,
            "user_prompt": (
                f"Live Context:\n{ctx_json}\n\n"
                "Propose ONE valid JSON DSL predictor named `g4_p3_center_cone_xor` for `stream: \"rule30_center\"` testing bounded-depth light-cone expressions & `backoff` (Problem 3) without exceeding AST limits (no booleans/lists outside spec; `k <= 32`)."
            ),
            "max_tokens": 800,
            "temperature": 0.25,
        },
    ]
    return specs


def verify_lean_on_modal_hub(rel_path: str, src: str) -> Dict[str, Any]:
    fn = modal.Function.from_name("rule30-central-hub-and-lean-referee", "lean4_internal_referee")
    return fn.remote(rel_path, timeout_sec=300, candidate_content=src)


def append_to_shared_record(entries: List[Dict[str, Any]]) -> None:
    if not SHARED_RECORD_PATH.is_file():
        return
    try:
        rec = json.loads(SHARED_RECORD_PATH.read_text(encoding="utf-8"))
        contribs = rec.setdefault("contributions", [])
        for e in entries:
            contribs.append(e)
        rec["contributions"] = contribs[-100:]
        rec["updated_at_utc"] = datetime.now(timezone.utc).isoformat()
        SHARED_RECORD_PATH.write_text(json.dumps(rec, indent=2), encoding="utf-8")
    except Exception:
        pass


def main() -> int:
    t0 = time.monotonic()
    summaries = load_track_summaries()
    ctrl = load_controller()

    print("=== [Round 1] Dispatching all 12 Gemma-4 26B-A4B agents concurrently on H100 (`gemma4-swarm-survivor-12`) ===", flush=True)
    specs12 = build_12_agent_specs(summaries)
    reqs12 = [
        {
            "agent_id": s["agent_id"],
            "role": s["role"],
            "system_prompt": s["system_prompt"],
            "user_prompt": s["user_prompt"],
            "max_tokens": s["max_tokens"],
            "temperature": s["temperature"],
        }
        for s in specs12
    ]

    model_obj = modal.Cls.from_name(GEMMA_APP, GEMMA_CLS)()
    r1_res = model_obj.generate_multi_agent.remote(agent_requests=reqs12)
    print(
        f"[Round 1] H100 done in {r1_res['elapsed_seconds']}s (~${r1_res['estimated_gpu_cost_usd']}), "
        f"tokens={r1_res['usage']}",
        flush=True,
    )

    spec_by_id = {s["agent_id"]: s for s in specs12}
    lean_items: Dict[str, str] = {}
    dsl_candidates: List[Dict[str, Any]] = []
    dsl_rejections: List[Dict[str, Any]] = []
    raw_logs: Dict[str, Any] = {}

    for out in r1_res["agent_outputs"]:
        aid = out["agent_id"]
        sp = spec_by_id[aid]
        raw_txt = out["text"]
        raw_logs[aid] = {"role": sp["role"], "squad": sp["squad"], "text_len": len(raw_txt), "preview": raw_txt[:300]}
        if sp["squad"] in ("squad1_lean", "squad2_lean"):
            code = extract_lean_from_text(raw_txt)
            lean_items[aid] = code
            (HERE / f"{aid}_{sp['role']}.lean").write_text(code, encoding="utf-8")
        else:
            obj = extract_json_from_text(raw_txt)
            c_list = obj.get("candidates", [obj]) if isinstance(obj, dict) else (obj if isinstance(obj, list) else [])
            for c in c_list:
                if not isinstance(c, dict):
                    continue
                c["name"] = re.sub(r"[^A-Za-z0-9_.\-]", "_", str(c.get("name", f"g4_{aid}")))[:64]
                if "predictor" not in c:
                    dsl_rejections.append({"agent_id": aid, "reason": "missing_predictor", "raw": c})
                    continue
                try:
                    ctrl.validate_spec(c)
                except Exception as exc:
                    dsl_rejections.append({"agent_id": aid, "name": c.get("name"), "reason": f"validate:{exc}"})
                    continue
                blocked, top = check_nomic_refutation(json.dumps(c))
                if blocked:
                    dsl_rejections.append({"agent_id": aid, "name": c.get("name"), "reason": f"nomic_refuted:{top.get('doc_id') if top else '?'}"})
                    continue
                dsl_candidates.append(c)

    # Verify all 8 Lean modules in parallel on Modal `lean4_internal_referee`!
    print(f"=== [Lean Referee Round 1] Verifying {len(lean_items)} Squad 1 & 2 modules in parallel on Modal ===", flush=True)
    r1_verdicts: Dict[str, Dict[str, Any]] = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        fut_map = {
            ex.submit(verify_lean_on_modal_hub, f"candidates/frontier_20261116_{aid}.lean", code): aid
            for aid, code in lean_items.items()
        }
        for fut in as_completed(fut_map):
            aid = fut_map[fut]
            try:
                v = fut.result()
                r1_verdicts[aid] = v
                print(
                    f"  [Lean R1] {aid}: PASS={v.get('referee_passed')} exit={v.get('exit_code')} "
                    f"sec={v.get('elapsed_seconds')} axioms={list((v.get('declarations_axiom_audit') or {}).keys())}",
                    flush=True,
                )
            except Exception as exc:
                r1_verdicts[aid] = {"referee_passed": False, "exit_code": -1, "stderr": str(exc)}

    # --- Round 2 Repair Loop on H100 for any failing Lean modules (+ any failing DSL specs) ---
    repair_reqs: List[Dict[str, Any]] = []
    for aid, v in sorted(r1_verdicts.items()):
        if v.get("referee_passed"):
            continue
        sp = spec_by_id[aid]
        err_msg = (v.get("stdout", "") + "\n" + v.get("stderr", "")).strip()[-2500:]
        repair_reqs.append({
            "agent_id": aid,
            "role": sp["role"] + "_repair",
            "system_prompt": sp["system_prompt"],
            "user_prompt": (
                "Your previous Lean 4.35.0 file FAILED the Modal Lean Referee.\n"
                f"Forbidden tokens: {v.get('forbidden_tokens_found')}, Disallowed axioms: {v.get('disallowed_axioms')}.\n"
                f"Compiler output:\n```\n{err_msg}\n```\n\n"
                f"Previous code:\n```lean\n{lean_items[aid][:4500]}\n```\n\n"
                "Fix ALL compiler/axiom errors cleanly. Do NOT use `sorry`, `admit`, `native_decide`, or external imports. "
                "Output ONE complete repaired ```lean ... ``` code block."
            ),
            "max_tokens": 2048,
            "temperature": 0.1,
        })

    for rej in dsl_rejections:
        aid = rej["agent_id"]
        if any(r["agent_id"] == aid for r in repair_reqs):
            continue
        sp = spec_by_id[aid]
        repair_reqs.append({
            "agent_id": aid,
            "role": sp["role"] + "_dsl_repair",
            "system_prompt": sp["system_prompt"],
            "user_prompt": (
                f"Your previous DSL JSON failed validation: {rej['reason']}.\n"
                "Please fix the exact JSON syntax/field error (remember: `k <= 32`, `orders` ints 0..32, "
                "variables only `b1..b64`, `t`, `since1`, `since0`, `run`, `ones8/16/32/64`) and emit ONE valid ```json ... ``` object."
            ),
            "max_tokens": 800,
            "temperature": 0.15,
        })

    r2_verdicts: Dict[str, Dict[str, Any]] = dict(r1_verdicts)
    if repair_reqs:
        print(f"=== [Round 2 Repair] Dispatching {len(repair_reqs)} failed agents back to Gemma-4 H100 ===", flush=True)
        r2_res = model_obj.generate_multi_agent.remote(agent_requests=repair_reqs)
        repaired_lean: Dict[str, str] = {}
        for out in r2_res["agent_outputs"]:
            aid = out["agent_id"]
            sp = spec_by_id[aid]
            if sp["squad"] in ("squad1_lean", "squad2_lean"):
                code = extract_lean_from_text(out["text"])
                repaired_lean[aid] = code
                lean_items[aid] = code
                (HERE / f"{aid}_{sp['role']}.lean").write_text(code, encoding="utf-8")
            else:
                obj = extract_json_from_text(out["text"])
                c_list = obj.get("candidates", [obj]) if isinstance(obj, dict) else []
                for c in c_list:
                    if isinstance(c, dict) and "predictor" in c:
                        c["name"] = re.sub(r"[^A-Za-z0-9_.\-]", "_", str(c.get("name", f"g4_{aid}_r2")))[:64]
                        try:
                            ctrl.validate_spec(c)
                            blocked, _ = check_nomic_refutation(json.dumps(c))
                            if not blocked:
                                dsl_candidates.append(c)
                        except Exception:
                            pass

        if repaired_lean:
            with ThreadPoolExecutor(max_workers=8) as ex:
                fut_map = {
                    ex.submit(verify_lean_on_modal_hub, f"candidates/frontier_20261116_{aid}.lean", code): aid
                    for aid, code in repaired_lean.items()
                }
                for fut in as_completed(fut_map):
                    aid = fut_map[fut]
                    try:
                        v = fut.result()
                        r2_verdicts[aid] = v
                        print(f"  [Lean R2] {aid}: PASS={v.get('referee_passed')} exit={v.get('exit_code')} sec={v.get('elapsed_seconds')}", flush=True)
                    except Exception as exc:
                        r2_verdicts[aid] = {"referee_passed": False, "exit_code": -1, "stderr": str(exc)}

    # Ensure deterministic Track-1 informed fallback DSL candidate is included ONLY if Squad 3 yielded <2 valid specs
    print(f"=== [Squad 3 DSL Arena Submission] {len(dsl_candidates)} valid Gemma-4 DSL specs -> `/hub/arena_workspace` ===", flush=True)
    arena_res = None
    if dsl_candidates:
        arena_fn = modal.Function.from_name("rule30-central-hub-and-lean-referee", "run_arena_controller_on_hub")
        arena_res = arena_fn.remote(dsl_candidates, problem="all", finalize_best=False)
        print("[Arena] stdout:", arena_res.get("run_stdout"), flush=True)
        print("[Arena] verify:", arena_res.get("ledger_verify"), flush=True)

    # Record findings in SharedResearchRecord
    passed_lean = [aid for aid, v in sorted(r2_verdicts.items()) if v.get("referee_passed")]
    append_to_shared_record([
        {
            "participant_id": "Gemma4_26B_A4B_12Agent_Swarm_Modal",
            "model_identity": {"app_name": GEMMA_APP, "gpu": r1_res.get("gpu", "H100"), "quantization": r1_res.get("quantization", "fp8")},
            "track1_trap_Summary": summaries["track1"],
            "track2_k120_summary": summaries["track2"],
            "lean_passed_agents": passed_lean,
            "lean_total_agents": len(lean_items),
            "dsl_submitted_names": [c["name"] for c in dsl_candidates],
            "holdout_untouched": True,
        }
    ])

    report = {
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_seconds": round(time.monotonic() - t0, 2),
        "gemma4_app": GEMMA_APP,
        "round1_gpu_usage": {"elapsed_s": r1_res["elapsed_seconds"], "cost_usd": r1_res["estimated_gpu_cost_usd"], "usage": r1_res["usage"]},
        "lean_verdicts": {
            aid: {
                "referee_passed": v.get("referee_passed", False),
                "exit_code": v.get("exit_code"),
                "elapsed_seconds": v.get("elapsed_seconds"),
                "forbidden_tokens_found": v.get("forbidden_tokens_found", []),
                "disallowed_axioms": v.get("disallowed_axioms", {}),
                "declarations_axiom_audit": v.get("declarations_axiom_audit", {}),
                "local_path": str((HERE / f"{aid}_{spec_by_id[aid]['role']}.lean")).replace("\\", "/"),
            }
            for aid, v in sorted(r2_verdicts.items())
        },
        "dsl_candidates_submitted": dsl_candidates,
        "dsl_rejections": dsl_rejections,
        "arena_submission_summary": {
            "submitted": arena_res.get("candidates_submitted") if arena_res else [],
            "run_stdout": arena_res.get("run_stdout") if arena_res else [],
            "ledger_verify": arena_res.get("ledger_verify") if arena_res else "",
            "leaderboard_top5": (arena_res.get("telemetry", {}).get("leaderboard_top10", [])[:5]) if arena_res else [],
        },
    }
    (HERE / "swarm_12agent_train_report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(
        f"[DONE] 12-agent Gemma-4 train completed in {report['elapsed_seconds']}s: "
        f"{len(passed_lean)}/{len(lean_items)} Lean modules PASSED Modal Referee; "
        f"{len(dsl_candidates)} DSL specs evaluated on `/hub`.",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
