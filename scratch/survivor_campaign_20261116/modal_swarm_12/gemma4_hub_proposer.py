#!/usr/bin/env python3
"""
Gemma-4 26B-A4B Modal Proposer & 12-Agent Bridge (`gemma4-swarm-survivor-12`)
=============================================================================
1. Implements the `evolve_core.call_model` subprocess contract (`--cli-adapter`)
   reading `stdin`, invoking `gemma4-swarm-survivor-12` on Modal H100, filtering
   via `rule30_arena_controller.validate_spec` + `HybridNomicQdrantMemory`
   refutation gate, emitting `MODEL_META` on `stderr`, and printing
   `{"candidates": [...]}` on `stdout`.
2. Exposes `call_12_agents_h100(agent_requests)` and extraction helpers for
   `run_12agent_frontier_train.py`.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import pathlib
import re
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

APP_NAME = "gemma4-swarm-survivor-12"
CLS_NAME = "Gemma4SwarmModel"
HERE = pathlib.Path(__file__).resolve().parent
R30_ROOT = HERE.parents[2] if len(HERE.parents) > 2 else pathlib.Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private")
CONTROLLER_PATH = R30_ROOT / "scratch" / "artifact_imports" / "rule30_arena_controller.py"
NOMIC_TOOL_PATH = pathlib.Path(r"C:\Users\walla\source\repos\Automata\tools\nomic_qdrant_memory.py")
NOMIC_DB_DIR = pathlib.Path(r"C:\Users\walla\source\repos\Automata\paper_trader\audit_logs\game_show\nomic_db")


def load_controller():
    spec = importlib.util.spec_from_file_location("rule30_arena_controller", str(CONTROLLER_PATH))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def check_nomic_refutation(text: str, cosine_threshold: float = 0.87) -> Tuple[bool, Optional[Dict[str, Any]]]:
    """Return `(is_blocked_near_refuted, nearest_match_info)` using `HybridNomicQdrantMemory`."""
    if not (NOMIC_TOOL_PATH.is_file() and (NOMIC_DB_DIR / "nomic_records.jsonl").is_file()):
        return False, None
    try:
        spec = importlib.util.spec_from_file_location("nomic_qdrant_memory", str(NOMIC_TOOL_PATH))
        nqm = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(nqm)
        mem = nqm.HybridNomicQdrantMemory(db_dir=NOMIC_DB_DIR)
        res = mem.search_in_process_mmap(text, top_k=3)
        hits = res.get("results", []) or res.get("top_results", [])
        if not hits:
            return False, None
        top = hits[0]
        cat = str(top.get("category", ""))
        ep = str(top.get("epistemic_status", ""))
        sim = float(top.get("mrl_128d_cosine_similarity", top.get("score", 0.0)))
        blocked = ("refut" in cat.lower() or "REFUTED" in ep) and (sim >= cosine_threshold)
        return blocked, top
    except Exception:
        return False, None


def extract_json_from_text(text: str) -> Optional[Any]:
    """Extract the first valid JSON object/array from model output (strips ```json fences)."""
    if not text:
        return None
    fences = re.findall(r"```(?:json)?\s*(.*?)```", text, flags=re.DOTALL | re.IGNORECASE)
    candidates = fences + [text]
    dec = json.JSONDecoder()
    for block in candidates:
        for idx, ch in enumerate(block):
            if ch in "{[":
                try:
                    obj, _ = dec.raw_decode(block[idx:])
                    return obj
                except Exception:
                    continue
    return None


def extract_lean_from_text(text: str) -> str:
    """Extract ```lean ...``` fenced code from model output, or fall back to namespace/theorem body."""
    if not text:
        return ""
    fences = re.findall(r"```(?:lean4?|lean)?\s*(.*?)```", text, flags=re.DOTALL | re.IGNORECASE)
    if fences:
        # Pick the longest fenced Lean block
        return max(fences, key=len).strip() + "\n"
    m = re.search(r"(?:import\s+|/-!|namespace\s+|def\s+|theorem\s+).*", text, flags=re.DOTALL)
    return (m.group(0).strip() + "\n") if m else text.strip() + "\n"


def call_12_agents_h100(agent_requests: List[Dict[str, Any]]) -> Dict[str, Any]:
    """Invoke up to 16 concurrent Gemma-4 26B-A4B agent turns in ONE batched vLLM H100 RPC."""
    import modal

    cls_ref = modal.Cls.from_name(APP_NAME, CLS_NAME)
    model_obj = cls_ref()
    return model_obj.generate_multi_agent.remote(agent_requests=agent_requests)


def _propose_dsl_for_evolve_prompt(prompt_text: str, n_agents: int = 4) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    ctrl = load_controller()
    m_stream = re.search(r"stream `([a-z0-9_]+)`", prompt_text or "")
    stream = m_stream.group(1) if m_stream else "rule30_driven_u"

    sys_msg = (
        "You are an expert researcher on Wolfram Rule 30 Prize Problems 1-3 using the safe JSON DSL.\n"
        "Allowed node types: ctx (k in 0..32, alpha), backoff (orders list 1..8 of ints in 0..32, min_visits, alpha), "
        "expr (vars ONLY: b1..b64, t, since1, since0, run, ones8, ones16, ones32, ones64; functions: where, min, max, abs, clip), "
        "switch (cond, then, else), mix (members, weights, mode in ['prob','logodds']), const (p), period (p in 1..100000).\n"
        "AVOID Dead Ends: NEVER use modular period snooping like `t % 64 == 15` (known out-of-sample mirage!).\n"
        "On `rule30_driven_u`, post-100 non-(since1==3) bits are deterministic (`1 if since1 == 5 else 0`).\n"
        "Return ONLY valid JSON: {\"candidates\": [{\"name\": \"...\", \"stream\": \""
        + stream
        + "\", \"notes\": \"...\", \"predictor\": {...}}]}."
    )

    reqs = [
        {
            "agent_id": f"evolve_proposer_{i+1:02d}",
            "role": f"dsl_strategist_{['backoff', 'logodds_mix', 'density_regime', 'xor_residual'][i % 4]}",
            "system_prompt": sys_msg,
            "user_prompt": (
                f"Focus angle {i+1}: propose 1 valid JSON DSL candidate for `{stream}` respecting ALL DSL rules.\n\n"
                + prompt_text[-3500:]
            ),
            "max_tokens": 900,
            "temperature": 0.25 + 0.1 * (i % 3),
        }
        for i in range(n_agents)
    ]

    t0 = time.monotonic()
    res = call_12_agents_h100(reqs)
    valid_specs: List[Dict[str, Any]] = []
    rejected: List[str] = []

    for out in res.get("agent_outputs", []):
        obj = extract_json_from_text(out.get("text", ""))
        cands = []
        if isinstance(obj, dict):
            if isinstance(obj.get("candidates"), list):
                cands = obj["candidates"]
            elif "predictor" in obj:
                cands = [obj]
        elif isinstance(obj, list):
            cands = obj

        for c in cands:
            if not isinstance(c, dict):
                continue
            c.setdefault("stream", stream)
            c.setdefault("name", f"gemma4_{out['agent_id']}")
            c["name"] = re.sub(r"[^A-Za-z0-9_.\-]", "_", str(c["name"]))[:64]
            try:
                ctrl.validate_spec(c)
            except Exception as exc:
                rejected.append(f"invalid:{exc}")
                continue
            # Check Nomic refutation gate
            blocked, top = check_nomic_refutation(json.dumps(c))
            if blocked:
                rejected.append(f"nomic_refuted:{top.get('doc_id') if top else 'dup'}")
                continue
            valid_specs.append(c)

    meta = {
        "backend": "modal_gemma4_26b_a4b_fp8_h100",
        "app_name": APP_NAME,
        "gpu": res.get("gpu", "H100"),
        "elapsed_seconds": round(time.monotonic() - t0, 3),
        "usage": res.get("usage", {}),
        "valid_count": len(valid_specs),
        "rejected_count": len(rejected),
        "rejected_sample": rejected[:6],
    }
    return valid_specs, meta


def main() -> int:
    text = sys.stdin.read() if not sys.stdin.isatty() else "Propose a candidate for stream `rule30_driven_u` at generation 0."
    valid_specs, meta = _propose_dsl_for_evolve_prompt(text, n_agents=4)
    sys.stderr.write("MODEL_META " + json.dumps(meta, sort_keys=True) + "\n")
    sys.stderr.flush()
    print(json.dumps({"candidates": valid_specs}))
    return 0 if valid_specs else 0


if __name__ == "__main__":
    raise SystemExit(main())
