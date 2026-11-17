"""
Dedicated Cloned Gemma 4 26B-A4B 12-Agent Swarm Engine on Modal (`gemma4-swarm-survivor-12`)
=============================================================================================
Cloned cleanly from `vessel-production/backend/internal/cloud/modal_gemma4_swarm.py` so this
pipeline has its own 12-agent H100 vLLM continuous-batching engine without contending with
or modifying `gemma4-swarm-engine`.

Mounts the pre-cached 48.10 GB weights on Modal Volume `gemma4-weights-cache`
(`/cache/google/gemma-4-26B-A4B-it`) — zero model download burn.
"""

from __future__ import annotations

import os
import pathlib
import threading
import time
from typing import Any, Dict, List, Optional

import modal

APP_NAME = "gemma4-swarm-survivor-12"
VOLUME_NAME = "gemma4-weights-cache"
MODEL_SUBPATH = "google/gemma-4-26B-A4B-it"
MODEL_DIR = f"/cache/{MODEL_SUBPATH}"

GPU_TIER = os.environ.get("SWARM_GPU_TIER", "H100").strip().upper()
FORCE_BF16 = os.environ.get("SWARM_FORCE_BF16", "0").strip() in ("1", "true", "yes")
ENABLE_VISION = os.environ.get("SWARM_ENABLE_VISION", "0").strip() in ("1", "true", "yes")

TIER_PRESETS: Dict[str, Dict[str, Any]] = {
    "H100": {
        "gpu": "H100",
        "hourly_rate_usd": 3.95,
        "dtype": "bfloat16",
        "quantization": None if FORCE_BF16 else "fp8",
        "kv_cache_dtype": "auto" if FORCE_BF16 else "fp8",
        "max_concurrency": 16,
        "default_max_model_len": 131072,
    },
    "A100": {
        "gpu": "A100-80GB",
        "hourly_rate_usd": 2.50,
        "dtype": "bfloat16",
        "quantization": None,
        "kv_cache_dtype": "auto",
        "max_concurrency": 12,
        "default_max_model_len": 131072,
    },
    "L40S": {
        "gpu": "L40S",
        "hourly_rate_usd": 1.95,
        "dtype": "bfloat16",
        "quantization": "fp8",
        "kv_cache_dtype": "fp8",
        "max_concurrency": 8,
        "default_max_model_len": 65536,
    },
}

if GPU_TIER not in TIER_PRESETS:
    raise ValueError(
        f"Unknown SWARM_GPU_TIER={GPU_TIER!r}. Valid options: {sorted(TIER_PRESETS.keys())}"
    )

ACTIVE_PRESET = TIER_PRESETS[GPU_TIER]
SELECTED_GPU: str = ACTIVE_PRESET["gpu"]
HOURLY_RATE_USD: float = ACTIVE_PRESET["hourly_rate_usd"]
VLLM_DTYPE: str = ACTIVE_PRESET["dtype"]
VLLM_QUANTIZATION: Optional[str] = ACTIVE_PRESET["quantization"]
KV_CACHE_DTYPE: str = ACTIVE_PRESET["kv_cache_dtype"]
MAX_CONCURRENCY: int = int(os.environ.get("SWARM_MAX_CONCURRENCY", ACTIVE_PRESET["max_concurrency"]))
MAX_MODEL_LEN: int = int(os.environ.get("SWARM_MAX_MODEL_LEN", ACTIVE_PRESET["default_max_model_len"]))

app = modal.App(APP_NAME)

vllm_image = (
    modal.Image.debian_slim(python_version="3.12")
    .pip_install(
        "vllm>=0.8.5",
        "transformers>=4.51.0",
        "huggingface_hub>=0.28.0",
        "fastapi[standard]>=0.115.0",
    )
    .env(
        {
            "SWARM_GPU_TIER": GPU_TIER,
            "SWARM_FORCE_BF16": "1" if FORCE_BF16 else "0",
            "SWARM_ENABLE_VISION": "1" if ENABLE_VISION else "0",
            "SWARM_MAX_CONCURRENCY": str(MAX_CONCURRENCY),
            "SWARM_MAX_MODEL_LEN": str(MAX_MODEL_LEN),
            "VLLM_USE_FLASHINFER_SAMPLER": "0",
        }
    )
)

volume = modal.Volume.from_name(VOLUME_NAME, create_if_missing=False)


@app.cls(
    gpu=SELECTED_GPU,
    image=vllm_image,
    volumes={"/cache": volume},
    secrets=[modal.Secret.from_name("huggingface-secret")],
    max_containers=1,       # Single H100 continuous-batching up to 16 concurrent agent streams
    scaledown_window=120,
    timeout=900,
)
@modal.concurrent(max_inputs=MAX_CONCURRENCY)
class Gemma4SwarmModel:
    @modal.enter()
    def load_model(self) -> None:
        from vllm import LLM

        cfg_file = pathlib.Path(MODEL_DIR) / "config.json"
        if not cfg_file.exists():
            volume.reload()
        if not cfg_file.exists():
            raise FileNotFoundError(
                f"Pre-cached weights not found at {MODEL_DIR} on volume '{VOLUME_NAME}'."
            )

        llm_kwargs: Dict[str, Any] = {
            "model": MODEL_DIR,
            "trust_remote_code": True,
            "dtype": VLLM_DTYPE,
            "kv_cache_dtype": KV_CACHE_DTYPE,
            "max_model_len": MAX_MODEL_LEN,
            "enable_prefix_caching": True,
            "gpu_memory_utilization": 0.92,
        }
        if VLLM_QUANTIZATION:
            llm_kwargs["quantization"] = VLLM_QUANTIZATION
        if not ENABLE_VISION:
            llm_kwargs["limit_mm_per_prompt"] = {"image": 0}

        t0 = time.monotonic()
        print(
            f"[*] Loading Gemma 4 26B-A4B ({APP_NAME}) on {SELECTED_GPU} "
            f"(quant={VLLM_QUANTIZATION or 'none/bf16'}, kv={KV_CACHE_DTYPE}, "
            f"max_len={MAX_MODEL_LEN}, max_inputs={MAX_CONCURRENCY})...",
            flush=True,
        )
        self._llm_lock = threading.Lock()
        self.llm = LLM(**llm_kwargs)
        self.boot_seconds = round(time.monotonic() - t0, 2)
        print(f"[+] {APP_NAME} ready in {self.boot_seconds}s.", flush=True)

    def _run_inference(
        self,
        prompts: Optional[List[str]] = None,
        messages_batch: Optional[List[List[Dict[str, str]]]] = None,
        system_prompt: str = "",
        max_tokens: int = 2048,
        temperature: float = 0.2,
        use_chat_template: bool = True,
    ) -> Dict[str, Any]:
        from vllm import SamplingParams

        safe_max_tokens = max(1, min(int(max_tokens), 16384))
        safe_temp = max(0.0, min(float(temperature), 2.0))
        sampling_params = SamplingParams(
            temperature=safe_temp,
            max_tokens=safe_max_tokens,
        )

        t0 = time.monotonic()
        with self._llm_lock:
            if messages_batch:
                outputs = self.llm.chat(messages=messages_batch, sampling_params=sampling_params)
            else:
                prompt_list = prompts or []
                if not prompt_list:
                    return {
                        "app_name": APP_NAME,
                        "tier": GPU_TIER,
                        "gpu": SELECTED_GPU,
                        "responses": [],
                        "elapsed_seconds": 0.0,
                        "estimated_gpu_cost_usd": 0.0,
                    }
                if use_chat_template:
                    conversations: List[List[Dict[str, str]]] = []
                    for p in prompt_list:
                        conv: List[Dict[str, str]] = []
                        if system_prompt:
                            conv.append({"role": "system", "content": system_prompt})
                        conv.append({"role": "user", "content": str(p)})
                        conversations.append(conv)
                    outputs = self.llm.chat(messages=conversations, sampling_params=sampling_params)
                else:
                    outputs = self.llm.generate(prompt_list, sampling_params)

        elapsed = time.monotonic() - t0
        responses = [out.outputs[0].text for out in outputs]
        prompt_tokens = sum(len(out.prompt_token_ids) for out in outputs)
        completion_tokens = sum(len(out.outputs[0].token_ids) for out in outputs)
        est_cost = (elapsed / 3600.0) * HOURLY_RATE_USD

        return {
            "app_name": APP_NAME,
            "tier": GPU_TIER,
            "gpu": SELECTED_GPU,
            "quantization": VLLM_QUANTIZATION or "bf16",
            "kv_cache_dtype": KV_CACHE_DTYPE,
            "boot_seconds": self.boot_seconds,
            "responses": responses,
            "usage": {
                "batch_size": len(responses),
                "prompt_tokens": prompt_tokens,
                "completion_tokens": completion_tokens,
                "total_tokens": prompt_tokens + completion_tokens,
            },
            "elapsed_seconds": round(elapsed, 3),
            "estimated_gpu_cost_usd": round(est_cost, 6),
        }

    @modal.method()
    def generate(
        self,
        prompts: List[str],
        system_prompt: str = "",
        max_tokens: int = 2048,
        temperature: float = 0.2,
        use_chat_template: bool = True,
    ) -> Dict[str, Any]:
        """Modal RPC entry point for Python swarm workers."""
        if isinstance(prompts, str):
            prompts = [prompts]
        return self._run_inference(
            prompts=prompts,
            system_prompt=system_prompt,
            max_tokens=max_tokens,
            temperature=temperature,
            use_chat_template=use_chat_template,
        )

    @modal.method()
    def generate_multi_agent(
        self,
        agent_requests: List[Dict[str, Any]],
    ) -> Dict[str, Any]:
        """Execute heterogeneous per-agent (agent_id, role, system_prompt, user_prompt,
        max_tokens, temperature) requests in ONE batched vLLM `self.llm.chat(...)` call
        with shared KV prefix caching and per-request SamplingParams.
        """
        from vllm import SamplingParams

        if not agent_requests:
            return {
                "app_name": APP_NAME,
                "tier": GPU_TIER,
                "gpu": SELECTED_GPU,
                "agent_outputs": [],
                "elapsed_seconds": 0.0,
                "estimated_gpu_cost_usd": 0.0,
            }

        conversations: List[List[Dict[str, str]]] = []
        sampling_list: List[SamplingParams] = []
        meta_list: List[Dict[str, str]] = []

        for idx, req in enumerate(agent_requests):
            agent_id = str(req.get("agent_id", f"agent_{idx + 1:02d}"))
            role = str(req.get("role", "researcher"))
            sys_p = str(req.get("system_prompt", ""))
            usr_p = str(req.get("user_prompt", req.get("prompt", "")))
            safe_max = max(1, min(int(req.get("max_tokens", 2048)), 16384))
            safe_temp = max(0.0, min(float(req.get("temperature", 0.2)), 2.0))

            conv: List[Dict[str, str]] = []
            if sys_p:
                conv.append({"role": "system", "content": sys_p})
            conv.append({"role": "user", "content": usr_p})
            conversations.append(conv)
            sampling_list.append(SamplingParams(temperature=safe_temp, max_tokens=safe_max))
            meta_list.append({"agent_id": agent_id, "role": role})

        t0 = time.monotonic()
        with self._llm_lock:
            outputs = self.llm.chat(messages=conversations, sampling_params=sampling_list)
        elapsed = time.monotonic() - t0

        agent_outputs: List[Dict[str, Any]] = []
        prompt_tokens = 0
        completion_tokens = 0
        for meta, out in zip(meta_list, outputs):
            pt = len(out.prompt_token_ids)
            ct = len(out.outputs[0].token_ids)
            prompt_tokens += pt
            completion_tokens += ct
            agent_outputs.append({
                "agent_id": meta["agent_id"],
                "role": meta["role"],
                "text": out.outputs[0].text,
                "prompt_tokens": pt,
                "completion_tokens": ct,
            })

        est_cost = (elapsed / 3600.0) * HOURLY_RATE_USD
        return {
            "app_name": APP_NAME,
            "tier": GPU_TIER,
            "gpu": SELECTED_GPU,
            "quantization": VLLM_QUANTIZATION or "bf16",
            "kv_cache_dtype": KV_CACHE_DTYPE,
            "boot_seconds": self.boot_seconds,
            "agent_outputs": agent_outputs,
            "usage": {
                "batch_size": len(agent_outputs),
                "prompt_tokens": prompt_tokens,
                "completion_tokens": completion_tokens,
                "total_tokens": prompt_tokens + completion_tokens,
            },
            "elapsed_seconds": round(elapsed, 3),
            "estimated_gpu_cost_usd": round(est_cost, 6),
        }

    @modal.fastapi_endpoint(method="POST", requires_proxy_auth=True)
    def swarm_chat(self, request: Dict[str, Any]) -> Dict[str, Any]:
        """Proxy-authenticated HTTP endpoint supporting `prompts`, `messages`, or `agent_requests`."""
        agent_requests = request.get("agent_requests")
        if isinstance(agent_requests, list) and agent_requests:
            return self.generate_multi_agent(agent_requests)

        raw_prompts = request.get("prompts")
        if isinstance(raw_prompts, str):
            prompts = [raw_prompts]
        elif isinstance(raw_prompts, list):
            prompts = [str(p) for p in raw_prompts]
        else:
            prompts = None

        raw_messages = request.get("messages")
        messages_batch: Optional[List[List[Dict[str, str]]]] = None
        if isinstance(raw_messages, list) and raw_messages:
            if isinstance(raw_messages[0], dict):
                messages_batch = [raw_messages]
            elif isinstance(raw_messages[0], list):
                messages_batch = raw_messages

        return self._run_inference(
            prompts=prompts,
            messages_batch=messages_batch,
            system_prompt=str(request.get("system_prompt", "")),
            max_tokens=int(request.get("max_tokens", 2048)),
            temperature=float(request.get("temperature", 0.2)),
            use_chat_template=bool(request.get("use_chat_template", True)),
        )


@app.local_entrypoint()
def test_12_agents() -> None:
    model = Gemma4SwarmModel()
    reqs = [
        {
            "agent_id": f"agent_{i + 1:02d}",
            "role": "smoke_verifier",
            "system_prompt": "Reply concisely in 1 sentence.",
            "user_prompt": f"Agent slot {i + 1}/12 reporting live on {APP_NAME}: compute 3*{i + 1}+5.",
            "max_tokens": 64,
            "temperature": 0.1,
        }
        for i in range(12)
    ]
    result = model.generate_multi_agent.remote(agent_requests=reqs)
    print(
        f"\n--- {APP_NAME} 12-Agent Smoke ({result['gpu']}, boot={result['boot_seconds']}s, "
        f"infer={result['elapsed_seconds']}s, ~${result['estimated_gpu_cost_usd']}) ---"
    )
    for out in result["agent_outputs"]:
        print(f"  [{out['agent_id']}] {out['text'].strip()[:120]}")
