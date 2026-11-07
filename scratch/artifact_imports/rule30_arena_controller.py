#!/usr/bin/env python3
"""
rule30_arena_controller.py -- a portable, model-independent controller for the
Rule 30 next-bit arena (center column + driven_u), CPU only, stdlib + numpy.

WHAT IT IS
  One file. Any coding model (Cline free tier, DeepSeek, Qwen, Gemma, a local
  Ollama model, you by hand) proposes *predictor specs* as JSON; this script
  scores them on a validation stretch, logs every attempt to a hash-chained
  ledger, and only you (the host) can spend the sealed holdout.

  Two ways to put a model in the loop:
    1) File protocol (works with any coding assistant, no API key here):
         the model reads   WORKSPACE/public/telemetry.json
         writes            WORKSPACE/inbox/<anything>.json
         runs              python rule30_arena_controller.py run --workspace WORKSPACE
    2) Headless loop with a command adapter you name explicitly:
         python rule30_arena_controller.py loop --workspace W \
             --model-cmd "ollama run qwen2.5-coder:7b" --max-rounds 10
       The prompt goes to the command's stdin; a JSON spec is read from stdout.

WHAT IT IS NOT
  * Not a proof, not a certificate. A finite score is a finite score.
    (Certificate / Lean export mode: NOT SUPPORTED.)
  * It does not manage provider quotas, free allowances, or switch assistants
    for you. You pick the command; it runs it.
  * It cannot control what your coding assistant can read. Open ONLY the
    workspace folder in the assistant, keep repos/.env files out of it.

SAFETY DESIGN
  * Candidates are data, never code: a small JSON DSL (ctx, backoff, table,
    period, expr, mix, switch). `expr` is parsed with `ast` against a whitelist
    and evaluated by a tiny numpy interpreter -- no eval/exec, no attributes,
    no imports, no strings, no I/O.
  * Each evaluation runs in a child process with an EMPTY environment (only
    SYSTEMROOT on Windows), a wall-clock timeout, and on POSIX rlimits on CPU,
    memory, file size. No API keys are ever read, passed, or logged.
  * The model-visible files (public/) are allowlisted metrics only. The
    holdout offset, holdout bits and holdout scores live in a private dir
    OUTSIDE the workspace (default ~/.rule30_arena_private/<id>).
  * Model output is scanned for credential-looking strings; a hit discards
    the output without logging it.
  * Nothing is uploaded anywhere. The only outbound path is the --model-cmd
    you choose, and it receives only public telemetry + the schema.

COMMANDS
  init      create a workspace (and its private dir)
  run       evaluate pending candidates in inbox/ (validation only)
  status    print model-visible telemetry
  prompt    print the prompt to paste into any coding assistant
  loop      headless model loop via --model-cmd (bounded rounds/time)
  finalize  HOST ONLY: score one candidate on the sealed holdout (budgeted)
  verify    verify the ledger hash chain
  selftest  generator cross-checks, DSL security, sandbox, ledger tamper test
  demo      end-to-end demo with scripted candidates and a fake model command
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import os
import re
import secrets
import shlex
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np

VERSION = "0.1.0"
SCRIPT_PATH = Path(__file__).resolve()

# Reference strings from Automata@center-column-telemetry arena v2 result files.
REF_CENTER_FIRST32 = "10111001100010110010011101011100"   # c_1..c_32
REF_DRIVEN_U_FIRST32 = "00100100001000010000100100001000"  # u[170..201]
# Values reported by Rule30PrizeKit-private@e4c27f7 (Python/Lean/Wolfram agreement).
REF_U_COMPLEXITY_1_10 = [2, 3, 5, 8, 11, 13, 16, 19, 22, 25]

DEFAULTS = dict(warmup=20000, val_len=40000, holdout_len=40000,
                holdout_lo=100000, holdout_hi=160000, u_s0=170,
                finalize_budget=3, max_candidates=500)

TARGET_STREAMS = ("rule30_center", "rule30_driven_u")
CONTROL_STREAMS = ("control_fair_coin", "control_period_1031")


# ----------------------------------------------------------------------------
# Generators (same recurrences as coinflip_arena_v2.py)
# ----------------------------------------------------------------------------
def center_column(n: int) -> np.ndarray:
    """c_1..c_n of Rule 30 from a single 1, with light-cone trimming."""
    off = n + 2
    row = 1 << off
    out = np.zeros(n, dtype=np.int8)
    for t in range(1, n + 1):
        row = (row >> 1) ^ (row | (row << 1))
        out[t - 1] = (row >> off) & 1
        if t % 512 == 0:
            r = n - t
            lo = off - (r + 1)
            if lo > 0:
                row >>= lo
                off -= lo
            row &= (1 << (off + r + 2)) - 1
    return out


def center_column_naive(n: int) -> np.ndarray:
    """Independent list-based Rule 30 (rule table lookup) for cross-checking."""
    w = 2 * n + 5
    cells = [0] * w
    mid = w // 2
    cells[mid] = 1
    rule = {(1, 1, 1): 0, (1, 1, 0): 0, (1, 0, 1): 0, (1, 0, 0): 1,
            (0, 1, 1): 1, (0, 1, 0): 1, (0, 0, 1): 1, (0, 0, 0): 0}
    out = []
    for _ in range(n):
        cells = [0] + [rule[(cells[i - 1], cells[i], cells[i + 1])]
                       for i in range(1, w - 1)] + [0]
        out.append(cells[mid])
    return np.array(out, dtype=np.int8)


def driven_u_full(m: int) -> np.ndarray:
    """u[0..m-1]: Rule 30 right-driven trace (arena v2 `driven_u` with s0=0)."""
    r, u, t = 1, [], 0
    while len(u) < m:
        if t % 2 == 1:
            u.append((r >> 1) & 1)
        r = (r << 1) ^ (r | (r >> 1))
        r = (r & ~1) | (1 if (t + 1) % 2 == 0 else 0)
        t += 1
    return np.array(u, dtype=np.int8)


def stable_rng(name: str, seed: str) -> np.random.Generator:
    h = hashlib.sha256(f"{name}|{seed}".encode()).digest()
    return np.random.default_rng(int.from_bytes(h[:8], "little"))


def make_stream(name: str, n: int, u_s0: int, seed: str) -> np.ndarray:
    if name == "rule30_center":
        return center_column(n)
    if name == "rule30_driven_u":
        return driven_u_full(u_s0 + n)[u_s0:]
    if name == "control_fair_coin":
        return stable_rng(name, seed).integers(0, 2, n).astype(np.int8)
    if name == "control_period_1031":
        pat = stable_rng(name, seed).integers(0, 2, 1031).astype(np.int8)
        return np.resize(pat, n)
    raise ValueError(name)


def factor_complexity(bits: np.ndarray, nmax: int) -> list:
    s = "".join(map(str, bits.tolist()))
    return [len({s[i:i + k] for i in range(len(s) - k + 1)}) for k in range(1, nmax + 1)]


# ----------------------------------------------------------------------------
# Features (all strictly causal: position t only sees bits[<t])
# ----------------------------------------------------------------------------
def ctx_index(bits: np.ndarray, k: int) -> np.ndarray:
    """idx[t] = bits[t-k..t-1] read oldest->newest as a binary number (MSB oldest)."""
    n = len(bits)
    idx = np.zeros(n, dtype=np.int64)
    b = bits.astype(np.int64)
    for j in range(1, k + 1):          # j = lag
        sh = np.zeros(n, dtype=np.int64)
        sh[j:] = b[:n - j]
        idx |= sh << (j - 1)
    return idx


def ctx_online_prob(bits: np.ndarray, k: int, alpha: float):
    """Online KT-style P(bit_t=1 | ctx) using counts from positions < t only.
    Returns (prob, visits). Positions t<k use the partial context (zero-padded)."""
    n = len(bits)
    idx = ctx_index(bits, k) if k > 0 else np.zeros(n, dtype=np.int64)
    order = np.argsort(idx, kind="stable")
    sidx = idx[order]
    sb = bits[order].astype(np.int64)
    starts = np.r_[True, sidx[1:] != sidx[:-1]]
    grp = np.cumsum(starts) - 1
    first = np.flatnonzero(starts)
    pos_in_grp = np.arange(n) - first[grp]
    c1 = np.cumsum(sb)
    c1_before_grp = np.r_[0, c1][first][grp]
    ones_before = np.r_[0, c1][:-1] - c1_before_grp
    visits = np.empty(n, dtype=np.int64)
    ones = np.empty(n, dtype=np.int64)
    visits[order] = pos_in_grp
    ones[order] = ones_before
    prob = (ones + alpha) / (visits + 2 * alpha)
    return prob, visits


class FeatureCache:
    MAXLAG = 64

    def __init__(self, bits: np.ndarray, abs_offset: int):
        self.bits = bits.astype(np.int8)
        self.n = len(bits)
        self.abs_offset = abs_offset
        self._c = {}

    def lag(self, j: int) -> np.ndarray:
        key = ("b", j)
        if key not in self._c:
            a = np.zeros(self.n, dtype=np.int64)
            a[j:] = self.bits[:self.n - j]
            self._c[key] = a
        return self._c[key]

    def var(self, name: str) -> np.ndarray:
        if name in self._c:
            return self._c[name]
        n, b = self.n, self.bits.astype(np.int64)
        if re.fullmatch(r"b([1-9]|[1-5][0-9]|6[0-4])", name):
            return self.lag(int(name[1:]))
        if name == "t":
            v = np.arange(n, dtype=np.int64) + self.abs_offset
        elif name in ("since1", "since0"):
            target = 1 if name == "since1" else 0
            last = np.where(b == target, np.arange(n), -1)
            last = np.maximum.accumulate(last)
            prev = np.r_[-1, last[:-1]]
            v = np.where(prev >= 0, np.arange(n) - prev, np.arange(n) + 1).astype(np.int64)
        elif name == "run":
            v = np.zeros(n, dtype=np.int64)
            change = np.r_[True, b[1:] != b[:-1]]
            start = np.maximum.accumulate(np.where(change, np.arange(n), 0))
            runlen_at = np.arange(n) - start + 1          # run length ending at i
            v[1:] = runlen_at[:-1]
        elif re.fullmatch(r"ones(8|16|32|64)", name):
            k = int(name[4:])
            cs = np.r_[0, np.cumsum(b)]
            i = np.arange(n)
            v = (cs[i] - cs[np.maximum(i - k, 0)]).astype(np.int64)
        else:
            raise SpecError(f"unknown variable '{name}'")
        self._c[name] = v
        return v


# ----------------------------------------------------------------------------
# Candidate DSL
# ----------------------------------------------------------------------------
class SpecError(ValueError):
    pass


EXPR_FUNCS = {"where", "min", "max", "abs", "clip"}
EXPR_MAX_CHARS, EXPR_MAX_NODES = 2000, 400
MAX_SPEC_BYTES, MAX_NODES, MAX_DEPTH, MAX_TABLE = 65536, 64, 6, 4096
MAX_CTX_K = 32
VAR_RE = re.compile(r"^(b([1-9]|[1-5][0-9]|6[0-4])|t|since1|since0|run|ones(8|16|32|64))$")
_ALLOWED_AST = (ast.Expression, ast.BinOp, ast.UnaryOp, ast.BoolOp, ast.Compare,
                ast.IfExp, ast.Call, ast.Name, ast.Load, ast.Constant,
                ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod, ast.Div,
                ast.BitXor, ast.BitAnd, ast.BitOr, ast.LShift, ast.RShift,
                ast.USub, ast.UAdd, ast.Not, ast.And, ast.Or,
                ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE)


def parse_expr(src: str) -> ast.Expression:
    if not isinstance(src, str) or len(src) > EXPR_MAX_CHARS:
        raise SpecError("expr must be a string of at most 2000 chars")
    try:
        tree = ast.parse(src, mode="eval")
    except SyntaxError as e:
        raise SpecError(f"expr syntax error: {e.msg}")
    nodes = list(ast.walk(tree))
    if len(nodes) > EXPR_MAX_NODES:
        raise SpecError("expr too large")
    for nd in nodes:
        if not isinstance(nd, _ALLOWED_AST):
            raise SpecError(f"expr: '{type(nd).__name__}' is not allowed")
        if isinstance(nd, ast.Constant):
            if isinstance(nd.value, bool) or not isinstance(nd.value, (int, float)):
                raise SpecError("expr: only int/float constants allowed")
            if abs(nd.value) > 10**9:
                raise SpecError("expr: constant too large")
        if isinstance(nd, ast.Name) and nd.id not in EXPR_FUNCS and not VAR_RE.match(nd.id):
            raise SpecError(f"expr: unknown name '{nd.id}'")
        if isinstance(nd, ast.Call):
            if not isinstance(nd.func, ast.Name) or nd.func.id not in EXPR_FUNCS or nd.keywords:
                raise SpecError("expr: only where/min/max/abs/clip calls allowed")
        if isinstance(nd, (ast.LShift, ast.RShift)):
            pass  # shift amounts are clipped at eval time
    return tree


def eval_expr(tree, fc: FeatureCache):
    def ev(nd):
        if isinstance(nd, ast.Expression):
            return ev(nd.body)
        if isinstance(nd, ast.Constant):
            return nd.value
        if isinstance(nd, ast.Name):
            return fc.var(nd.id)
        if isinstance(nd, ast.UnaryOp):
            v = ev(nd.operand)
            if isinstance(nd.op, ast.USub):
                return -v
            if isinstance(nd.op, ast.UAdd):
                return v
            return np.logical_not(v).astype(np.int64)
        if isinstance(nd, ast.BoolOp):
            vals = [np.asarray(ev(x)) != 0 for x in nd.values]
            f = np.logical_and if isinstance(nd.op, ast.And) else np.logical_or
            out = vals[0]
            for v in vals[1:]:
                out = f(out, v)
            return out.astype(np.int64)
        if isinstance(nd, ast.Compare):
            left = ev(nd.left)
            out = None
            for op, rhs in zip(nd.ops, nd.comparators):
                r = ev(rhs)
                m = {ast.Eq: np.equal, ast.NotEq: np.not_equal, ast.Lt: np.less,
                     ast.LtE: np.less_equal, ast.Gt: np.greater, ast.GtE: np.greater_equal}
                c = m[type(op)](left, r)
                out = c if out is None else np.logical_and(out, c)
                left = r
            return np.asarray(out).astype(np.int64)
        if isinstance(nd, ast.IfExp):
            return np.where(np.asarray(ev(nd.test)) != 0, ev(nd.body), ev(nd.orelse))
        if isinstance(nd, ast.Call):
            a = [ev(x) for x in nd.args]
            fn = nd.func.id
            if fn == "where" and len(a) == 3:
                return np.where(np.asarray(a[0]) != 0, a[1], a[2])
            if fn == "min" and len(a) == 2:
                return np.minimum(a[0], a[1])
            if fn == "max" and len(a) == 2:
                return np.maximum(a[0], a[1])
            if fn == "abs" and len(a) == 1:
                return np.abs(a[0])
            if fn == "clip" and len(a) == 3:
                return np.clip(a[0], a[1], a[2])
            raise SpecError(f"expr: bad arguments to {fn}")
        if isinstance(nd, ast.BinOp):
            l, r = ev(nd.left), ev(nd.right)
            op = type(nd.op)
            with np.errstate(divide="ignore", invalid="ignore"):
                if op is ast.Add: return np.add(l, r)
                if op is ast.Sub: return np.subtract(l, r)
                if op is ast.Mult: return np.multiply(l, r)
                if op is ast.Div:
                    return np.where(np.asarray(r) == 0, 0.0, np.true_divide(l, np.where(np.asarray(r) == 0, 1, r)))
                if op in (ast.FloorDiv, ast.Mod):
                    rr = np.where(np.asarray(r) == 0, 1, r)
                    res = np.floor_divide(l, rr) if op is ast.FloorDiv else np.mod(l, rr)
                    return np.where(np.asarray(r) == 0, 0, res)
                li, ri = np.asarray(l).astype(np.int64), np.asarray(r).astype(np.int64)
                if op is ast.BitXor: return li ^ ri
                if op is ast.BitAnd: return li & ri
                if op is ast.BitOr: return li | ri
                ri = np.clip(ri, 0, 62)
                if op is ast.LShift: return li << ri
                if op is ast.RShift: return li >> ri
        raise SpecError("expr: unsupported construct")
    return ev(tree)


def validate_node(nd, depth=0, counter=None):
    counter = counter if counter is not None else [0]
    counter[0] += 1
    if counter[0] > MAX_NODES:
        raise SpecError("too many predictor nodes (max 64)")
    if depth > MAX_DEPTH:
        raise SpecError("predictor nesting too deep (max 6)")
    if not isinstance(nd, dict) or "type" not in nd:
        raise SpecError("each predictor node must be an object with a 'type'")
    t = nd["type"]
    allowed = {
        "ctx": {"type", "k", "alpha"},
        "backoff": {"type", "orders", "min_visits", "alpha"},
        "table": {"type", "k", "entries", "default"},
        "period": {"type", "p"},
        "expr": {"type", "expr"},
        "const": {"type", "p"},
        "mix": {"type", "members", "weights", "mode"},
        "switch": {"type", "cond", "then", "else"},
    }
    if t not in allowed:
        raise SpecError(f"unknown node type '{t}' (allowed: {sorted(allowed)})")
    extra = set(nd) - allowed[t]
    if extra:
        raise SpecError(f"{t}: unknown keys {sorted(extra)}")

    def intin(key, lo, hi, default=None):
        v = nd.get(key, default)
        if isinstance(v, bool) or not isinstance(v, int) or not lo <= v <= hi:
            raise SpecError(f"{t}.{key} must be an int in [{lo},{hi}]")
        return v

    def flt(key, lo, hi, default):
        v = nd.get(key, default)
        if isinstance(v, bool) or not isinstance(v, (int, float)) or not lo <= v <= hi:
            raise SpecError(f"{t}.{key} must be a number in [{lo},{hi}]")

    if t == "ctx":
        intin("k", 0, MAX_CTX_K); flt("alpha", 1e-6, 10, 0.5)
    elif t == "backoff":
        o = nd.get("orders")
        if not isinstance(o, list) or not 1 <= len(o) <= 8 or not all(
                isinstance(x, int) and not isinstance(x, bool) and 0 <= x <= MAX_CTX_K for x in o):
            raise SpecError("backoff.orders must be 1..8 ints in [0,32]")
        intin("min_visits", 1, 10**6, 8); flt("alpha", 1e-6, 10, 0.5)
    elif t == "table":
        k = intin("k", 1, 16)
        e = nd.get("entries")
        if not isinstance(e, dict) or len(e) > MAX_TABLE:
            raise SpecError("table.entries must be an object with at most 4096 entries")
        for key, val in e.items():
            if not re.fullmatch(f"[01]{{{k}}}", key):
                raise SpecError(f"table key '{key[:20]}' must be {k} chars of 0/1 (oldest first)")
            if isinstance(val, bool) or not isinstance(val, (int, float)) or not 0 <= val <= 1:
                raise SpecError("table values must be numbers in [0,1]")
        if "default" in nd:
            validate_node(nd["default"], depth + 1, counter)
    elif t == "period":
        intin("p", 1, 100000)
    elif t == "const":
        flt("p", 0, 1, 0.5)
    elif t == "expr":
        parse_expr(nd.get("expr"))
    elif t == "mix":
        m = nd.get("members")
        if not isinstance(m, list) or not 1 <= len(m) <= 8:
            raise SpecError("mix.members must be a list of 1..8 nodes")
        w = nd.get("weights", [1.0] * len(m))
        if not isinstance(w, list) or len(w) != len(m) or not all(
                isinstance(x, (int, float)) and not isinstance(x, bool) and 0 <= x <= 1000 for x in w):
            raise SpecError("mix.weights must match members, numbers in [0,1000]")
        if nd.get("mode", "prob") not in ("prob", "logodds"):
            raise SpecError("mix.mode must be 'prob' or 'logodds'")
        for x in m:
            validate_node(x, depth + 1, counter)
    elif t == "switch":
        parse_expr(nd.get("cond"))
        if "then" not in nd or "else" not in nd:
            raise SpecError("switch needs 'then' and 'else'")
        validate_node(nd["then"], depth + 1, counter)
        validate_node(nd["else"], depth + 1, counter)


def validate_spec(spec) -> dict:
    if not isinstance(spec, dict):
        raise SpecError("candidate must be a JSON object")
    extra = set(spec) - {"name", "stream", "predictor", "notes"}
    if extra:
        raise SpecError(f"unknown top-level keys {sorted(extra)}")
    name = spec.get("name")
    if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_.\-]{1,64}", name):
        raise SpecError("name must match [A-Za-z0-9_.-]{1,64}")
    if spec.get("stream") not in TARGET_STREAMS:
        raise SpecError(f"stream must be one of {list(TARGET_STREAMS)}")
    notes = spec.get("notes", "")
    if not isinstance(notes, str) or len(notes) > 1000:
        raise SpecError("notes must be a string of at most 1000 chars")
    validate_node(spec.get("predictor"))
    if len(canonical(spec)) > MAX_SPEC_BYTES:
        raise SpecError("spec too large (64 KB max)")
    return spec


def predict(nd, fc: FeatureCache) -> np.ndarray:
    """Probability that bit t is 1, for every position t (causal)."""
    t = nd["type"]
    n = fc.n
    if t == "ctx":
        return ctx_online_prob(fc.bits, nd["k"], float(nd.get("alpha", 0.5)))[0]
    if t == "backoff":
        mv = nd.get("min_visits", 8)
        a = float(nd.get("alpha", 0.5))
        out = np.full(n, 0.5)
        done = np.zeros(n, dtype=bool)
        for k in nd["orders"]:
            p, v = ctx_online_prob(fc.bits, k, a)
            take = (~done) & (v >= mv)
            out[take] = p[take]
            done |= take
        last_p = ctx_online_prob(fc.bits, nd["orders"][-1], a)[0]
        out[~done] = last_p[~done]
        return out
    if t == "table":
        k = nd["k"]
        idx = ctx_index(fc.bits, k)
        lut = np.full(1 << k, np.nan)
        for key, val in nd["entries"].items():
            lut[int(key, 2)] = float(val)
        p = lut[idx]
        d = predict(nd["default"], fc) if "default" in nd else np.full(n, 0.5)
        return np.where(np.isnan(p), d, p)
    if t == "period":
        p = nd["p"]
        out = np.full(n, 0.5)
        out[p:] = fc.bits[:n - p]
        return out
    if t == "const":
        return np.full(n, float(nd.get("p", 0.5)))
    if t == "expr":
        v = eval_expr(parse_expr(nd["expr"]), fc)
        v = np.broadcast_to(np.asarray(v), (n,))
        if np.issubdtype(v.dtype, np.floating):
            return np.clip(np.nan_to_num(v.astype(float), nan=0.5), 0, 1)
        return (v != 0).astype(float)
    if t == "mix":
        ps = [predict(m, fc) for m in nd["members"]]
        w = np.array(nd.get("weights", [1.0] * len(ps)), dtype=float)
        if w.sum() <= 0:
            return np.full(n, 0.5)
        w = w / w.sum()
        if nd.get("mode", "prob") == "logodds":
            eps = 1e-6
            lo = sum(wi * np.log(np.clip(p, eps, 1 - eps) / np.clip(1 - p, eps, 1 - eps))
                     for wi, p in zip(w, ps))
            return 1 / (1 + np.exp(-lo))
        return sum(wi * p for wi, p in zip(w, ps))
    if t == "switch":
        c = np.broadcast_to(np.asarray(eval_expr(parse_expr(nd["cond"]), fc)), (n,))
        return np.where(c != 0, predict(nd["then"], fc), predict(nd["else"], fc))
    raise SpecError(t)


# ----------------------------------------------------------------------------
# Scoring
# ----------------------------------------------------------------------------
def zscore(correct: int, n: int) -> float:
    return (correct - n / 2) / math.sqrt(n / 4) if n else 0.0


def p_one_sided(z: float) -> float:
    return 0.5 * math.erfc(z / math.sqrt(2))


def score(prob: np.ndarray, bits: np.ndarray, mask: np.ndarray) -> dict:
    guess = (prob >= 0.5).astype(np.int8)
    y = bits[mask]
    g = guess[mask]
    p = np.clip(prob[mask], 1e-3, 1 - 1e-3)
    n = int(mask.sum())
    c = int((g == y).sum())
    ll = float(-np.mean(np.where(y == 1, np.log2(p), np.log2(1 - p)))) if n else 0.0
    return {"n": n, "correct": c, "acc": round(c / n, 6) if n else 0.0,
            "z": round(zscore(c, n), 3), "logloss_bits": round(ll, 6)}


def mcnemar(prob_a, prob_b, bits, mask) -> dict:
    ya = ((prob_a >= 0.5).astype(np.int8) == bits)[mask]
    yb = ((prob_b >= 0.5).astype(np.int8) == bits)[mask]
    b = int((ya & ~yb).sum())
    c = int((~ya & yb).sum())
    z = (b - c) / math.sqrt(b + c) if b + c else 0.0
    return {"wins": b, "losses": c, "z": round(z, 3)}


BASELINES = {
    "ctx4": {"type": "ctx", "k": 4},
    "ctx12": {"type": "ctx", "k": 12},
    "ctx24": {"type": "ctx", "k": 24},
    "majority": {"type": "ctx", "k": 0},
}


def decision_mask(bits: np.ndarray) -> np.ndarray:
    """driven_u: positions right after '100' -- the only bit that decides gap 3 vs 5."""
    m = np.zeros(len(bits), dtype=bool)
    m[3:] = (bits[:-3] == 1) & (bits[1:-2] == 0) & (bits[2:-1] == 0)
    return m


def evaluate(spec: dict, streams: dict, region: tuple, abs_offsets: dict) -> dict:
    """Score spec on its target stream within region=[lo,hi), plus controls."""
    lo, hi = region
    out = {}
    res = {}
    for sname in [spec["stream"]] + list(CONTROL_STREAMS):
        bits = streams[sname][:hi]
        fc = FeatureCache(bits, abs_offsets.get(sname, 0))
        mask = np.zeros(hi, dtype=bool)
        mask[lo:hi] = True
        p = predict(spec["predictor"], fc)
        r = {"all": score(p, bits, mask)}
        if sname == spec["stream"]:
            bp = {k: predict(v, fc) for k, v in BASELINES.items()}
            r["baselines"] = {k: score(v, bits, mask) for k, v in bp.items()}
            best = max(r["baselines"], key=lambda k: r["baselines"][k]["acc"])
            r["best_baseline"] = best
            r["vs_best_baseline"] = mcnemar(p, bp[best], bits, mask)
            if sname == "rule30_driven_u":
                dm = decision_mask(bits) & mask
                r["decision_only"] = score(p, bits, dm)
                r["decision_only_baselines"] = {k: score(v, bits, dm) for k, v in bp.items()}
                r["decision_only_always_gap5"] = score(np.zeros(hi), bits, dm)
                r["decision_only_vs_ctx24"] = mcnemar(p, bp["ctx24"], bits, dm)
            # error profile on 8-bit contexts (validation only is ever shown)
            idx8 = ctx_index(bits, 8)
            wrong = ((p >= 0.5).astype(np.int8) != bits) & mask
            cnt = np.bincount(idx8[mask], minlength=256)
            err = np.bincount(idx8[wrong], minlength=256)
            top = np.argsort(-err)[:8]
            r["worst_ctx8"] = [{"ctx_oldest_first": format(int(i), "08b"),
                                "seen": int(cnt[i]), "wrong": int(err[i])} for i in top if err[i] > 0]
        res[sname] = r
    out["streams"] = res
    return out


# ----------------------------------------------------------------------------
# Sandbox: child process with empty env, timeout, rlimits (POSIX)
# ----------------------------------------------------------------------------
def _child_env() -> dict:
    env = {}
    if os.name == "nt":
        for k in ("SYSTEMROOT", "SystemRoot"):
            if k in os.environ:
                env[k] = os.environ[k]
    env["PYTHONHASHSEED"] = "0"
    return env


def _preexec(cpu_s: int, mem_mb: int):
    def f():
        try:
            import resource
            resource.setrlimit(resource.RLIMIT_CPU, (cpu_s, cpu_s + 1))
            resource.setrlimit(resource.RLIMIT_AS, (mem_mb << 20, mem_mb << 20))
            resource.setrlimit(resource.RLIMIT_FSIZE, (0, 0))
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        except Exception:
            pass
    return f


def run_child(op: str, payload: dict, timeout_s: int, cpu_s: int, mem_mb: int) -> dict:
    cmd = [sys.executable, "-E", str(SCRIPT_PATH), "_child", op]
    kw = dict(input=json.dumps(payload).encode(), capture_output=True,
              timeout=timeout_s, env=_child_env(), cwd=tempfile.gettempdir())
    if os.name == "posix":
        kw["preexec_fn"] = _preexec(cpu_s, mem_mb)
    try:
        p = subprocess.run(cmd, **kw)
    except subprocess.TimeoutExpired:
        return {"ok": False, "error": f"timeout after {timeout_s}s"}
    if p.returncode != 0:
        tail = p.stderr.decode(errors="replace").strip().splitlines()[-1:] or [""]
        return {"ok": False, "error": f"child exit {p.returncode}: {tail[0][:300]}"}
    try:
        return json.loads(p.stdout.decode())
    except Exception:
        return {"ok": False, "error": "child produced invalid output"}


def child_main(op: str):
    payload = json.loads(sys.stdin.buffer.read().decode())
    if op == "envprobe":
        print(json.dumps({"ok": True, "env_keys": sorted(os.environ.keys())}))
        return
    if op == "eval":
        try:
            spec = validate_spec(payload["spec"])
            streams = {}
            for name, d in payload["streams"].items():
                raw = np.frombuffer(bytes.fromhex(d["hex"]), dtype=np.uint8)
                streams[name] = np.unpackbits(raw)[:d["n"]].astype(np.int8)
            t0 = time.time()
            r = evaluate(spec, streams, tuple(payload["region"]), payload["abs_offsets"])
            r["region"] = payload["region_name"]
            r["eval_seconds"] = round(time.time() - t0, 3)
            print(json.dumps({"ok": True, "result": r}))
        except SpecError as e:
            print(json.dumps({"ok": False, "error": f"spec error: {e}"}))
        except MemoryError:
            print(json.dumps({"ok": False, "error": "memory limit"}))
        return
    print(json.dumps({"ok": False, "error": "unknown op"}))


# ----------------------------------------------------------------------------
# Workspace, ledger, state
# ----------------------------------------------------------------------------
def canonical(obj) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def sha256(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def atomic_write(path: Path, data: str):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(data, encoding="utf-8")
    os.replace(tmp, path)


SECRET_PATTERNS = [
    r"sk-[A-Za-z0-9_\-]{16,}", r"ghp_[A-Za-z0-9]{20,}", r"github_pat_[A-Za-z0-9_]{20,}",
    r"AKIA[0-9A-Z]{16}", r"hf_[A-Za-z0-9]{20,}", r"xox[abprs]-[A-Za-z0-9\-]{10,}",
    r"AIza[0-9A-Za-z_\-]{30,}", r"-----BEGIN [A-Z ]*PRIVATE KEY-----",
    r"(?i)(api[_-]?key|secret|token|password)\s*[:=]\s*['\"]?[A-Za-z0-9_\-]{16,}",
]


def looks_like_secret(text: str) -> bool:
    return any(re.search(p, text) for p in SECRET_PATTERNS)


class Workspace:
    def __init__(self, root: Path):
        self.root = root.resolve()
        self.public = self.root / "public"
        self.inbox = self.root / "inbox"
        self.ledger_dir = self.root / "ledger"
        self.ledger = self.ledger_dir / "ledger.jsonl"
        self.cand_dir = self.ledger_dir / "candidates"
        self.state_path = self.root / "state.json"

    # -- state ---------------------------------------------------------------
    def load_state(self) -> dict:
        if not self.state_path.exists():
            raise SystemExit(f"no workspace at {self.root} (run init first)")
        return json.loads(self.state_path.read_text(encoding="utf-8"))

    def save_state(self, st: dict):
        atomic_write(self.state_path, json.dumps(st, indent=2))

    def private(self, st: dict) -> Path:
        return Path(st["private_dir"])

    # -- ledger --------------------------------------------------------------
    def append(self, kind: str, body: dict) -> dict:
        prev = "0" * 64
        seq = 0
        if self.ledger.exists():
            lines = self.ledger.read_text(encoding="utf-8").splitlines()
            if lines:
                last = json.loads(lines[-1])
                prev, seq = last["entry_hash"], last["seq"] + 1
        entry = {"seq": seq, "time": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
                 "kind": kind, "prev_hash": prev, "body": body}
        entry["entry_hash"] = sha256(canonical(entry))
        self.ledger_dir.mkdir(parents=True, exist_ok=True)
        with open(self.ledger, "a", encoding="utf-8") as f:
            f.write(json.dumps(entry, sort_keys=True) + "\n")
        return entry

    def verify(self) -> tuple:
        prev = "0" * 64
        lines = self.ledger.read_text(encoding="utf-8").splitlines() if self.ledger.exists() else []
        for i, ln in enumerate(lines):
            e = json.loads(ln)
            h = e.pop("entry_hash")
            if e["prev_hash"] != prev or e["seq"] != i or sha256(canonical(e)) != h:
                return False, f"ledger broken at entry {i}"
            if e["kind"] == "candidate":
                cf = self.cand_dir / f"{e['body']['id']}.json"
                if not cf.exists() or sha256(cf.read_bytes()) != e["body"]["file_sha256"]:
                    return False, f"candidate file {e['body']['id'][:12]} missing or altered"
            prev = h
        return True, f"ok, {len(lines)} entries"

    # -- streams ---------------------------------------------------------------
    def streams(self, st: dict) -> dict:
        cache = self.private(st) / "streams.npz"
        if cache.exists():
            z = np.load(cache)
            out = {k: z[k] for k in z.files}
        else:
            n = st["n_total"]
            out = {s: make_stream(s, n, st["u_s0"], st["control_seed"])
                   for s in TARGET_STREAMS + CONTROL_STREAMS}
            np.savez_compressed(cache, **out)
        h = {k: sha256(np.packbits(v).tobytes()) for k, v in out.items()}
        if "stream_sha256" in st and h != st["stream_sha256"]:
            raise SystemExit("stream cache hash mismatch; delete streams.npz in the private dir")
        return out


def cmd_init(args):
    ws = Workspace(Path(args.workspace))
    if ws.state_path.exists():
        print(f"workspace already exists at {ws.root}; nothing changed")
        return 0
    wid = secrets.token_hex(6)
    priv = Path(args.private_dir) if args.private_dir else Path.home() / ".rule30_arena_private" / wid
    if ws.root in priv.resolve().parents or priv.resolve() == ws.root:
        raise SystemExit("private dir must be outside the workspace")
    priv.mkdir(parents=True, exist_ok=True)
    for d in (ws.public, ws.inbox, ws.cand_dir):
        d.mkdir(parents=True, exist_ok=True)
    lo, hi, hl = args.holdout_lo, args.holdout_hi, args.holdout_len
    val_end = args.warmup + args.val_len
    if lo < val_end:
        raise SystemExit("holdout_lo must be after the validation region")
    off = lo + secrets.randbelow(max(1, hi - lo + 1))
    salt = secrets.token_hex(16)
    n_total = off + hl
    st = {"version": VERSION, "workspace_id": wid, "private_dir": str(priv.resolve()),
          "warmup": args.warmup, "val_len": args.val_len, "u_s0": args.u_s0,
          "holdout_window": [lo, hi], "holdout_len": hl, "n_total": n_total,
          "control_seed": secrets.token_hex(8), "finalize_budget": args.finalize_budget,
          "finalize_used": 0, "max_candidates": args.max_candidates,
          "rounds_done": 0, "evaluated": [], "errors": []}
    # the exact holdout offset lives only in the private dir
    atomic_write(priv / "holdout.json", json.dumps({"offset": off, "len": hl, "salt": salt}))
    ws.save_state(st)
    print(f"generating streams ({n_total} bits each) ...", flush=True)
    streams = ws.streams(st)
    st["stream_sha256"] = {k: sha256(np.packbits(v).tobytes()) for k, v in streams.items()}
    ws.save_state(st)
    ws.append("init", {"controller_version": VERSION,
                       "controller_sha256": sha256(SCRIPT_PATH.read_bytes()),
                       "validation_region": [args.warmup, val_end],
                       "holdout_window": [lo, hi], "holdout_len": hl,
                       "holdout_commitment": sha256(f"{off}|{hl}|{salt}".encode()),
                       "stream_sha256": st["stream_sha256"]})
    write_public(ws, st)
    atomic_write(ws.root / ".clineignore",
                 "# keep assistants away from secrets and private data\n"
                 ".env\n.env.*\n*.key\n*.pem\n**/secrets/**\nstate.json\n")
    print(f"workspace: {ws.root}\nprivate (host only): {priv.resolve()}")
    return 0


SCHEMA_DOC = r"""
Candidate file: one JSON object written to inbox/<name>.json
{
  "name": "short_id",                       # [A-Za-z0-9_.-]{1,64}
  "stream": "rule30_center" | "rule30_driven_u",
  "notes": "optional, <=1000 chars: your hypothesis",
  "predictor": NODE
}
NODE is one of (output = probability that the next bit is 1; guess = p>=0.5):
  {"type":"ctx","k":0..32,"alpha":0.5}                 online context counts (KT)
  {"type":"backoff","orders":[24,16,8,4,0],"min_visits":8}  highest order seen >= min_visits
  {"type":"table","k":1..16,"entries":{"100":1,...},"default":NODE}  keys = last k bits, OLDEST first
  {"type":"period","p":1..100000}                     guess bit[t-p]
  {"type":"const","p":0.5}
  {"type":"expr","expr":"b1 ^ (b2 | b3)"}             int result -> bit, float -> probability
  {"type":"mix","members":[NODE,...],"weights":[...],"mode":"prob"|"logodds"}
  {"type":"switch","cond":"since1 == 3","then":NODE,"else":NODE}
expr variables (all causal, about the bit being predicted at position t):
  b1..b64 = previous bits (b1 most recent), t = absolute index,
  since1 / since0 = steps since last 1 / 0, run = length of current run,
  ones8/ones16/ones32/ones64 = ones among the last k bits.
expr operators: + - * / // % ^ & | << >> comparisons and or not, x if c else y,
  where(c,a,b) min(a,b) max(a,b) abs(a) clip(a,lo,hi).  No strings, attributes, imports.
Limits: 64 nodes, depth 6, tables <= 4096 entries, file <= 64 KB.
"""


def write_public(ws: Workspace, st: dict):
    val = [st["warmup"], st["warmup"] + st["val_len"]]
    evaluated = st["evaluated"]
    k = len(evaluated)
    board = []
    for e in evaluated:
        r = e["result"]["streams"][e["stream"]]
        z = r["vs_best_baseline"]["z"]
        row = {"id": e["id"][:12], "name": e["name"], "stream": e["stream"],
               "val_acc": r["all"]["acc"], "val_z_vs_coin": r["all"]["z"],
               "logloss_bits": r["all"]["logloss_bits"],
               "best_baseline": r["best_baseline"],
               "best_baseline_acc": r["baselines"][r["best_baseline"]]["acc"],
               "paired_z_vs_best_baseline": z,
               "bonferroni_p_vs_best_baseline": round(min(1.0, p_one_sided(z) * max(k, 1)), 6),
               "fair_coin_control_z": e["result"]["streams"]["control_fair_coin"]["all"]["z"],
               "period1031_control_acc": e["result"]["streams"]["control_period_1031"]["all"]["acc"]}
        if "decision_only" in r:
            row["decision_only_acc"] = r["decision_only"]["acc"]
            row["decision_only_ctx24_acc"] = r["decision_only_baselines"]["ctx24"]["acc"]
            row["decision_only_always_gap5_acc"] = r["decision_only_always_gap5"]["acc"]
            row["decision_only_paired_z_vs_ctx24"] = r["decision_only_vs_ctx24"]["z"]
        board.append(row)
    board.sort(key=lambda r: -r["paired_z_vs_best_baseline"])
    last = evaluated[-1] if evaluated else None
    tele = {
        "controller_version": VERSION,
        "validation_region": val,
        "holdout": "sealed; only the host can run finalize; offset is secret",
        "candidates_evaluated": k,
        "max_candidates": st["max_candidates"],
        "multiple_comparisons_note": "bonferroni_p multiplies by the number of candidates tried; "
                                     "a high val score after many tries is expected by chance",
        "leaderboard_top10": board[:10],
        "last_candidate_detail": None if not last else {
            "name": last["name"], "stream": last["stream"],
            "target": last["result"]["streams"][last["stream"]]},
        "recent_errors": st["errors"][-5:],
        "what_counts": "an edge is a positive paired_z_vs_best_baseline that survives "
                       "Bonferroni AND later the sealed holdout. For driven_u, judge the "
                       "decision_only numbers (bits after '100', i.e. gap 3 vs 5).",
    }
    atomic_write(ws.public / "telemetry.json", json.dumps(tele, indent=2))
    atomic_write(ws.public / "SCHEMA.txt", SCHEMA_DOC)
    atomic_write(ws.public / "README_FOR_MODEL.md", model_prompt(ws, st, include_telemetry=False))


def model_prompt(ws: Workspace, st: dict, include_telemetry=True) -> str:
    exe = Path(sys.executable).name
    s = f"""# Rule 30 next-bit arena: instructions for the model

Goal: propose predictors that beat the baselines (online context counters ctx4/ctx12/ctx24)
at predicting the NEXT bit of `rule30_center` (Rule 30 center column) or `rule30_driven_u`
(right-driven trace; after onset its gaps between 1s are only 3 or 5, so the only real
decision is the bit right after '100').

Rules:
- Only write JSON candidate files into `inbox/`. Do not write code. Do not edit anything else.
- Do not read any `.env`, key, credential or file outside this workspace. You do not need them.
- Then run: `{exe} {SCRIPT_PATH.name} run --workspace {ws.root.name}` (or ask the user to).
- Read `public/telemetry.json`, revise, repeat. Each candidate counts against a
  multiple-comparisons penalty, so prefer few, well-reasoned candidates over sweeps.
- A validation score is not a proof and not a holdout result.

## Schema
{SCHEMA_DOC}
## Example
{{"name":"ctx_backoff_1","stream":"rule30_center","predictor":{{"type":"backoff","orders":[20,12,6,0],"min_visits":16}}}}

Reply format (headless loop): exactly one JSON object, optionally in a ```json fence.
"""
    if include_telemetry:
        tp = ws.public / "telemetry.json"
        s += "\n## Current telemetry\n```json\n" + (tp.read_text(encoding="utf-8") if tp.exists() else "{}") + "\n```\n"
    return s


def pack(bits: np.ndarray) -> dict:
    return {"n": int(len(bits)), "hex": np.packbits(bits.astype(np.uint8)).tobytes().hex()}


def evaluate_spec_sandboxed(ws, st, spec, region, region_name, args) -> dict:
    streams = ws.streams(st)
    hi = region[1]
    need = [spec["stream"]] + list(CONTROL_STREAMS)
    payload = {"spec": spec, "region": list(region), "region_name": region_name,
               "abs_offsets": {"rule30_center": 1, "rule30_driven_u": st["u_s0"]},
               "streams": {k: pack(streams[k][:hi]) for k in need}}
    if getattr(args, "no_subprocess", False):
        try:
            sp = {k: streams[k][:hi] for k in need}
            r = evaluate(validate_spec(spec), sp, tuple(region), payload["abs_offsets"])
            r["region"] = region_name
            return {"ok": True, "result": r}
        except SpecError as e:
            return {"ok": False, "error": f"spec error: {e}"}
    return run_child("eval", payload, args.eval_timeout, args.eval_cpu, args.eval_mem_mb)


def ingest_inbox(ws: Workspace, st: dict, args) -> list:
    """Evaluate each inbox/*.json once. Resumable: a file leaves the inbox only after its
    result is recorded in the ledger and state."""
    done_ids = {e["id"] for e in st["evaluated"]}
    reports = []
    val = (st["warmup"], st["warmup"] + st["val_len"])
    for f in sorted(ws.inbox.glob("*.json")):
        raw = f.read_bytes()
        processed = ws.inbox / "processed"
        processed.mkdir(exist_ok=True)
        try:
            text = raw.decode("utf-8")
            if looks_like_secret(text):
                raise SpecError("file contains a credential-like string; discarded unread")
            spec = validate_spec(json.loads(text))
        except (SpecError, json.JSONDecodeError, UnicodeDecodeError) as e:
            msg = f"{f.name}: {e}"[:400]
            st["errors"].append(msg)
            if "credential-like" in msg:
                f.unlink()
            else:
                os.replace(f, processed / (f.name + ".rejected"))
            reports.append(msg)
            continue
        cid = sha256(canonical(spec))
        if cid in done_ids:
            os.replace(f, processed / (f.name + ".duplicate"))
            reports.append(f"{f.name}: duplicate of {cid[:12]}, not re-scored")
            continue
        if len(st["evaluated"]) >= st["max_candidates"]:
            reports.append("max_candidates reached; stopping")
            break
        r = evaluate_spec_sandboxed(ws, st, spec, val, "validation", args)
        if not r.get("ok"):
            msg = f"{f.name}: {r.get('error')}"[:400]
            st["errors"].append(msg)
            os.replace(f, processed / (f.name + ".failed"))
            reports.append(msg)
            continue
        cfile = ws.cand_dir / f"{cid}.json"
        if not cfile.exists():
            cfile.write_bytes(canonical(spec))
            os.chmod(cfile, stat.S_IREAD | stat.S_IRGRP | stat.S_IROTH)
        res = r["result"]
        tr = res["streams"][spec["stream"]]
        ws.append("candidate", {"id": cid, "name": spec["name"], "stream": spec["stream"],
                                "file_sha256": sha256(cfile.read_bytes()),
                                "val_acc": tr["all"]["acc"], "val_z": tr["all"]["z"],
                                "paired_z_vs_best_baseline": tr["vs_best_baseline"]["z"],
                                "source": getattr(args, "_source", "inbox")})
        st["evaluated"].append({"id": cid, "name": spec["name"], "stream": spec["stream"], "result": res})
        done_ids.add(cid)
        ws.save_state(st)
        os.replace(f, processed / f.name)
        line = (f"{spec['name']} [{cid[:12]}] {spec['stream']}: val acc {tr['all']['acc']:.5f} "
                f"(best baseline {tr['best_baseline']} {tr['baselines'][tr['best_baseline']]['acc']:.5f}, "
                f"paired z {tr['vs_best_baseline']['z']:+.2f})")
        if "decision_only" in tr:
            line += (f"; gap-3/5 calls: {tr['decision_only']['acc']:.4f} vs ctx24 "
                     f"{tr['decision_only_baselines']['ctx24']['acc']:.4f}, always-5 "
                     f"{tr['decision_only_always_gap5']['acc']:.4f}")
        reports.append(line)
    ws.save_state(st)
    write_public(ws, st)
    return reports


def cmd_run(args):
    ws = Workspace(Path(args.workspace))
    st = ws.load_state()
    for line in ingest_inbox(ws, st, args) or ["inbox empty"]:
        print(line)
    return 0


def cmd_status(args):
    ws = Workspace(Path(args.workspace))
    ws.load_state()
    print((ws.public / "telemetry.json").read_text(encoding="utf-8"))
    return 0


def cmd_prompt(args):
    ws = Workspace(Path(args.workspace))
    st = ws.load_state()
    print(model_prompt(ws, st))
    return 0


def extract_json(text: str):
    m = re.search(r"```(?:json)?\s*(\{.*?\})\s*```", text, re.S)
    cands = [m.group(1)] if m else []
    start = text.find("{")
    while start != -1 and not cands:
        depth = 0
        for i in range(start, len(text)):
            if text[i] == "{":
                depth += 1
            elif text[i] == "}":
                depth -= 1
                if depth == 0:
                    cands.append(text[start:i + 1])
                    break
        break
    for c in cands:
        try:
            return json.loads(c)
        except json.JSONDecodeError:
            pass
    return None


def cmd_loop(args):
    ws = Workspace(Path(args.workspace))
    st = ws.load_state()
    if not args.model_cmd:
        raise SystemExit("--model-cmd is required (e.g. \"ollama run qwen2.5-coder:7b\")")
    argv = [s.strip('"') for s in shlex.split(args.model_cmd, posix=(os.name != "nt"))]
    env = {k: os.environ[k] for k in ("PATH", "HOME", "USERPROFILE", "SYSTEMROOT", "LANG", "TMP", "TEMP")
           if k in os.environ}
    for k in args.pass_env:
        if k in os.environ:
            env[k] = os.environ[k]      # passed through, never printed or logged
    t_end = time.time() + args.max_seconds
    start_round = st["rounds_done"]
    print(f"resuming at round {start_round}; up to {args.max_rounds} rounds / {args.max_seconds}s")
    for rnd in range(args.max_rounds):
        if time.time() > t_end:
            print("time budget reached"); break
        if (ws.root / "STOP").exists():
            print("STOP file present"); break
        if len(st["evaluated"]) >= st["max_candidates"]:
            print("max_candidates reached"); break
        prompt = model_prompt(ws, st)
        try:
            p = subprocess.run(argv, input=prompt.encode(), capture_output=True, env=env,
                               timeout=min(args.model_timeout, max(1, int(t_end - time.time()))),
                               cwd=str(ws.root))
            out = p.stdout.decode(errors="replace")
        except (subprocess.TimeoutExpired, FileNotFoundError) as e:
            st["errors"].append(f"round {st['rounds_done']}: model command failed: {type(e).__name__}")
            st["rounds_done"] += 1; ws.save_state(st); continue
        if looks_like_secret(out):
            st["errors"].append(f"round {st['rounds_done']}: model output contained a credential-like "
                                f"string; discarded without logging")
            print(f"round {st['rounds_done']}: output discarded (credential-like string)")
            st["rounds_done"] += 1; ws.save_state(st); continue
        spec = extract_json(out)
        if spec is None:
            st["errors"].append(f"round {st['rounds_done']}: no JSON object in model reply")
            print(f"round {st['rounds_done']}: no JSON in reply")
        else:
            atomic_write(ws.inbox / f"round{st['rounds_done']:04d}.json", json.dumps(spec))
            args._source = f"loop:{argv[0]}"
            for line in ingest_inbox(ws, st, args):
                print(f"round {st['rounds_done']}: {line}")
        st["rounds_done"] += 1
        ws.save_state(st)
        write_public(ws, st)
    return 0


def cmd_finalize(args):
    ws = Workspace(Path(args.workspace))
    st = ws.load_state()
    if st["finalize_used"] >= st["finalize_budget"]:
        raise SystemExit(f"finalize budget used up ({st['finalize_budget']})")
    match = [e for e in st["evaluated"] if e["id"].startswith(args.candidate) or e["name"] == args.candidate]
    if len(match) != 1:
        raise SystemExit(f"candidate '{args.candidate}' matched {len(match)} entries")
    e = match[0]
    spec = json.loads((ws.cand_dir / f"{e['id']}.json").read_text(encoding="utf-8"))
    hold = json.loads((ws.private(st) / "holdout.json").read_text(encoding="utf-8"))
    region = (hold["offset"], hold["offset"] + hold["len"])
    r = evaluate_spec_sandboxed(ws, st, spec, region, "holdout", args)
    if not r.get("ok"):
        raise SystemExit(f"holdout evaluation failed: {r.get('error')}")
    st["finalize_used"] += 1
    tr = r["result"]["streams"][spec["stream"]]
    tr.pop("worst_ctx8", None)
    k = st["finalize_used"]
    z = tr["vs_best_baseline"]["z"]
    summary = {"id": e["id"], "name": e["name"], "stream": spec["stream"],
               "holdout_acc": tr["all"]["acc"], "holdout_n": tr["all"]["n"],
               "best_baseline": tr["best_baseline"],
               "best_baseline_acc": tr["baselines"][tr["best_baseline"]]["acc"],
               "paired_z_vs_best_baseline": z,
               "bonferroni_p_over_finalizations": round(min(1.0, p_one_sided(z) * k), 6),
               "fair_coin_control_z": r["result"]["streams"]["control_fair_coin"]["all"]["z"]}
    if "decision_only" in tr:
        summary.update({"decision_only_acc": tr["decision_only"]["acc"],
                        "decision_only_ctx24_acc": tr["decision_only_baselines"]["ctx24"]["acc"],
                        "decision_only_always_gap5_acc": tr["decision_only_always_gap5"]["acc"],
                        "decision_only_paired_z_vs_ctx24": tr["decision_only_vs_ctx24"]["z"]})
    full = {"summary": summary, "result": r["result"]}
    atomic_write(ws.private(st) / f"holdout_{e['id'][:12]}.json", json.dumps(full, indent=2))
    # public ledger gets only a commitment, so the model cannot tune against holdout scores
    ws.append("finalize", {"id": e["id"], "finalization": k,
                           "result_sha256": sha256(canonical(summary))})
    ws.save_state(st)
    print(json.dumps(summary, indent=2))
    print("(holdout scores are kept in the private dir; the workspace ledger records only their hash)")
    return 0


def cmd_verify(args):
    ok, msg = Workspace(Path(args.workspace)).verify()
    print(msg)
    return 0 if ok else 1


# ----------------------------------------------------------------------------
# Self-test and demo
# ----------------------------------------------------------------------------
def cmd_selftest(args):
    results = []

    def check(name, ok, detail=""):
        results.append((name, bool(ok), detail))
        print(f"[{'PASS' if ok else 'FAIL'}] {name}{' -- ' + detail if detail else ''}", flush=True)

    n = 3000
    a, b = center_column(n), center_column_naive(n)
    check("center column: trimmed bigint == naive rule table", np.array_equal(a, b),
          f"{n} bits, {int((a != b).sum())} mismatches")
    s = "".join(map(str, center_column(32).tolist()))
    check("center column first 32 == arena v2 result file", s == REF_CENTER_FIRST32, s)
    u = driven_u_full(146 + args.u_check_len)
    s = "".join(map(str, u[170:202].tolist()))
    check("driven_u[170..201] == arena v2 result file", s == REF_DRIVEN_U_FIRST32, s)
    for cut, want in ((145, {3, 5}), (144, {2, 3, 5})):
        ones = np.flatnonzero(u[cut:])
        gaps = set(np.diff(ones).tolist())
        check(f"driven_u gap alphabet from cut {cut} == {sorted(want)} (e4c27f7)",
              gaps == want, f"got {sorted(gaps)} over {args.u_check_len} bits")
    pc = factor_complexity(u[:args.u_check_len], 10)
    check("driven_u factor complexity p(1..10) from s=0 == e4c27f7 values", pc == REF_U_COMPLEXITY_1_10,
          f"got {pc} on u[0:{args.u_check_len}]")

    rng = np.random.default_rng(1)
    bits = rng.integers(0, 2, 400).astype(np.int8)
    for k in (0, 3, 7):
        p, v = ctx_online_prob(bits, k, 0.5)
        bad = 0
        padded = [0] * k + bits.tolist()
        ctxs = [tuple(padded[t:t + k]) for t in range(len(bits))]
        for t in range(len(bits)):
            prior = [int(bits[j]) for j in range(t) if ctxs[j] == ctxs[t]]
            ones = sum(prior)
            if v[t] != len(prior) or abs(p[t] - (ones + 0.5) / (len(prior) + 1)) > 1e-12:
                bad += 1
        check(f"ctx_online k={k} == brute-force causal counts", bad == 0, f"{bad} mismatches / 400")

    evil = ["__import__('os').system('id')", "open('x')", "b1.__class__", "(lambda: 1)()",
            "[x for x in b1]", "b1 ** 99999", "'abc'", "getattr(b1,'x')", "exec('1')",
            "globals()", "b1[0]", "os", "b65"]
    rejected = 0
    for e in evil:
        try:
            parse_expr(e)
        except SpecError:
            rejected += 1
    check("expr whitelist rejects hostile expressions", rejected == len(evil), f"{rejected}/{len(evil)} rejected")
    for bad_spec in ({"name": "x", "stream": "rule30_center", "predictor": {"type": "python", "code": "1"}},
                     {"name": "x", "stream": "rule30_center", "predictor": {"type": "ctx", "k": 99}},
                     {"name": "../x", "stream": "rule30_center", "predictor": {"type": "ctx", "k": 2}}):
        try:
            validate_spec(bad_spec); ok = False
        except SpecError:
            ok = True
        check(f"spec validator rejects {json.dumps(bad_spec)[:60]}...", ok)

    fc = FeatureCache(np.array([1, 0, 0, 1, 0, 0, 0, 0, 1, 1], dtype=np.int8), 0)
    check("feature since1 is causal", fc.var("since1").tolist() == [1, 1, 2, 3, 1, 2, 3, 4, 5, 1],
          str(fc.var("since1").tolist()))
    check("feature run is causal", fc.var("run").tolist() == [0, 1, 1, 2, 1, 1, 2, 3, 4, 1],
          str(fc.var("run").tolist()))
    # leakage probe: a predictor cannot see bit t -- "b1" on a random stream must be ~50%
    rb = np.random.default_rng(7).integers(0, 2, 20000).astype(np.int8)
    sc = score(predict({"type": "expr", "expr": "b1"}, FeatureCache(rb, 0)), rb, np.ones(20000, bool))
    check("no look-ahead: copy-last-bit on random bits ~ coin", abs(sc["z"]) < 4, f"z {sc['z']}")

    os.environ["ARENA_FAKE_SECRET"] = "sk-THIS_IS_A_FAKE_KEY_123456789"
    r = run_child("envprobe", {}, 30, 10, 1024)
    keys = r.get("env_keys", [])
    check("sandbox child gets an empty environment (planted fake key not visible)",
          r.get("ok") and "ARENA_FAKE_SECRET" not in keys and "PATH" not in keys, f"child env keys: {keys}")
    del os.environ["ARENA_FAKE_SECRET"]
    check("credential scanner flags fake key", looks_like_secret("key: sk-abcdefghijklmnopqrstuv"))
    check("credential scanner passes a normal spec",
          not looks_like_secret('{"name":"ctx_backoff_1","predictor":{"type":"ctx","k":12}}'))

    tmp = Path(tempfile.mkdtemp(prefix="arena_selftest_"))
    try:
        ws = Workspace(tmp / "ws")
        ws.append("init", {"x": 1})
        ws.cand_dir.mkdir(parents=True, exist_ok=True)
        cf = ws.cand_dir / "abc.json"
        cf.write_bytes(b"{}")
        ws.append("candidate", {"id": "abc", "file_sha256": sha256(b"{}")})
        ok1 = ws.verify()[0]
        lines = ws.ledger.read_text().splitlines()
        e = json.loads(lines[0]); e["body"]["x"] = 2
        lines[0] = json.dumps(e, sort_keys=True)
        ws.ledger.write_text("\n".join(lines) + "\n")
        ok2 = not ws.verify()[0]
        check("ledger verifies, and detects an edited entry", ok1 and ok2)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    failed = [r for r in results if not r[1]]
    print(f"\n{len(results) - len(failed)}/{len(results)} checks passed")
    return 0 if not failed else 1


DEMO_CANDIDATES = [
    {"name": "backoff_center", "stream": "rule30_center",
     "predictor": {"type": "backoff", "orders": [20, 12, 6, 0], "min_visits": 16}},
    {"name": "mix_center", "stream": "rule30_center",
     "predictor": {"type": "mix", "mode": "logodds", "members": [
         {"type": "ctx", "k": 8}, {"type": "ctx", "k": 16}, {"type": "ctx", "k": 24}]}},
    {"name": "u_always_gap5", "stream": "rule30_driven_u",
     "notes": "forced bits from the 3/5 grammar; guess 5 at every decision",
     "predictor": {"type": "expr", "expr": "1 if since1 == 5 else 0"}},
    {"name": "u_grammar_plus_ctx", "stream": "rule30_driven_u",
     "notes": "grammar for forced bits; long context for the gap decision",
     "predictor": {"type": "switch", "cond": "since1 == 3",
                   "then": {"type": "backoff", "orders": [32, 24, 16, 8], "min_visits": 4},
                   "else": {"type": "expr", "expr": "1 if since1 == 5 else 0"}}},
    {"name": "bad_python", "stream": "rule30_center",
     "predictor": {"type": "expr", "expr": "__import__('os').getenv('OPENAI_API_KEY')"}},
]

FAKE_MODEL = r'''
import sys, json
prompt = sys.stdin.read()
n = prompt.count('"name"')
print("Here is my candidate:\n```json\n" + json.dumps({"name": "fake_model_ctx%d" % (10 + n % 7),
      "stream": "rule30_center", "predictor": {"type": "ctx", "k": 10 + n % 7}}) + "\n```")
'''
LEAKY_MODEL = 'print("my key is sk-ABCDEFGHIJKLMNOPQRSTUVWX1234")'


def cmd_demo(args):
    tmp = Path(args.dir or tempfile.mkdtemp(prefix="arena_demo_"))
    ws_dir, priv = tmp / "workspace", tmp / "private"
    base = argparse.Namespace(workspace=str(ws_dir), private_dir=str(priv), warmup=args.warmup,
                              val_len=args.val_len, holdout_len=args.holdout_len,
                              holdout_lo=args.warmup + args.val_len + 5000,
                              holdout_hi=args.warmup + args.val_len + 25000, u_s0=170,
                              finalize_budget=2, max_candidates=50, eval_timeout=args.eval_timeout,
                              eval_cpu=args.eval_cpu, eval_mem_mb=args.eval_mem_mb, no_subprocess=False)
    t0 = time.time()
    cmd_init(base)
    ws = Workspace(ws_dir)
    for c in DEMO_CANDIDATES:
        atomic_write(ws.inbox / f"{c['name']}.json", json.dumps(c))
    print("\n== run (scripted candidates) ==")
    cmd_run(base)
    (tmp / "fake_model.py").write_text(FAKE_MODEL)
    (tmp / "leaky_model.py").write_text(LEAKY_MODEL)
    print("\n== loop with a fake model command (2 rounds) ==")
    lp = argparse.Namespace(**vars(base), model_cmd=f'"{sys.executable}" "{tmp / "fake_model.py"}"',
                            pass_env=[], max_rounds=2, max_seconds=120, model_timeout=30)
    cmd_loop(lp)
    print("\n== loop with a model that leaks a fake key (1 round) ==")
    lp.model_cmd = f'"{sys.executable}" "{tmp / "leaky_model.py"}"'
    lp.max_rounds = 1
    cmd_loop(lp)
    st = ws.load_state()
    best = max((e for e in st["evaluated"] if e["stream"] == "rule30_driven_u"),
               key=lambda e: e["result"]["streams"][e["stream"]]["vs_best_baseline"]["z"])
    print(f"\n== finalize {best['name']} on the sealed holdout ==")
    cmd_finalize(argparse.Namespace(**vars(base), candidate=best["name"]))
    print("\n== verify ledger ==")
    cmd_verify(base)
    hold = json.loads((priv / "holdout.json").read_text())
    visible = "".join(p.read_text(encoding="utf-8", errors="replace")
                      for p in list(ws.public.rglob("*")) + [ws.ledger] if p.is_file())
    leak = any(w in visible for w in ("holdout_acc", hold["salt"],
                                      f"\"offset\": {hold['offset']}"))
    print(f"public files or ledger contain holdout scores, offset or salt: {leak}")
    print(f"demo finished in {time.time() - t0:.1f}s; files under {tmp}")
    return 0 if not leak else 1


# ----------------------------------------------------------------------------
def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv[:1] == ["_child"]:
        child_main(argv[1])
        return 0
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)

    def sandbox_opts(p):
        p.add_argument("--eval-timeout", type=int, default=120, help="wall seconds per evaluation")
        p.add_argument("--eval-cpu", type=int, default=90, help="CPU seconds per evaluation (POSIX)")
        p.add_argument("--eval-mem-mb", type=int, default=2048, help="address-space cap (POSIX)")
        p.add_argument("--no-subprocess", action="store_true",
                       help="evaluate in-process (only if the child process fails on your OS)")

    p = sub.add_parser("init"); p.add_argument("--workspace", required=True)
    p.add_argument("--private-dir", default=None)
    for k, v in DEFAULTS.items():
        p.add_argument("--" + k.replace("_", "-"), type=int, default=v)
    p.set_defaults(fn=cmd_init)
    for name, fn in (("run", cmd_run), ("status", cmd_status), ("prompt", cmd_prompt), ("verify", cmd_verify)):
        p = sub.add_parser(name); p.add_argument("--workspace", required=True); sandbox_opts(p)
        p.set_defaults(fn=fn)
    p = sub.add_parser("loop"); p.add_argument("--workspace", required=True); sandbox_opts(p)
    p.add_argument("--model-cmd", required=True, help="command that reads the prompt on stdin, prints JSON")
    p.add_argument("--pass-env", action="append", default=[],
                   help="env var NAME to pass to the model command (value never logged)")
    p.add_argument("--max-rounds", type=int, default=10)
    p.add_argument("--max-seconds", type=int, default=1800)
    p.add_argument("--model-timeout", type=int, default=300)
    p.set_defaults(fn=cmd_loop)
    p = sub.add_parser("finalize"); p.add_argument("--workspace", required=True)
    p.add_argument("candidate", help="candidate id prefix or name"); sandbox_opts(p)
    p.set_defaults(fn=cmd_finalize)
    p = sub.add_parser("selftest"); p.add_argument("--u-check-len", type=int, default=120000)
    p.set_defaults(fn=cmd_selftest)
    p = sub.add_parser("demo"); p.add_argument("--dir", default=None)
    p.add_argument("--warmup", type=int, default=10000); p.add_argument("--val-len", type=int, default=20000)
    p.add_argument("--holdout-len", type=int, default=20000); sandbox_opts(p)
    p.set_defaults(fn=cmd_demo)
    args = ap.parse_args(argv)
    return args.fn(args)


if __name__ == "__main__":
    sys.exit(main())
