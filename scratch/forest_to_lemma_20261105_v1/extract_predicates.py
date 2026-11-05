#!/usr/bin/env python3
"""
extract_predicates.py -- reverse-engineer the 400 trees into explicit, inspectable predicates
on RAW BINARY input, and measure the forest's actual capacity.

WHY BINARY IS SPECIAL (exact, not approximate)
The probe encodes bit b in {0,1} as feature value b - 0.5 in {-0.5, +0.5}. Every split is
`features[i] <= t` with fixed float t, so on this two-point domain it reduces exactly to:

    t < -0.5          -> IMPOSSIBLE  (body never taken)
    -0.5 <= t < +0.5  -> bit_i == 0  (only -0.5 passes)
    t >= +0.5         -> TAUTOLOGY   (body always taken)

Many thresholds lie far outside [-0.5, +0.5] (e.g. -1.963744, +2.130208), so those splits
are constant and their subtrees are UNREACHABLE on binary input.
"""

import hashlib, json, re, statistics, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = Path("C:/Users/walla/source/repos/springboard/models/grok_400_trees.py")
LO, HI = -0.5, 0.5
SHA = hashlib.sha256(MODEL.read_bytes()).hexdigest()
NAMES = ([f"randomforest_tree{i}" for i in range(200)] +
         [f"extratrees_tree{i}" for i in range(200)])

IF_RE = re.compile(r'^(\s*)if features\[(\d+)\] <= (-?[0-9]+(?:\.[0-9]+)?):\s*$')
RET_RE = re.compile(r'^(\s*)return (-?[0-9]+\.[0-9]+)\s*$')
DEF_RE = re.compile(r'^def ([A-Za-z0-9_]+)\(features\):\s*$')


def parse_tree(lines, start):
    n = len(lines)
    state = [start + 1]

    def block(indent):
        out = []
        while state[0] < n:
            line = lines[state[0]]
            if not line.strip():
                state[0] += 1; continue
            cur = len(line) - len(line.lstrip())
            if cur < indent:
                return out
            m = IF_RE.match(line)
            if m:
                fidx, thr = int(m.group(2)), float(m.group(3))
                state[0] += 1
                body = block(cur + 1)
                els = None
                while state[0] < n and not lines[state[0]].strip():
                    state[0] += 1
                if state[0] < n and lines[state[0]].strip() == 'else:':
                    ei = len(lines[state[0]]) - len(lines[state[0]].lstrip())
                    if ei == cur:
                        state[0] += 1
                        els = block(ei + 1)
                out.append(('if', fidx, thr, body, els))
                continue
            m = RET_RE.match(line)
            if m:
                out.append(('ret', float(m.group(2))))
                state[0] += 1; continue
            if line.strip() == 'else:':
                return out
            state[0] += 1
        return out

    ind0 = len(lines[start]) - len(lines[start].lstrip())
    return block(ind0 + 1)


print("parsing 400 trees...", flush=True)
raw = open(MODEL, encoding="utf-8", errors="replace").read().split("\n")
starts = {}
for i, ln in enumerate(raw):
    m = DEF_RE.match(ln)
    if m and m.group(1) in NAMES:
        starts[m.group(1)] = i
TREES_AST = {nm: parse_tree(raw, starts[nm]) for nm in NAMES}
raw = None
print("  parsed", flush=True)


def classify(thr):
    if thr < LO:  return 'IMPOSSIBLE'
    if thr >= HI: return 'TAUTOLOGY'
    return 'BIT0'


def walk(bl, live):
    """Count leaves reachable on binary input; record live positions. Iterative: trees are deep."""
    cnt = 0
    stack = [bl]
    while stack:
        cur = stack.pop()
        for node in cur:
            if node[0] == 'ret':
                cnt += 1
                continue
            _, fidx, thr, body, els = node
            k = classify(thr)
            if k == 'IMPOSSIBLE':
                if els is not None:
                    stack.append(els)
            elif k == 'TAUTOLOGY':
                stack.append(body)
            else:
                live.add(fidx)
                stack.append(body)
                if els is not None:
                    stack.append(els)
    return cnt


def count_all(bl):
    c = 0
    stack = [bl]
    while stack:
        cur = stack.pop()
        for node in cur:
            if node[0] == 'ret':
                c += 1
            else:
                stack.append(node[3])          # body
                if node[4] is not None:        # els
                    stack.append(node[4])
    return c


per_tree = []
for nm in NAMES:
    live = set()
    reach = walk(TREES_AST[nm], live)
    per_tree.append({"tree": nm, "live_bits": sorted(live), "n_live": len(live),
                     "reachable_leaves": reach, "source_leaves": count_all(TREES_AST[nm])})

live_all = sorted({p for d in per_tree for p in d["live_bits"]})
const_trees = [d["tree"] for d in per_tree if d["n_live"] == 0]
reach_sum = sum(d["reachable_leaves"] for d in per_tree)
tot_leaves = sum(d["source_leaves"] for d in per_tree)
nls = [d['n_live'] for d in per_tree]

print()
print("== CAPACITY ON RAW BINARY INPUT ==")
print(f"  model sha256               : {SHA}")
print(f"  leaves in source           : {tot_leaves}")
print(f"  leaves REACHABLE on binary  : {reach_sum}  ({100*reach_sum/tot_leaves:.1f} %)")
print(f"  positions ever live        : {len(live_all)} of 100")
print(f"  trees constant on binary   : {len(const_trees)} of 400")
print(f"  live-bit count per tree    : min {min(nls)}  median {statistics.median(nls)}  max {max(nls)}")
print(f"  trees with n_live <= 5     : {sum(1 for x in nls if x <= 5)}/400")
print(f"  live positions             : {live_all}")

(HERE / "capacity_summary.json").write_text(json.dumps({
    "model_sha256": SHA, "encoding": "bit b -> b - 0.5 in {-0.5,+0.5}",
    "reduction_rule": {"t < -0.5": "IMPOSSIBLE", "-0.5 <= t < 0.5": "bit_i == 0",
                       "t >= 0.5": "TAUTOLOGY"},
    "leaves_in_source": tot_leaves, "leaves_reachable_on_binary": reach_sum,
    "live_positions": live_all, "n_live_positions": len(live_all),
    "constant_trees": len(const_trees), "per_tree": per_tree}, indent=1), encoding="utf-8")
print()
print("  wrote capacity_summary.json")