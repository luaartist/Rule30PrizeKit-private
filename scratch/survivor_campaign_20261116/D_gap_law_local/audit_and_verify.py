"""Independent Python audit:
1. Complete BFS table across w=1..20 for both t0=293 (s=146) and t0=301 (s=150), for gap and weak laws.
2. Independent cell-by-cell simulation verifying the w=15 violating inflow counterexamples
   (both t0=293 len 108 and t0=301 len 100) and documenting why w=16 is sharp.
3. Trap structure analysis (SCCs, transient vs recurrent states, parity/counter counts, branching).
"""
import json
import time
from collections import deque, Counter

# --- Independent exact Rule 30 simulation (explicit list-of-bools, no bit-masking) ---
def r30(a: bool, b: bool, c: bool) -> bool:
    return a ^ (b or c)

def alt_col(t: int) -> bool:
    return (t % 2) == 0

def sim_drv_lists(T_max: int):
    """Exact list-of-bools simulation of drv altCol empty from t=0..T_max."""
    rows = [[True]]  # t=0: col 0 = altCol 0 = True, col >=1 = False
    for t in range(T_max):
        prev = rows[-1]
        # extend with two False cells on the right
        ext = prev + [False, False]
        nxt = [alt_col(t + 1)]
        for p in range(1, t + 2):
            a = ext[p - 1]
            b = ext[p]
            c = ext[p + 1]
            nxt.append(r30(a, b, c))
        rows.append(nxt)
    return rows

rows_list = sim_drv_lists(420)
v_list = [rows_list[2 * s + 1][1] for s in range(210)]
ref_str = open("../data/u_empty_S20000.txt").read().strip()
assert "".join("1" if x else "0" for x in v_list) == ref_str[:len(v_list)]

def get_strip(t: int, w: int):
    r = rows_list[t]
    return tuple(r[p] if p < len(r) else False for p in range(1, w + 1))

def step_strip_list(strip, e: bool, x: bool):
    ext = [e] + list(strip) + [x]
    return tuple(r30(ext[i], ext[i + 1], ext[i + 2]) for i in range(len(strip)))

def verify_counterexample(t0: int, w: int, inflow_str: str):
    """Independently simulate the abstract width-w system from t0 with inflow_str."""
    strip = get_strip(t0, w)
    t = t0
    s0 = (t0 - 1) // 2
    sb0 = max(s for s in range(146, s0 + 1) if v_list[s])
    blacks = [sb0]
    emitted = []
    trace = []
    for step_idx, ch in enumerate(inflow_str):
        x = (ch == "1")
        e = alt_col(t)
        nxt_strip = step_strip_list(strip, e, x)
        t += 1
        strip = nxt_strip
        if t % 2 == 1:
            s = (t - 1) // 2
            b = strip[0]
            emitted.append((s, b))
            if b:
                blacks.append(s)
        trace.append({
            "step": step_idx + 1,
            "t": t,
            "x": int(x),
            "strip": "".join("1" if z else "0" for z in strip),
        })
    gaps = [blacks[i + 1] - blacks[i] for i in range(len(blacks) - 1)]
    return {
        "t0": t0,
        "w": w,
        "inflow": inflow_str,
        "inflow_len": len(inflow_str),
        "start_strip": "".join("1" if z else "0" for z in get_strip(t0, w)),
        "blacks": blacks,
        "gaps": gaps,
        "all_prior_gaps_in_35": all(g in (3, 5) for g in gaps[:-1]),
        "violating_gap": gaps[-1] if gaps and gaps[-1] not in (3, 5) else None,
        "last_12_steps": trace[-12:],
    }

# Load recorded w=15 counterexamples from earlier JSON artifacts
log_293 = json.load(open("bfs_gap_t293_w14-16.json", encoding="utf-8"))
ce_293 = next(r for r in log_293 if r["w"] == 15)
log_301_w15 = json.load(open("bfs_gap_t301_w15-17.json", encoding="utf-8"))
ce_301 = next(r for r in log_301_w15 if r["w"] == 15)

audit_293 = verify_counterexample(293, 15, ce_293["inflow"])
audit_301 = verify_counterexample(301, 15, ce_301["inflow"])
assert audit_293["all_prior_gaps_in_35"] and audit_293["violating_gap"] == 2
assert audit_301["all_prior_gaps_in_35"] and audit_301["violating_gap"] == 2

w15_audit = {"t0_293": audit_293, "t0_301": audit_301}
with open("w15_counterexample_audit.json", "w") as f:
    json.dump(w15_audit, f, indent=1)

# --- Check what happens to the w=15 violating path when tracked in w=16 ---
# Find the earliest step where the w=15 violating inflow diverges from any valid w=16 state!
from trap_bfs import bfs, actual_state, counter_at, step

def check_w15_inflow_in_w16(t0: int, inflow_str: str):
    """Compare states along the w=15 violating inflow against the closed w=16 trap."""
    # Build w=16 closed state set (with bit 15 stripped to compare low 15 bits)
    start16 = (actual_state(t0, 16), t0 % 2, counter_at(t0))
    seen16 = {start16}
    dq = deque([start16])
    while dq:
        st, par, c = dq.popleft()
        for x in (0, 1):
            ns = step(st, par, x, 16)
            npar = 1 - par
            nc = c
            if npar == 1:
                b = ns & 1
                nc = 0 if b else c + 1
            nn = (ns, npar, nc)
            if nn not in seen16:
                seen16.add(nn)
                dq.append(nn)
    proj15 = {(st & 0x7FFF, par, c) for (st, par, c) in seen16}

    st15 = actual_state(t0, 15)
    par15 = t0 % 2
    c15 = counter_at(t0)
    first_outside = None
    for idx, ch in enumerate(inflow_str):
        x = int(ch)
        st15 = step(st15, par15, x, 15)
        par15 = 1 - par15
        if par15 == 1:
            b = st15 & 1
            c15 = 0 if b else c15 + 1
        if (st15, par15, c15) not in proj15 and first_outside is None:
            first_outside = {
                "step": idx + 1,
                "t": t0 + idx + 1,
                "st15_bin": bin(st15)[2:].zfill(15)[::-1],
                "par": par15,
                "c": c15,
            }
    return {
        "w16_closed_size": len(seen16),
        "w16_proj15_size": len(proj15),
        "first_step_outside_w16_proj15": first_outside,
    }

div_293 = check_w15_inflow_in_w16(293, ce_293["inflow"])
div_301 = check_w15_inflow_in_w16(301, ce_301["inflow"])
w15_audit["sharpness_vs_w16"] = {"t0_293": div_293, "t0_301": div_301}
with open("w15_counterexample_audit.json", "w") as f:
    json.dump(w15_audit, f, indent=1)

# --- Full BFS tables w=1..20 for t0=293 (gap & weak) and t0=301 (gap) ---
def run_bfs_table(t0: int, law: str, ws):
    out = []
    for w in ws:
        a = time.time()
        r = bfs(w, t0, law)
        r["sec"] = round(time.time() - a, 3)
        if "inflow" in r:
            r["inflow_len"] = len(r["inflow"])
            r["inflow"] = "".join(map(str, r["inflow"]))
        out.append(r)
    return out

t293_gap = run_bfs_table(293, "gap", range(1, 21))
t293_weak = run_bfs_table(293, "weak", range(1, 21))
t301_gap = run_bfs_table(301, "gap", range(1, 21))

json.dump(t293_gap, open("bfs_gap_t293_w1-20.json", "w"), indent=1)
json.dump(t293_weak, open("bfs_weak_t293_w1-20.json", "w"), indent=1)
json.dump(t301_gap, open("bfs_gap_t301_w1-20_complete.json", "w"), indent=1)

# --- Trap structure analysis for w=16, t0=293 and t0=301 ---
def tarjan_sccs(nodes_list, adj):
    index = 0
    indices = {}
    lowlink = {}
    stack = []
    on_stack = set()
    sccs = []
    # Iterative Tarjan to avoid recursion limit on 1727 nodes
    for root in nodes_list:
        if root in indices:
            continue
        call_stack = [(root, 0)]
        indices[root] = lowlink[root] = index
        index += 1
        stack.append(root)
        on_stack.add(root)
        while call_stack:
            v, ni = call_stack[-1]
            nbrs = adj[v]
            if ni < len(nbrs):
                call_stack[-1] = (v, ni + 1)
                w = nbrs[ni]
                if w not in indices:
                    indices[w] = lowlink[w] = index
                    index += 1
                    stack.append(w)
                    on_stack.add(w)
                    call_stack.append((w, 0))
                elif w in on_stack:
                    lowlink[v] = min(lowlink[v], indices[w])
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    lowlink[parent] = min(lowlink[parent], lowlink[v])
                if lowlink[v] == indices[v]:
                    scc = []
                    while True:
                        w = stack.pop()
                        on_stack.remove(w)
                        scc.append(w)
                        if w == v:
                            break
                    sccs.append(scc)
    return sccs

def analyze_trap(t0: int):
    start = (actual_state(t0, 16), t0 % 2, counter_at(t0))
    seen = {start}
    adj = {}
    dq = deque([start])
    depth = {start: 0}
    while dq:
        node = dq.popleft()
        st, par, c = node
        adj[node] = []
        for x in (0, 1):
            ns = step(st, par, x, 16)
            npar = 1 - par
            nc = c
            if npar == 1:
                b = ns & 1
                nc = 0 if b else c + 1
            nn = (ns, npar, nc)
            adj[node].append(nn)
            if nn not in seen:
                seen.add(nn)
                depth[nn] = depth[node] + 1
                dq.append(nn)
    nodes = list(seen)
    sccs = tarjan_sccs(nodes, adj)
    scc_sizes = sorted([len(s) for s in sccs], reverse=True)
    nontrivial_sccs = [s for s in sccs if len(s) > 1 or s[0] in adj[s[0]]]
    # Check deterministic vs branching transitions
    same_succ = sum(1 for v in nodes if adj[v][0] == adj[v][1])
    same_out_bit = sum(1 for v in nodes if v[1] == 0 and ((adj[v][0][0] & 1) == (adj[v][1][0] & 1)))
    # Check actual trajectory states visited in t in [t0..5000]
    actual_visited = set()
    for t in range(t0, 5000):
        actual_visited.add((actual_state(t, 16), t % 2, counter_at(t)))
    return {
        "t0": t0,
        "closed_size": len(nodes),
        "max_bfs_depth": max(depth.values()),
        "distinct_masks": len({v[0] for v in nodes}),
        "distinct_mask_par": len({(v[0], v[1]) for v in nodes}),
        "by_par": dict(Counter(v[1] for v in nodes)),
        "by_c": dict(sorted(Counter(v[2] for v in nodes).items())),
        "num_sccs": len(sccs),
        "nontrivial_scc_sizes": sorted([len(s) for s in nontrivial_sccs], reverse=True),
        "num_transient_singleton_sccs": len(sccs) - len(nontrivial_sccs),
        "nodes_with_identical_succ0_succ1": same_succ,
        "even_nodes_with_forced_col1_next": same_out_bit,
        "even_nodes_total": sum(1 for v in nodes if v[1] == 0),
        "actual_visited_t0_to_5000": len(actual_visited),
        "actual_visited_subset_of_trap": actual_visited <= seen,
    }

struct_summary = {
    "t0_293": analyze_trap(293),
    "t0_301": analyze_trap(301),
}
json.dump(struct_summary, open("trap_structure_summary.json", "w"), indent=1)

# Write human-readable log
lines = [
    "=== w=15 Counterexample Audit ===",
    f"t0=293, w=15, len={audit_293['inflow_len']}: blacks={audit_293['blacks']}, gaps={audit_293['gaps']}",
    f"t0=293 sharpness vs w=16: {json.dumps(div_293)}",
    f"t0=301, w=15, len={audit_301['inflow_len']}: blacks={audit_301['blacks']}, gaps={audit_301['gaps']}",
    f"t0=301 sharpness vs w=16: {json.dumps(div_301)}",
    "",
    "=== Trap Structure Summary ===",
    json.dumps(struct_summary, indent=1),
    "",
    "=== BFS Gap t0=293 w=1..20 ===",
]
for r in t293_gap:
    lines.append(json.dumps(r))
lines.append("")
lines.append("=== BFS Gap t0=301 w=1..20 ===")
for r in t301_gap:
    lines.append(json.dumps(r))
lines.append("")
lines.append("=== BFS Weak t0=293 w=1..20 ===")
for r in t293_weak:
    lines.append(json.dumps(r))

open("log_audit_and_verify.txt", "w").write("\n".join(lines))
print("\n".join(lines[:15]))
print("Completed audit_and_verify.py successfully.")
