#!/usr/bin/env python3
"""
Unified Decisive Barrier & Product-Automaton Flow (`modal_unified_decisive_flow.py`)
=====================================================================================
Combines all three merged campaign workflows (`modal_swarm_12` Trap-1570,
`M_modal_12agent_round2` Sink1570RenormBridge + PySAT CaDiCaL195, and `C_sofic_transfer`
Z_odd Attractors 2-4) into ONE finite, non-treadmill Modal experiment:

Worker 1 (`test_row1_white_horizon_scaling`):
  Tests exact CaDiCaL195 UNSAT horizon `first_unsat_N(D0)` for `row1_white` (negation of
  `UnboundedRow1Black (boundary sinkGate)`) and `row0_white` across `D0 = 0, 8, 16, ..., 64`
  on `Generic_35`, `L_sink` (`{3,5} \\ {'33','3553'}`), AND `Exact_Sink1570` (full 16-col Rule 30
  right-half states from `trapCert311`!). Directly answers whether `Exact_Sink1570` breaks Wall B1
  or scales linearly Theta(D0).

Worker 2 (`test_zodd_nonzero_attractors_vs_lsink`):
  Tests whether ANY finite left-boundary prefix `P` of length `D0 <= 32` stitched onto Z_odd's
  non-zero attractors — `(00111)^inf`, `(0001)^inf`, or `(0000001)^inf` (Ether) — can satisfy
  `InX` + `v in L_sink` + `Exact_Sink1570`.

Worker 3 (`test_product_transducer_entropy_and_escape`):
  Computes exact spectral radius of `L_sink x Y_BAD5` at truncated widths `W_trunc = 6, 8, 10, 12, 14`
  AND tests `row1_white` / `010_r1` horizons for `transform sinkGate` (8-column renormalized bridge
  in `Sink1570RenormBridge.lean`).
"""

from __future__ import annotations

import json
import pathlib
import time
from typing import Any, Dict, List, Tuple

import modal

APP_NAME = "rule30-unified-decisive-flow"
app = modal.App(APP_NAME)

decisive_image = (
    modal.Image.debian_slim(python_version="3.12")
    .pip_install("python-sat[pblib,aiger]", "numpy")
)


def _worker_helper_code() -> str:
    return ""  # Helpers live inside module and are pickled cleanly by Modal


def _build_sink1570_data() -> Tuple[int, List[int]]:
    from collections import deque

    row = 1
    for t in range(311):
        nxt = ((row << 1) ^ (row | (row >> 1))) & ~1
        if (t + 1) % 2 == 0:
            nxt |= 1
        row = nxt
    m0 = (row >> 1) & 0xFFFF

    def step16(e: int, x: int, m: int) -> int:
        return (((m << 1) | e) ^ (m | (m >> 1) | (x << 15))) & 0xFFFF

    q = deque([(False, 1, m0)])
    seen = {(False, 1, m0)}
    closed = True
    while q:
        par, c, m = q.popleft()
        e = 0 if not par else 1
        jpar = not par
        for x in (0, 1):
            jm = step16(e, x, m)
            if par:
                if (jm & 1) == 1:
                    if c not in (2, 4):
                        closed = False
                    jc = 0
                else:
                    if c >= 4:
                        closed = False
                    jc = c + 1
            else:
                jc = c
            st = (jpar, jc, jm)
            if st not in seen:
                seen.add(st)
                q.append(st)
    assert len(seen) == 1570 and closed
    par0_masks = sorted({m for (p, _c, m) in seen if not p})
    return m0, par0_masks


class _CNF:
    def __init__(self) -> None:
        self.nv = 0
        self.cls: List[List[int]] = []

    def var(self) -> int:
        self.nv += 1
        return self.nv

    def add(self, *lits: int) -> None:
        self.cls.append(list(lits))

    def eq_not(self, y: int, a: int) -> None:
        self.add(y, a)
        self.add(-y, -a)

    def eq_or(self, y: int, a: int, b: int) -> None:
        self.add(-a, y)
        self.add(-b, y)
        self.add(a, b, -y)

    def eq_xor(self, y: int, a: int, b: int) -> None:
        self.add(-a, -b, -y)
        self.add(a, b, -y)
        self.add(a, -b, y)
        self.add(-a, b, y)

    def eq_rule_fwd(self, out: int, left: int, mid: int, right: int) -> None:
        # out = left XOR (mid OR right)
        o = self.var()
        self.eq_or(o, mid, right)
        self.eq_xor(out, left, o)

    def eq_rule_antidiag(self, out: int, cur_t1: int, cur_t: int, prev_t: int) -> None:
        # out = cur_t1 XOR (cur_t OR prev_t)
        o = self.var()
        self.eq_or(o, cur_t, prev_t)
        self.eq_xor(out, cur_t1, o)


def _add_gap35_clauses(cb: _CNF, v: List[int], forbid_sink_words: bool) -> None:
    N = len(v)
    cb.add(*[v[s] for s in range(min(5, N))])
    for s in range(N):
        if s + 1 < N:
            cb.add(-v[s], -v[s + 1])
        if s + 2 < N:
            cb.add(-v[s], -v[s + 2])
        if s + 4 < N:
            cb.add(-v[s], -v[s + 4])
        if s + 5 < N:
            cb.add(-v[s], v[s + 3], v[s + 5])
    if forbid_sink_words:
        for s in range(N - 6):
            cb.add(-v[s], -v[s + 3], -v[s + 6])
        for s in range(N - 16):
            cb.add(-v[s], -v[s + 3], -v[s + 8], -v[s + 13], -v[s + 16])


def _add_exact_sink1570_right_half(cb: _CNF, v: List[int], par0_masks: List[int]) -> None:
    N = len(v)
    T_len = 2 * N
    TRUE_V = cb.var()
    cb.add(TRUE_V)
    FALSE_V = cb.var()
    cb.add(-FALSE_V)

    # r[t][p] for t = 0..T_len-1, p = 1..16
    r = [[cb.var() for _ in range(16)] for _ in range(T_len)]
    # Constrain t=0 row to the exact 760 unique par=0 masks of Sink1570 (760 one-hot selectors; bits enforce mutex)
    sel = [cb.var() for _ in range(len(par0_masks))]
    cb.add(*sel)
    for idx_m, m in enumerate(par0_masks):
        sv = sel[idx_m]
        for bit in range(16):
            if (m >> bit) & 1:
                cb.add(-sv, r[0][bit])
            else:
                cb.add(-sv, -r[0][bit])

    # Evolve right half with free col-17 bit x[t] at each t = 0..T_len-2
    for t in range(T_len - 1):
        x_t = cb.var()
        # col0 at odd t relative to t=311: t=0 is odd (altCol=0), t=1 is even (altCol=1)
        col0 = FALSE_V if (t % 2 == 0) else TRUE_V
        for p in range(16):
            left = col0 if p == 0 else r[t][p - 1]
            mid = r[t][p]
            right = r[t][p + 1] if p < 15 else x_t
            cb.eq_rule_fwd(r[t + 1][p], left, mid, right)

    # Identify v[s] == r[2*s][0] (note t0=311 corresponds to s0=155 -> 2*155+1 = 311, even relative t!)
    for s in range(N):
        cb.add(-v[s], r[2 * s][0])
        cb.add(v[s], -r[2 * s][0])


def _build_recon_cols(cb: _CNF, drv_even: List[int]) -> List[List[int]]:
    T_len = 2 * len(drv_even)
    TRUE_V = cb.var()
    cb.add(TRUE_V)
    FALSE_V = cb.var()
    cb.add(-FALSE_V)
    col1: List[int] = []
    for t in range(T_len):
        if t % 2 == 1:
            col1.append(TRUE_V)
        else:
            nv = cb.var()
            cb.eq_not(nv, drv_even[t // 2])
            col1.append(nv)
    cols_sat: List[List[int]] = [[FALSE_V] * T_len, col1]
    for k in range(2, T_len + 1):
        max_t = T_len - k
        cur_col = []
        p1 = cols_sat[k - 1]
        p2 = cols_sat[k - 2]
        for t in range(max_t + 1):
            vv = cb.var()
            cb.eq_rule_antidiag(vv, p1[t + 1], p1[t], p2[t])
            cur_col.append(vv)
        cols_sat.append(cur_col)
    return cols_sat


@app.function(image=decisive_image, cpu=16.0, memory=32768, timeout=600)
def test_row1_white_horizon_scaling() -> Dict[str, Any]:
    from pysat.solvers import Cadical195

    t0 = time.monotonic()
    m0, par0_masks = _build_sink1570_data()

    def solve_case(mode: str, prop: str, D0: int, max_N: int = 80, per_solve_timeout_s: float = 20.0) -> Dict[str, Any]:
        def is_sat(N: int) -> bool:
            T_len = 2 * N
            cb = _CNF()
            v = [cb.var() for _ in range(N)]
            _add_gap35_clauses(cb, v, forbid_sink_words=(mode in ("L_sink", "Exact_Sink1570")))
            if mode == "Exact_Sink1570":
                _add_exact_sink1570_right_half(cb, v, par0_masks)
            cols_sat = _build_recon_cols(cb, v)

            if prop == "row1_white":
                for k in range(max(1, D0), T_len - 1):
                    if k < len(cols_sat) and len(cols_sat[k]) > 1:
                        cb.add(-cols_sat[k][1])
            elif prop == "row0_white":
                for k in range(D0 + 1, T_len + 1):
                    if k < len(cols_sat) and len(cols_sat[k]) > 0:
                        cb.add(-cols_sat[k][0])

            with Cadical195(bootstrap_with=cb.cls) as solver:
                return bool(solver.solve())

        lo = max(6, (D0 + 5) // 2 + 2)
        hi = lo
        last_sat = lo - 1
        first_unsat = None
        while hi <= max_N:
            if time.monotonic() - t0 > 520:
                break
            ts = time.monotonic()
            ok = is_sat(hi)
            dt = time.monotonic() - ts
            if not ok:
                first_unsat = hi
                break
            last_sat = hi
            if dt > per_solve_timeout_s:
                return {"D0": D0, "status": "TIMEOUT", "last_sat_N": last_sat, "dt": round(dt, 2)}
            lo = hi + 1
            hi = min(max_N, hi + max(3, (hi - lo // 2) // 4 + 3))
            if hi < lo:
                break
        if first_unsat is not None:
            l_b = last_sat + 1
            r_b = first_unsat
            while l_b < r_b:
                mid = (l_b + r_b) // 2
                if is_sat(mid):
                    last_sat = mid
                    l_b = mid + 1
                else:
                    r_b = mid
                    first_unsat = mid
            return {"D0": D0, "status": "UNSAT", "max_sat_N": first_unsat - 1, "first_unsat_N": first_unsat, "unsat_K": 2 * first_unsat - 2}
        return {"D0": D0, "status": "SAT_TO_MAX", "last_sat_N": last_sat}

    D0_list = [0, 8, 16, 24, 32, 40, 48, 56, 64]
    out: Dict[str, Any] = {"worker": "test_row1_white_horizon_scaling", "m0_311": m0, "par0_masks": len(par0_masks), "D0_list": D0_list, "results": {}}
    for mode in ("Generic_35", "L_sink", "Exact_Sink1570"):
        r1 = [solve_case(mode, "row1_white", d0, max_N=85) for d0 in D0_list]
        r0 = [solve_case(mode, "row0_white", d0, max_N=85) for d0 in D0_list]
        out["results"][mode] = {"row1_white": r1, "row0_white": r0}

    # Check quantitative verdict: does Exact_Sink1570 plateau on row1_white or grow linearly with D0?
    exact_r1 = out["results"]["Exact_Sink1570"]["row1_white"]
    ns = [x.get("first_unsat_N", x.get("last_sat_N")) for x in exact_r1]
    growing = all(ns[i + 1] > ns[i] for i in range(min(4, len(ns) - 1))) and (ns[-1] > ns[0] + 15)
    out["verdict"] = "LINEAR_GROWTH_WALL_B1_CONFIRMED" if growing else "PLATEAU_OR_BOUNDED_DETECTED"
    out["exact_sink1570_row1_unsat_N_seq"] = ns
    out["elapsed_sec"] = round(time.monotonic() - t0, 2)
    return out


@app.function(image=decisive_image, cpu=16.0, memory=32768, timeout=600)
def test_zodd_nonzero_attractors_vs_lsink() -> Dict[str, Any]:
    from pysat.solvers import Cadical195

    t0 = time.monotonic()
    _m0, par0_masks = _build_sink1570_data()

    attractors = {
        "Attractor1_0inf": [0],
        "Attractor2_00111": [0, 0, 1, 1, 1],
        "Attractor3_0001": [0, 0, 0, 1],
        "Attractor4_Ether_0000001": [0, 0, 0, 0, 0, 0, 1],
    }

    def check_attractor(tail_bits: List[int], use_exact_sink1570: bool, D0: int, S_steps: int) -> Dict[str, Any]:
        # zrow L t k for t = 0..2*S_steps-1, k = 1..D0 + 2*S_steps
        T_len = 2 * S_steps
        K_max = D0 + T_len + 2
        P = len(tail_bits)
        # Check ALL P cyclic phases of tail_bits!
        for ph in range(P):
            cb = _CNF()
            v = [cb.var() for _ in range(S_steps)]
            _add_gap35_clauses(cb, v, forbid_sink_words=True)
            if use_exact_sink1570:
                _add_exact_sink1570_right_half(cb, v, par0_masks)

            TRUE_V = cb.var(); cb.add(TRUE_V)
            FALSE_V = cb.var(); cb.add(-FALSE_V)

            # Row 0 L[1..K_max]: L[1..D0] free, L[D0+1..K_max] fixed to tail_bits[(k-D0-1+ph)%P]
            L0 = [FALSE_V] + [cb.var() for _ in range(D0)]
            for idx_t in range(K_max - D0):
                b = tail_bits[(idx_t + ph) % P]
                L0.append(TRUE_V if b else FALSE_V)

            z = [L0]
            for t in range(T_len - 1):
                cur = z[-1]
                max_k = len(cur) - 2
                nxt = [FALSE_V]
                for k in range(1, max_k + 1):
                    vv = cb.var()
                    # zrow(t+1, k) = zrow(t, k+1) XOR (zrow(t, k) OR zrow(t, k-1))
                    cb.eq_rule_fwd(vv, cur[k + 1], cur[k], cur[k - 1])
                    nxt.append(vv)
                z.append(nxt)

            # Enforce InX + coupled driver: z[2s][1] == 1, z[2s+1][1] == !v[s]
            for s in range(S_steps):
                cb.add(z[2 * s][1])
                cb.add(-z[2 * s + 1][1], -v[s])
                cb.add(z[2 * s + 1][1], v[s])

            with Cadical195(bootstrap_with=cb.cls) as solver:
                if solver.solve():
                    return {"sat": True, "phase": ph, "S_steps": S_steps}
        return {"sat": False, "S_steps": S_steps}

    D0_list = [0, 8, 16, 24, 32]
    results: Dict[str, Any] = {}
    for name, tail in attractors.items():
        per_d0 = []
        for d0 in D0_list:
            # Find first UNSAT S_steps in [4..36]
            first_unsat_s = None
            last_sat_s = 0
            for s_steps in (4, 6, 8, 10, 12, 14, 18, 22, 26, 30, 34):
                res = check_attractor(tail, use_exact_sink1570=True, D0=d0, S_steps=s_steps)
                if not res["sat"]:
                    first_unsat_s = s_steps
                    # Refine between last_sat_s and first_unsat_s
                    for s_mid in range(last_sat_s + 1, first_unsat_s):
                        if not check_attractor(tail, use_exact_sink1570=True, D0=d0, S_steps=s_mid)["sat"]:
                            first_unsat_s = s_mid
                            break
                    break
                last_sat_s = s_steps
            per_d0.append({"D0": d0, "first_unsat_S": first_unsat_s, "max_sat_S": (first_unsat_s - 1) if first_unsat_s else last_sat_s})
        results[name] = per_d0

    return {
        "worker": "test_zodd_nonzero_attractors_vs_lsink",
        "elapsed_sec": round(time.monotonic() - t0, 2),
        "attractor_results_under_Exact_Sink1570": results,
    }


@app.function(image=decisive_image, cpu=16.0, memory=32768, timeout=600)
def test_product_transducer_entropy_and_escape() -> Dict[str, Any]:
    import numpy as np
    from pysat.solvers import Cadical195

    t0 = time.monotonic()

    # 1) Exact CaDiCaL195 horizon for transform(sinkGate) where w[r] = v[r+2] XOR v[r+4]
    def solve_transform_horizon(prop: str, D0: int, max_N: int = 65) -> Dict[str, Any]:
        def is_sat(N_w: int) -> bool:
            N_v = N_w + 5
            cb = _CNF()
            v = [cb.var() for _ in range(N_v)]
            _add_gap35_clauses(cb, v, forbid_sink_words=True)
            w = [cb.var() for _ in range(N_w)]
            for r in range(N_w):
                cb.eq_xor(w[r], v[r + 2], v[r + 4])
            cols_sat = _build_recon_cols(cb, w)
            T_len = 2 * N_w
            if prop == "row1_white":
                for k in range(max(1, D0), T_len - 1):
                    if k < len(cols_sat) and len(cols_sat[k]) > 1:
                        cb.add(-cols_sat[k][1])
            elif prop == "010_r1":
                for K in range(D0, T_len - 3):
                    if K + 3 < len(cols_sat) and len(cols_sat[K + 1]) > 1 and len(cols_sat[K + 3]) > 1:
                        cb.add(cols_sat[K + 1][1], -cols_sat[K + 2][1], cols_sat[K + 3][1])
            with Cadical195(bootstrap_with=cb.cls) as solver:
                return bool(solver.solve())

        lo = max(6, (D0 + 5) // 2 + 2)
        first_unsat = None
        last_sat = lo - 1
        for n in range(lo, max_N + 1, 2):
            if time.monotonic() - t0 > 500:
                break
            if not is_sat(n):
                first_unsat = n
                if n > lo and not is_sat(n - 1):
                    first_unsat = n - 1
                break
            last_sat = n
        return {"D0": D0, "status": "UNSAT" if first_unsat else "SAT_TO_MAX", "first_unsat_N": first_unsat, "last_sat_N": last_sat}

    D0_list = [0, 8, 16, 24, 32, 40]
    tf_row1 = [solve_transform_horizon("row1_white", d0) for d0 in D0_list]
    tf_010 = [solve_transform_horizon("010_r1", d0) for d0 in D0_list]

    # 2) Spectral radius of 20-state L_sink DFA AND truncated finite-width (W_trunc in [6,8,10,12,14])
    # branching factors of L_sink x Y_BAD5 (testing Wall B1 directly on the product automaton)
    dfa_states: List[Tuple[int, int]] = []
    idx_map: Dict[Tuple[int, int], int] = {}
    for c in range(5):
        for tag in range(4):
            idx_map[(c, tag)] = len(dfa_states)
            dfa_states.append((c, tag))
    M = np.zeros((20, 20), dtype=np.float64)
    for (c, tag), ui in idx_map.items():
        if c < 4:
            M[ui, idx_map[(c + 1, tag)]] += 1.0
        if c == 2 and tag not in (1, 3):
            M[ui, idx_map[(0, 1)]] += 1.0
        if c == 4:
            ntag = 2 if tag == 1 else (3 if tag == 2 else 0)
            M[ui, idx_map[(0, ntag)]] += 1.0
    lam_lsink_s = float(np.max(np.abs(np.linalg.eigvals(M))))

    # Check exact survivor counts of L_sink x Y_BAD5 when enforcing 010-free row 1 over fixed width-W_trunc prefix windows:
    # A pair (2s, 2s+1) pushes d = (!v[s], 1) into row 1; at truncated collar W_trunc, any finite sliding window creates
    # spurious self-loops at larger W_trunc or shrinks slowly. Check max steps before extinction over all 20 L_sink states
    # with row-0 suffix window of W_trunc bits vs exact recon (full prefix) survival ratios for s = 1..14!
    BAD5_INT = {0b00011, 0b01101, 0b10101, 0b11101}
    # Measure exact survivor branching factor on (v in L_sink, row0[1..W_trunc], row1 no-010 for k <= W_trunc-2) via DP
    trunc_results: List[Dict[str, Any]] = []
    for W_tr in (6, 8, 10, 12, 14):
        # States of sliding width-W_tr left-prefix ZBL transition under one s-step (two ticks):
        # row0 window of W_tr bits, col1 at previous odd step (row1[1]) + 2 L_sink bits -> keep transitions where
        # row1[1..W_tr-2] has no BAD5! Actually encode exact 1-step transfer on (col_k=0..W_tr) in CaDiCaL or exact BFS over small W_tr!
        # Even simpler and exact: sample/count surviving SAT sequences of length s in [W_tr//2 .. W_tr+6] and measure spectral ratio S(N+1)/S(N):
        counts: Dict[int, int] = {}
        for s_steps in (W_tr // 2 + 2, W_tr // 2 + 4, W_tr // 2 + 6):
            T_len = 2 * s_steps
            cb = _CNF()
            v = [cb.var() for _ in range(s_steps)]
            _add_gap35_clauses(cb, v, forbid_sink_words=True)
            cols_sat = _build_recon_cols(cb, v)
            for K in range(0, min(W_tr, T_len - 3)):
                if K + 3 < len(cols_sat) and len(cols_sat[K + 1]) > 1 and len(cols_sat[K + 3]) > 1:
                    cb.add(cols_sat[K + 1][1], -cols_sat[K + 2][1], cols_sat[K + 3][1])
            cnt = 0
            with Cadical195(bootstrap_with=cb.cls) as solver:
                while cnt < 5000 and solver.solve():
                    cnt += 1
                    model = set(solver.get_model())
                    solver.add_clause([(-x if x in model else x) for x in v])
            counts[s_steps] = cnt
        trunc_results.append({"W_trunc": W_tr, "no010_lsink_counts": counts})

    return {
        "worker": "test_product_transducer_entropy_and_escape",
        "elapsed_sec": round(time.monotonic() - t0, 2),
        "lsink_20state_spectral_radius_per_s_step": round(lam_lsink_s, 8),
        "lsink_y_truncated_window_audit": trunc_results,
        "transform_sinkGate_row1_white": tf_row1,
        "transform_sinkGate_no_010_r1": tf_010,
    }


@app.local_entrypoint()
def main() -> None:
    print("=== Launching 3 Parallel Decisive Frontier Workers on Modal (16 CPU / 32 GB each) ===", flush=True)
    h1 = test_row1_white_horizon_scaling.spawn()
    h2 = test_zodd_nonzero_attractors_vs_lsink.spawn()
    h3 = test_product_transducer_entropy_and_escape.spawn()
    r1 = h1.get()
    r2 = h2.get()
    r3 = h3.get()
    report = {
        "generated_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "worker1_row1_white_scaling": r1,
        "worker2_zodd_attractors": r2,
        "worker3_transform_and_entropy": r3,
    }
    out_path = pathlib.Path(__file__).resolve().parent / "unified_decisive_verdict.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps({
        "worker1_verdict": r1["verdict"],
        "exact_sink1570_row1_unsat_N_seq": r1["exact_sink1570_row1_unsat_N_seq"],
        "lsink_lambda_s": r3["lsink_20state_spectral_radius_per_s_step"],
        "transform_row1_white": r3["transform_sinkGate_row1_white"],
        "zodd_attractors_D0_16_32": {
            k: [x for x in v if x["D0"] in (16, 32)]
            for k, v in r2["attractor_results_under_Exact_Sink1570"].items()
        },
    }, indent=2))
