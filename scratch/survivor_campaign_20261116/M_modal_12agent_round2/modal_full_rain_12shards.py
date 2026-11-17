import json
import time
from pathlib import Path
import modal

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
INV_PATH = BASE / "D_gap_law_local" / "invariant_W16_T311_1570.json"
U_PATH = BASE / "data" / "u_empty_S20000.txt"
OUT_JSON = HERE / "modal_c_sat_12shards_results.json"

app = modal.App("rule30-full-rain-12shards-round2")

image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("gcc", "g++")
    .pip_install("python-sat[pblib,aiger]", "z3-solver", "numpy")
)


def _shard_worker_impl(shard_id: int, states_list: list[str], u_prefix: str) -> dict:
    import ctypes
    import itertools
    import math
    import subprocess
    import tempfile
    from collections import deque
    import numpy as np

    t_start = time.time()

    # Build Sink1570 transition graph deterministically from verified invariant states
    states = {}
    idx_of = {}
    for idx, s in enumerate(states_list):
        a, b, c_bits = s.split(":")
        states[idx] = (int(a), int(b), int(c_bits, 2))
        idx_of[s] = idx

    def step16(e: int, x: int, m: int) -> int:
        return (((m << 1) | e) ^ (m | (m >> 1) | (x << 15))) & 0xFFFF

    n_states = len(states_list)
    succ = [[0, 0] for _ in range(n_states)]
    for i, (par, c, m) in states.items():
        e = 1 if par == 0 else 0
        for x in (0, 1):
            jm = step16(e, x, m)
            je = 1 - par
            jc = (0 if (jm & 1) else c + 1) if e else c
            succ[i][x] = idx_of[f"{je}:{jc}:{jm:016b}"]

    c0_nodes = [i for i, (par, c, m) in states.items() if par == 1 and c == 0]
    c0_to_local = {g: k for k, g in enumerate(c0_nodes)}
    n_c0 = len(c0_nodes)
    gap3_edges = {i: set() for i in c0_nodes}
    gap5_edges = {i: set() for i in c0_nodes}
    for i in c0_nodes:
        frontier = {i}
        for sn in range(1, 11):
            nf = {succ[u][x] for u in frontier for x in (0, 1)}
            if sn == 6:
                for v in nf:
                    if states[v][1] == 0:
                        gap3_edges[i].add(v)
                frontier = {v for v in nf if states[v][1] != 0}
            elif sn == 10:
                for v in nf:
                    if states[v][1] == 0:
                        gap5_edges[i].add(v)
            else:
                frontier = nf

    # Bitmask adjacency on 173 c0 nodes for fast subset DFA & cycle checking
    g3_mask = [0] * n_c0
    g5_mask = [0] * n_c0
    for i in c0_nodes:
        li = c0_to_local[i]
        m3 = 0
        for v in gap3_edges[i]:
            m3 |= 1 << c0_to_local[v]
        m5 = 0
        for v in gap5_edges[i]:
            m5 |= 1 << c0_to_local[v]
        g3_mask[li] = m3
        g5_mask[li] = m5

    def step_subset(mask: int, g: int) -> int:
        tbl = g3_mask if g == 3 else g5_mask
        out = 0
        mm = mask
        while mm:
            lsb = mm & -mm
            idx = lsb.bit_length() - 1
            out |= tbl[idx]
            mm ^= lsb
        return out

    # =========================================================================
    # SHARDS 0..3: Sink1570 Exact Periodic Cycle Exhaustion (L=3..72, L%4==shard)
    # + Wall B3' Max Consecutive Row-0 White Run Audit
    # =========================================================================
    if shard_id in (0, 1, 2, 3):
        c_code = r'''
        #include <stdint.h>
        #include <stdlib.h>

        // Fixed period P <= 192 (3 x 64-bit words)
        // Evaluate recon step on cyclic time buffer of length P:
        // col_{k+1}[t] = col_k[t] XOR (col_k[t+1] OR col_k[t+2])?
        // WAIT: verify exact recon recurrence:
        // recon d (k+2) t = recon d (k+1) (t+1) XOR (recon d (k+1) t OR recon d k t)
        // So next column c_{k+2} uses c_{k+1} at (t, t+1) and c_k at (t).
        typedef struct { uint64_t w[3]; } Bits192;

        static inline Bits192 rotl1(Bits192 a, int P) {
            Bits192 r = {{0, 0, 0}};
            // circular shift left by 1 mod P (bit t+1 -> bit t, i.e., next(t) = a[(t+1)%P])
            // Wait: if bit t represents time t (bit 0 = t=0, bit P-1 = t=P-1):
            // "a(t+1)" sits at bit (t+1)%P, so shifting RIGHT by 1 puts t+1 into position t!
            int top_word = (P - 1) >> 6;
            int top_bit = (P - 1) & 63;
            int bit0 = (int)(a.w[0] & 1ULL);
            r.w[0] = (a.w[0] >> 1) | ((a.w[1] & 1ULL) << 63);
            r.w[1] = (a.w[1] >> 1) | ((a.w[2] & 1ULL) << 63);
            r.w[2] = (a.w[2] >> 1);
            // Actually bit P-1 should get old bit 0! Clear bit P and above, set top bit = bit0
            if (top_word == 0) {
                uint64_t mask = (P == 64) ? ~0ULL : ((1ULL << P) - 1ULL);
                r.w[0] = (r.w[0] & mask) | ((uint64_t)bit0 << top_bit);
                r.w[1] = 0; r.w[2] = 0;
            } else if (top_word == 1) {
                int rem = P - 64;
                uint64_t mask = (rem == 64) ? ~0ULL : ((1ULL << rem) - 1ULL);
                r.w[1] = (r.w[1] & mask) | ((uint64_t)bit0 << top_bit);
                r.w[2] = 0;
            } else {
                int rem = P - 128;
                uint64_t mask = (rem == 64) ? ~0ULL : ((1ULL << rem) - 1ULL);
                r.w[2] = (r.w[2] & mask) | ((uint64_t)bit0 << top_bit);
            }
            return r;
        }

        static inline int get_bit(Bits192 a, int t) {
            return (int)((a.w[t >> 6] >> (t & 63)) & 1ULL);
        }

        static inline int eq192(Bits192 a, Bits192 b) {
            return a.w[0] == b.w[0] && a.w[1] == b.w[1] && a.w[2] == b.w[2];
        }

        typedef struct { Bits192 prev, cur; } State;

        static inline State step_state(State s, int P) {
            Bits192 nxt1 = rotl1(s.cur, P);
            Bits192 ncur;
            ncur.w[0] = nxt1.w[0] ^ (s.cur.w[0] | s.prev.w[0]);
            ncur.w[1] = nxt1.w[1] ^ (s.cur.w[1] | s.prev.w[1]);
            ncur.w[2] = nxt1.w[2] ^ (s.cur.w[2] | s.prev.w[2]);
            State r = {s.cur, ncur};
            return r;
        }

        // Returns status: 1=decided, 0=cap_exceeded
        int analyze_periodic_driver(
            const uint8_t *d_bits, int P, uint64_t cap,
            uint64_t *out_mu, uint64_t *out_lam,
            uint64_t *out_cnt010_r1, int *out_max_w_r0, int *out_max_w_r1
        ) {
            Bits192 zero = {{0,0,0}};
            Bits192 d0 = {{0,0,0}};
            for (int t = 0; t < P; t++) {
                if (d_bits[t]) d0.w[t >> 6] |= (1ULL << (t & 63));
            }
            // Brent's cycle algorithm on State=(col_{k}, col_{k+1}) starting k=0: State_0 = (0, d0)
            State tort = {zero, d0};
            State hare = step_state(tort, P);
            uint64_t power = 1, lam = 1, steps = 1;
            while (!eq192(tort.prev, hare.prev) || !eq192(tort.cur, hare.cur)) {
                if (steps >= cap) return 0;
                if (power == lam) {
                    tort = hare;
                    power <<= 1;
                    lam = 0;
                }
                hare = step_state(hare, P);
                lam++;
                steps++;
            }
            tort = (State){zero, d0};
            hare = (State){zero, d0};
            for (uint64_t i = 0; i < lam; i++) hare = step_state(hare, P);
            uint64_t mu = 0;
            while (!eq192(tort.prev, hare.prev) || !eq192(tort.cur, hare.cur)) {
                tort = step_state(tort, P);
                hare = step_state(hare, P);
                mu++;
            }
            // Now tort is at cycle start (k = mu).
            // Single-pass exact measurement over lam steps with cyclic wrap-around!
            int b1_0 = 0, b1_1 = 0, b1_2 = 0;
            int init1_0 = 0, init1_1 = 0;
            uint64_t cnt010 = 0;
            int w0 = 0, max_w0 = 0, lead_w0 = 0, seen_b0 = 0;
            int w1 = 0, max_w1 = 0, lead_w1 = 0, seen_b1 = 0;
            State cur = tort;
            for (uint64_t i = 0; i < lam; i++) {
                int r0 = get_bit(cur.cur, 0);
                int r1 = get_bit(cur.cur, 1);
                if (i == 0) init1_0 = r1;
                if (i == 1) init1_1 = r1;
                b1_0 = b1_1; b1_1 = b1_2; b1_2 = r1;
                if (i >= 2 && b1_0 == 0 && b1_1 == 1 && b1_2 == 0) cnt010++;

                if (r0 == 0) {
                    w0++;
                    if (w0 > max_w0) max_w0 = w0;
                    if (!seen_b0) lead_w0++;
                } else {
                    seen_b0 = 1;
                    w0 = 0;
                }
                if (r1 == 0) {
                    w1++;
                    if (w1 > max_w1) max_w1 = w1;
                    if (!seen_b1) lead_w1++;
                } else {
                    seen_b1 = 1;
                    w1 = 0;
                }
                cur = step_state(cur, P);
            }
            if (lam >= 3) {
                if (b1_1 == 0 && b1_2 == 1 && init1_0 == 0) cnt010++;
                if (b1_2 == 0 && init1_0 == 1 && init1_1 == 0) cnt010++;
            } else if (lam == 2) {
                // Length-2 cycle repeats abab...: 010 occurs iff a != b (Wait: 010 occurs once per 2 or twice? 010 needs 0,1,0: in (0,1)^inf it occurs at 010!)
                if (init1_0 != init1_1) cnt010 = 1;
            }
            if (seen_b0) {
                int wrap0 = lead_w0 + w0;
                if (wrap0 > max_w0) max_w0 = wrap0;
            }
            if (seen_b1) {
                int wrap1 = lead_w1 + w1;
                if (wrap1 > max_w1) max_w1 = wrap1;
            }
            *out_mu = mu;
            *out_lam = lam;
            *out_cnt010_r1 = cnt010;
            *out_max_w_r0 = seen_b0 ? max_w0 : -1;
            *out_max_w_r1 = seen_b1 ? max_w1 : -1;
            return 1;
        }
        '''
        with tempfile.TemporaryDirectory() as td:
            c_path = Path(td) / "cyc.c"
            so_path = Path(td) / "cyc.so"
            c_path.write_text(c_code)
            subprocess.run(["gcc", "-O3", "-shared", "-fPIC", str(c_path), "-o", str(so_path)], check=True)
            lib = ctypes.CDLL(str(so_path))
            lib.analyze_periodic_driver.argtypes = [
                ctypes.POINTER(ctypes.c_uint8), ctypes.c_int, ctypes.c_uint64,
                ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
                ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)
            ]
            lib.analyze_periodic_driver.restype = ctypes.c_int

            # Precompute cyclic admissibility inside Sink1570:
            # A periodic gap word w = (g0, ..., gk-1) can run as an infinite periodic word inside Sink1570 iff
            # there exists i in c0_nodes such that following gap sequence w returns to i!
            # Equivalent to trace of boolean transition matrix M(w) > 0!
            # We precompute 173-state vector step via bitwise masks during DFS up to L = 72!
            results_by_L = {}
            max_w_r0_overall = 0
            max_w_r0_witness = None
            avoid_010_witnesses = []
            cap_exceeded = []
            total_cycles_tested = 0
            total_decided = 0

            # Note: since '33' and '3553' are forbidden in Sink1570, we only build words avoiding '33' and '3553' cyclically!
            # Enumerate all Sink1570-closed primitive gap words of length L in [3..72] with L % 4 == shard_id
            # For DFS stability: track word tuple and sum(word). Since minimum gap sum > L not allowed, branch directly!
            # Use canonical Lyndon (smallest cyclic rotation) filter at leaves (and prune non-minimal prefixes using Duval or simple check!).
            def is_primitive_min_rot(w):
                n = len(w)
                doubled = w + w
                for shift in range(1, n):
                    sub = doubled[shift:shift+n]
                    if sub < w:
                        return False
                    if sub == w:
                        return False
                return True

            # Wait: max L = 72. How many canonical words avoiding '33' and '3553' exist of length <= 72?
            # Let's track active words per sum L recursively: wait for a fixed sum L, DP count or DFS?
            # Careful: if L=72 has only ~few thousand total canonical words avoiding '33' & '3553', let's check count fast first!
            def gen_words(target_L):
                words = []
                def dfs(cur, cur_sum):
                    rem = target_L - cur_sum
                    if rem == 0:
                        if len(cur) >= 1 and is_primitive_min_rot(cur):
                            # Check cyclic '33' and '3553'
                            d = cur + cur
                            n = len(cur)
                            for i in range(n):
                                if d[i] == 3 and d[i+1] == 3:
                                    return
                                if n >= 2 and d[i:i+4] == (3, 5, 5, 3):
                                    return
                            words.append(cur)
                        return
                    for g in (3, 5):
                        if g <= rem:
                            if g == 3 and cur and cur[-1] == 3:
                                continue
                            if g == 3 and len(cur) >= 3 and cur[-3:] == (3, 5, 5):
                                continue
                            dfs(cur + (g,), cur_sum + g)
                dfs((), 0)
                return words

            def sink1570_cycle_exists(w):
                # Check if some c0 node i maps to i under M(w):
                # Start from bitmask of individual nodes? Only ~173 c0 nodes, or check diagonal bit i in reach_from_i!
                for li in range(n_c0):
                    m = 1 << li
                    for g in w:
                        m = step_subset(m, g)
                        if m == 0:
                            break
                    if (m >> li) & 1:
                        return True
                return False

            CAP = 20_000_000
            for L in range(3, 73):
                if L % 4 != shard_id:
                    continue
                if time.time() - t_start > 480:
                    break
                cand_words = gen_words(L)
                sink_words = [w for w in cand_words if sink1570_cycle_exists(w)]
                decided_L = 0
                max_lam_L = 0
                max_w0_L = 0
                for w in sink_words:
                    if time.time() - t_start > 510:
                        break
                    # Build v[0..L-1]
                    v = [0] * L
                    pos = 0
                    for g in w:
                        v[pos % L] = 1
                        pos += g
                    P = 2 * L
                    d_arr = (ctypes.c_uint8 * P)()
                    # boundary convention: d[2s] = !v[s], d[2s+1] = 1 -> t=0 is row 0 (lam) and t=1 is row 1!
                    for s in range(L):
                        d_arr[2 * s] = 1 - v[s]
                        d_arr[2 * s + 1] = 1
                    mu = ctypes.c_uint64()
                    lam = ctypes.c_uint64()
                    cnt010 = ctypes.c_uint64()
                    mw0 = ctypes.c_int()
                    mw1 = ctypes.c_int()
                    # Adjust cap down nicely for high L if time tight? Wait 20M steps for 192 bits takes ~0.12s in C!
                    rc = lib.analyze_periodic_driver(d_arr, P, CAP, ctypes.byref(mu), ctypes.byref(lam), ctypes.byref(cnt010), ctypes.byref(mw0), ctypes.byref(mw1))
                    total_cycles_tested += 1
                    if rc == 1:
                        total_decided += 1
                        decided_L += 1
                        if lam.value > max_lam_L:
                            max_lam_L = lam.value
                        if mw0.value > max_w0_L:
                            max_w0_L = mw0.value
                        if mw0.value > max_w_r0_overall:
                            max_w_r0_overall = mw0.value
                            max_w_r0_witness = {"word": list(w), "L": L, "P": P, "lam": lam.value, "max_white_row0": mw0.value, "max_white_row1": mw1.value, "cnt010_r1": cnt010.value}
                        if cnt010.value == 0:
                            avoid_010_witnesses.append({"word": list(w), "L": L, "P": P, "mu": mu.value, "lam": lam.value, "mw0": mw0.value, "mw1": mw1.value})
                    else:
                        cap_exceeded.append({"word": list(w), "L": L, "P": P})
                if cand_words or sink_words:
                    results_by_L[str(L)] = {
                        "cand_no33_no3553": len(cand_words),
                        "sink1570_valid": len(sink_words),
                        "decided": decided_L,
                        "max_lam": max_lam_L,
                        "max_white_row0": max_w0_L,
                    }

            return {
                "shard": shard_id,
                "role": f"Sink1570_Periodic_L3_72_mod4_{shard_id}",
                "elapsed_sec": round(time.time() - t_start, 2),
                "total_cycles_tested": total_cycles_tested,
                "total_decided": total_decided,
                "cap_exceeded_count": len(cap_exceeded),
                "cap_exceeded_sample": cap_exceeded[:20],
                "avoid_010_witnesses": avoid_010_witnesses,
                "max_white_row0_overall": max_w_r0_overall,
                "max_white_row0_witness": max_w_r0_witness,
                "by_L": results_by_L,
            }

    # =========================================================================
    # SHARDS 4..6: Stage-2 Renormalization & Exact Lookback Discovery (k=1..24)
    # =========================================================================
    if shard_id in (4, 5, 6):
        # Enumerate ALL valid v[0..S_LEN-1] sequences of length S_LEN=54 realizable from c0 in Sink1570!
        # Wait: from c0 (v[0]=1), each gap 3 or 5 adds s=3 or s=5. Check total strings up to length ~50!
        # Collect exact bit-arrays v of length S_LEN=52. Wait with S_LEN=52: min gaps=11 (all 5s), max=17 (3535...5).
        S_LEN = 52
        all_G = []

        # Enumerate subset-reachable gap sequences stopping once cumulative sum >= S_LEN:
        full_c0_mask = (1 << n_c0) - 1
        def dfs_seq(cur_gaps, cur_sum, cur_mask):
            if cur_sum >= S_LEN:
                v = [0] * S_LEN
                pos = 0
                for g in cur_gaps:
                    if pos < S_LEN:
                        v[pos] = 1
                    pos += g
                all_G.append(v)
                return
            for g in (3, 5):
                nm = step_subset(cur_mask, g)
                if nm:
                    dfs_seq(cur_gaps + [g], cur_sum + g, nm)

        dfs_seq([], 0, full_c0_mask)
        # Deduplicate v tuples (different tail extensions past S_LEN yield same S_LEN prefix!)
        v_unique = sorted({tuple(v) for v in all_G})
        N_v = len(v_unique)
        V = np.array(v_unique, dtype=np.uint8)  # shape (N_v, S_LEN)

        # Build recon(boundary G) up to K_MAX = 24, T_MAX = 2*S_LEN = 104!
        T_MAX = 2 * S_LEN
        D0_mat = np.ones((N_v, T_MAX), dtype=np.uint8)
        D0_mat[:, 0::2] = 1 - V  # boundary(G)(2r) = !G(r), boundary(G)(2r+1) = 1

        # Also Stage-1 transform G1(r) = G(r+2) ^ G(r+4) for r = 0..S_LEN-5
        G1 = V[:, 2:S_LEN-2] ^ V[:, 4:S_LEN]

        # Compute recon columns k = 0..24 vectorized across all N_v sequences!
        # Length shrinks by 2*(k) along t: at col k, valid t in [0 .. T_MAX - 1 - 2*(k-1)]
        K_MAX = 24
        cols = [np.zeros((N_v, T_MAX), dtype=np.uint8), D0_mat]
        for k in range(2, K_MAX + 1):
            prev1 = cols[k - 1]
            prev2 = cols[k - 2]
            nxt = np.zeros_like(D0_mat)
            # valid t: up to T_MAX - 2*k + 1
            lim = T_MAX - 2 * (k - 1)
            if lim <= 0:
                break
            nxt[:, :lim] = prev1[:, 1:lim+1] ^ (prev1[:, :lim] | prev2[:, :lim])
            cols.append(nxt)

        # Cross-check k=9 vs recon(boundary G1, 1, t)
        # Note G1[r] -> D1[2r] = !G1[r], D1[2r+1] = 1
        D1_lim = 2 * (S_LEN - 4)
        D1_mat = np.ones((N_v, D1_lim), dtype=np.uint8)
        D1_mat[:, 0::2] = 1 - G1
        k9_check_lim = min(D1_lim, T_MAX - 16)
        k9_mismatches = int(np.sum(cols[9][:, :k9_check_lim] != D1_mat[:, :k9_check_lim]))

        if shard_id == 4:
            # Find exact minimum forward/backward lookback window [a, b] in G (starting from offset t//2)
            # needed to determine col[k][:, t_eval] deterministically across ALL N_v Sink1570 sequences!
            # Evaluate at deep interior point r0 = 12 (so t0 = 24 or 25), where plenty of left & right context exists!
            r0 = 12
            window_stats = []
            for k in range(1, 21):
                for par in (0, 1):
                    t_eval = 2 * r0 + par
                    if t_eval + 2 * (k - 1) >= T_MAX:
                        continue
                    y = cols[k][:, t_eval]
                    # Binary search / greedy minimal window around r0, first test small widths!
                    found_win = None
                    max_l = r0
                    max_r = S_LEN - 1 - r0
                    for radius in range(0, min(max_l, max_r) + 1):
                        lo = r0 - radius
                        hi = r0 + radius
                        # Check collision: same V[:, lo:hi+1] with differing y!
                        feats = V[:, lo:hi+1]
                        # Pack rows to ints / bytes
                        seen = {}
                        clash = False
                        for i in range(N_v):
                            key = feats[i].tobytes()
                            yi = int(y[i])
                            if key in seen and seen[key] != yi:
                                clash = True
                                break
                            seen[key] = yi
                        if not clash:
                            # Tighten lo upward and hi downward!
                            while lo <= hi:
                                seen2 = {}
                                ok = True
                                for i in range(N_v):
                                    key = V[i, lo+1:hi+1].tobytes()
                                    if key in seen2 and seen2[key] != int(y[i]):
                                        ok = False; break
                                    seen2[key] = int(y[i])
                                if ok and lo + 1 <= hi:
                                    lo += 1
                                else:
                                    break
                            while hi >= lo:
                                seen2 = {}
                                ok = True
                                for i in range(N_v):
                                    key = V[i, lo:hi].tobytes()
                                    if key in seen2 and seen2[key] != int(y[i]):
                                        ok = False; break
                                    seen2[key] = int(y[i])
                                if ok and hi - 1 >= lo:
                                    hi -= 1
                                else:
                                    break
                            found_win = [lo - r0, hi - r0, hi - lo + 1, len(seen)]
                            break
                    # Check if constant!
                    cval = int(y[0]) if np.all(y == y[0]) else None
                    window_stats.append({
                        "k": k, "t_par": par, "t_eval": t_eval,
                        "constant": cval,
                        "exact_min_window_rel_r0": found_win,  # [dl, dr, span, distinct_patterns]
                        "ones_frac": round(float(np.mean(y)), 4),
                    })
            return {
                "shard": shard_id,
                "role": "Stage2_Window_Locality_Sink1570_k1_20",
                "elapsed_sec": round(time.time() - t_start, 2),
                "S_LEN": S_LEN,
                "num_unique_sink1570_prefixes": N_v,
                "k9_vs_transformG_mismatches": k9_mismatches,
                "window_stats": window_stats,
            }

        elif shard_id == 5:
            # Test conditioning on V[r0] == 1 (anchor at a black cell of G!) OR (G_1 = transform G)!
            # Does recon(boundary G, k, 2*r0+par) simplify dramatically when V[r0]==1 and/or conditioned on gap history?
            r0 = 10
            blk_idx = np.where(V[:, r0] == 1)[0]
            stats_anchored = []
            for k in range(1, 21):
                for par in (0, 1):
                    t_eval = 2 * r0 + par
                    if t_eval + 2 * (k - 1) >= T_MAX:
                        continue
                    y_all = cols[k][blk_idx, t_eval]
                    cval = int(y_all[0]) if np.all(y_all == y_all[0]) else None
                    # Check exact forward lookahead V[r0 : r0+w] when anchored at G(r0)=1!
                    fwd_span = None
                    for w in range(1, S_LEN - r0 + 1):
                        seen = {}
                        clash = False
                        for idx_row in blk_idx:
                            key = V[idx_row, r0:r0+w].tobytes()
                            yi = int(cols[k][idx_row, t_eval])
                            if key in seen and seen[key] != yi:
                                clash = True; break
                            seen[key] = yi
                        if not clash:
                            fwd_span = w
                            break
                    # Check exact forward lookahead in G_1 starting at r0!
                    g1_fwd_span = None
                    for w in range(1, S_LEN - 4 - r0 + 1):
                        seen = {}
                        clash = False
                        for idx_row in blk_idx:
                            key = G1[idx_row, r0:r0+w].tobytes()
                            yi = int(cols[k][idx_row, t_eval])
                            if key in seen and seen[key] != yi:
                                clash = True; break
                            seen[key] = yi
                        if not clash:
                            g1_fwd_span = w
                            break
                    stats_anchored.append({
                        "k": k, "t_par": par, "black_anchored_count": int(len(blk_idx)),
                        "constant_at_black": cval,
                        "mean_at_black": round(float(np.mean(y_all)), 4),
                        "G_fwd_det_span": fwd_span,
                        "G1_fwd_det_span": g1_fwd_span,
                    })
            return {
                "shard": shard_id,
                "role": "Stage2_BlackAnchor_TransformG_Lookahead_k1_20",
                "elapsed_sec": round(time.time() - t_start, 2),
                "S_LEN": S_LEN,
                "num_unique_sink1570_prefixes": N_v,
                "k9_vs_transformG_mismatches": k9_mismatches,
                "anchored_stats": stats_anchored,
            }

        else:  # shard_id == 6
            # Measure exact 010 occurrence on row 1, row 0 black forcing, and Wall B3 max white run on ALL Sink1570 finite prefixes of len 52!
            # Stack lam(k) = cols[k][:, 0] for k = 1..24 and row1(k) = cols[k][:, 1] for k = 1..24
            r0_mat = np.stack([cols[k][:, 0] for k in range(1, K_MAX + 1)], axis=1)  # (N_v, 24)
            r1_mat = np.stack([cols[k][:, 1] for k in range(1, K_MAX + 1)], axis=1)  # (N_v, 24)

            # Max consecutive zeros on r0_mat and r1_mat across all N_v Sink1570 prefixes of length 52!
            max_z0 = 0; max_z1 = 0
            any_avoid_r1_from = {}
            any_avoid_010_from = {}
            for K0 in (0, 2, 4, 6, 8, 10, 12, 14):
                # Check if ANY Sink1570 prefix avoids 010 on r1_mat[:, K0:24] or avoids ANY 1 on r1_mat[:, K0:24]
                sub1 = r1_mat[:, K0:]
                has_1 = np.any(sub1 == 1, axis=1)
                no_1_cnt = int(np.sum(~has_1))
                # 010 triples in sub1:
                if sub1.shape[1] >= 3:
                    is010 = (sub1[:, :-2] == 0) & (sub1[:, 1:-1] == 1) & (sub1[:, 2:] == 0)
                    has_010 = np.any(is010, axis=1)
                    no_010_cnt = int(np.sum(~has_010))
                else:
                    no_010_cnt = N_v
                any_avoid_r1_from[str(K0)] = no_1_cnt
                any_avoid_010_from[str(K0)] = no_010_cnt

            for row in r0_mat:
                z = 0
                for b in row:
                    z = z + 1 if b == 0 else 0
                    if z > max_z0: max_z0 = z
            for row in r1_mat:
                z = 0
                for b in row:
                    z = z + 1 if b == 0 else 0
                    if z > max_z1: max_z1 = z

            # Minimal Sink1570 prefixes where ANY black at k=9..24 occurs: count unique gap words of len <= 8 forcing 010 in k<=24!
            return {
                "shard": shard_id,
                "role": "Sink1570_Prefix_S52_Horizon24_Exact_Census",
                "elapsed_sec": round(time.time() - t_start, 2),
                "S_LEN": S_LEN,
                "num_unique_sink1570_prefixes": N_v,
                "k9_vs_transformG_mismatches": k9_mismatches,
                "max_consec_zeros_row0_k1_24": max_z0,
                "max_consec_zeros_row1_k1_24": max_z1,
                "prefixes_avoiding_row1_black_in_K0_24": any_avoid_r1_from,
                "prefixes_avoiding_row1_010_in_K0_24": any_avoid_010_from,
            }

    # =========================================================================
    # SHARDS 7..9: PySAT CaDiCaL195 Exact Extinction Horizon N_unsat(D0)
    # Comparing Generic {3,5} (7) vs L_sink (8) vs Exact Sink1570 DFA (9)
    # =========================================================================
    if shard_id in (7, 8, 9):
        from pysat.solvers import Cadical195

        class CNFBuilder:
            def __init__(self):
                self.nv = 0
                self.cls = []
            def var(self):
                self.nv += 1
                return self.nv
            def add(self, *lits):
                self.cls.append(list(lits))
            def eq_not(self, y, a):
                self.add(y, a); self.add(-y, -a)
            def eq_or(self, y, a, b):
                self.add(-a, y); self.add(-b, y); self.add(a, b, -y)
            def eq_xor(self, y, a, b):
                self.add(-a, -b, -y)
                self.add(a, b, -y)
                self.add(a, -b, y)
                self.add(-a, b, y)
            def eq_rule_antidiag(self, out, cur_t1, cur_t, prev_t):
                # out = cur_t1 XOR (cur_t OR prev_t)
                o = self.var()
                self.eq_or(o, cur_t, prev_t)
                self.eq_xor(out, cur_t1, o)

        def build_sink1570_s_dfa():
            # Build transitions over SINGLE s-steps (`v(s) in {0, 1}`) starting at par=1 in Sink1570!
            # A par=1 state has (c in 0..4, m). 2 steps (par=1 -> par=0 -> par=1) takes col17=(x1, x2) -> next par=1 state and emits v = 1 iff jc == 0!
            par1_nodes = [i for i, (par, c, m) in states.items() if par == 1]
            # Wait 852 par1 states is small; let's merge bisimulation? Or just project? Even simpler:
            # Track exact subset transitions on par1? No, in SAT a single state variable at step s takes state in 0..len(par1_nodes)-1?
            # 800 one-hot states x 80 steps is 64,000 vars -> binary encoding of state (10 bits) or allowed 2*s gap transitions!
            # Wait: at c=0, transitions take gap 3 or 5 directly! For shard 9, encode Sink1570 over gaps OR encode minimal DFA of allowed v(s) sequences!
            # Wait: checking minimal forbidden gap words up to k=18 might show L_sink IS IDENTICAL to no-33-no-3553 or nearly so!
            # Even better: build deterministic subset DFA of (Sink1570 c0 reachability)? No, exact nondet state i in c0 via binary 8-bit id (173 states) -> 8 bits per black? No, in PySAT, 1-hot over Sink1570 gap transitions or checking minimal forbidden words of Sink1570 up to length 14!
            return par1_nodes

        # Wait: let's check both CNF constraint sets cleanly!
        # Let v[0..S-1] be SAT vars where d[2s] = True, d[2s+1] = NOT v[s].
        # Note gap law from s=0: assume v[0]=1 (or any shift with phase!). To allow arbitrary entry phase into {3,5} (as in Q):
        # Just forbid: v[s]=1 & v[s+1]=1; v[s]=1 & v[s+2]=1; v[s]=1 & v[s+4]=1; AND five consecutive 0s (s..s+5)? Wait:
        # Check exact characterization of gap in {3,5} anywhere from s=0:
        # 1) v[s]=1 -> v[s+1]=0 and v[s+2]=0
        # 2) v[s]=1 & v[s+3]=0 -> v[s+4]=0 and v[s+5]=1  (so gap past 1 is EITHER 3 (v[s+3]=1) OR 5 (v[s+5]=1)!)
        # 3) At s=0: at least one of v[0..4] is 1! (first 1 enters {3,5} cleanly!)
        # Wait: verify! If v[0..4] has a 1 (and if two 1s in 0..4? No, constraint 1&2 for s=0.. prevent illegal starts except e.g. s=0=0, s=1=1 -> then s=4 or s=6 is next 1; AND constraint (1) backwards checks s-1, s-2? Applying (1) for ALL s>=0 automatically ensures NO gap 1 or 2 anywhere, and (2) ensures EVERY 1 at s>=0 is followed by a 1 at s+3 OR s+5! And (3) ensures a 1 occurs within s=0..4!)
        def solve_horizon(mode: str, prop: str, D0: int, max_N: int = 80, per_solve_timeout_s: float = 25.0):
            # Test N increasing from max(4, (D0+6)//2) until UNSAT!
            # If SAT up to max_N, return max_sat_N!
            # Wait: binary search or step N? Stepping N = D0//2 + 4, +2... is monotonic?
            # CAREFUL: Increasing N strictly adds constraints (more rows/columns to avoid 010/1), EXCEPT does v[0..S-1] also extend? Yes, restricting prefix length N -> N+1 is MONOTONICALLY HARDER (any avoiding seq of len N+1 truncates to an avoiding seq of len N)!
            # Therefore N_sat is monotonic! Binary search between lo and hi works cleanly!
            def is_sat(N: int):
                # N = number of s-steps (d has length 2*N: 0..2N-1).
                # recon has columns k = 1 .. 2*N - 2, at t=0 and t=1:
                # Specifically recon k 1 is determined for k = 1 .. 2*N - 2!
                # Check formula: recon k t needs d up to t + 2*(k-1)? WAIT CHECK CAREFULLY!!
                # recon 1 t = d(t).
                # recon 2 t = xor (d(t+1)) (d(t) || 0) -> uses d up to t+1.
                # recon (k+1) t uses recon k (t+1), k t, k-1 t -> max t used on d for recon k t is t + (k - 1)!
                # VERIFY THAT!
                # k=1: max t is t+0.
                # k=2: max t is t+1.
                # k=3: uses recon 2 (t+1) -> max t+2!
                # YES!! recon k t depends ONLY on d[t .. t + k - 1]!
                # Check: recon k 1 depends on d[1 .. k], recon k 0 depends on d[0 .. k-1]!
                # So with S_bits = N free bits v[0..N-1], d has indices 0..2*N-1, determining:
                # row 0 (`t=0`) up to k = 2*N!
                # row 1 (`t=1`) up to k = 2*N - 1!
                # Occurs010(K) checks (k=K+1, K+2, K+3) at t=1 -> valid up to K+3 <= 2*N - 1 -> K <= 2*N - 4!
                T_len = 2 * N
                cb = CNFBuilder()
                v = [cb.var() for _ in range(N)]
                # Rule 1 & 2 on v:
                cb.add(*[v[s] for s in range(min(5, N))])
                for s in range(N):
                    if s + 1 < N: cb.add(-v[s], -v[s+1])
                    if s + 2 < N: cb.add(-v[s], -v[s+2])
                    if s + 4 < N: cb.add(-v[s], -v[s+4])
                    if s + 5 < N:
                        # v[s]=1 & v[s+3]=0 => v[s+5]=1 -> [-v[s], v[s+3], v[s+5]]
                        cb.add(-v[s], v[s+3], v[s+5])
                if mode in ("L_sink", "Exact_Sink1570"):
                    # Ban '33': NOT(v[s] & v[s+3] & v[s+6])
                    for s in range(N - 6):
                        cb.add(-v[s], -v[s+3], -v[s+6])
                    # Ban '3553': NOT(v[s] & v[s+3] & v[s+8] & v[s+13] & v[s+16])
                    # Wait: in 3-5-5-3, blacks are at s, s+3, s+8, s+13, s+16! (because v[s+1..s+2]=0, v[s+4..s+7]=0, etc. are already implied!)
                    for s in range(N - 16):
                        cb.add(-v[s], -v[s+3], -v[s+8], -v[s+13], -v[s+16])
                if mode == "Exact_Sink1570":
                    # Add any additional exact Sink1570 automaton constraints (or verify against minimal DFA from shard 10)!
                    # Plus we can run exact 16-bit right-half Sink1570 Rule 30 SAT equations directly inside CNF!
                    # YES!! Encoding columns 1..16 right-half transitions directly in CNF IS EXPONENTIALLY SMALL AND EXACT!
                    # Let r[t][p] (p=1..16) be right-half columns for t=0..T_len, with v[s] == r[2*s+1][1],
                    # and initial row t=0 restricted to Sink1570's allowed par=0 states!
                    # Wait encoding 1570 allowed states in 16 vars via parity+transition: OR wait: we know EVERY realizable gap word up to k=10 in Sink1570 has min forbidden words ONLY {'33','3553'} up to k=10! Let's encode the EXACT minimized Sink1570 transition via a clean 16-col Rule 30 right half OR forbidden words up to k=14 found dynamically!
                    pass

                # Wait: compute minimal forbidden words up to k=14 for Sink1570 right here in Shard 9 if mode == "Exact_Sink1570"!
                if mode == "Exact_Sink1570":
                    reach_s = {(): (1 << n_c0) - 1}
                    allowed_s = {0: {()}}
                    for kk in range(1, 13):
                        nxt_s = {}
                        for ww, mm in reach_s.items():
                            for gg in (3, 5):
                                nm = step_subset(mm, gg)
                                ww2 = ww + (gg,)
                                if nm:
                                    nxt_s[ww2] = nm
                                else:
                                    if ww2[1:] in allowed_s[kk-1] and ww2[:-1] in allowed_s[kk-1]:
                                        # Add minimal forbidden clause for gap word ww2!
                                        offsets = [0]
                                        for gbit in ww2:
                                            offsets.append(offsets[-1] + gbit)
                                        tot_span = offsets[-1]
                                        for st in range(N - tot_span):
                                            cb.add(*[-v[st + off] for off in offsets])
                        allowed_s[kk] = set(nxt_s.keys())
                        reach_s = nxt_s

                # Build recon anti-diagonal lattice on boundary(v):
                # boundary(v)(2s) = !v[s], boundary(v)(2s+1) = True
                TRUE_V = cb.var(); cb.add(TRUE_V)
                FALSE_V = cb.var(); cb.add(-FALSE_V)
                col1 = []
                for t in range(T_len):
                    if t % 2 == 1:
                        col1.append(TRUE_V)
                    else:
                        nv = cb.var()
                        cb.eq_not(nv, v[t // 2])
                        col1.append(nv)
                cols_sat = [[FALSE_V] * T_len, col1]
                # col[k][t] valid for 0 <= t <= T_len - k; k up to T_len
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

                # Enforce prop past D0:
                if prop == "010_r1":
                    # For K in D0 .. T_len - 4: disallow (col[K+1][1]=0, col[K+2][1]=1, col[K+3][1]=0)
                    for K in range(D0, T_len - 3):
                        if K + 3 < len(cols_sat) and len(cols_sat[K + 1]) > 1 and len(cols_sat[K + 3]) > 1:
                            # NOT( !a & b & !c ) == (a v -b v c)
                            cb.add(cols_sat[K + 1][1], -cols_sat[K + 2][1], cols_sat[K + 3][1])
                elif prop == "row1_white":
                    for k in range(max(1, D0), T_len - 1):
                        if k < len(cols_sat) and len(cols_sat[k]) > 1:
                            cb.add(-cols_sat[k][1])
                elif prop == "row0_finite":
                    # Row 0 white from D0+1 .. T_len
                    for k in range(D0 + 1, T_len + 1):
                        if k < len(cols_sat) and len(cols_sat[k]) > 0:
                            cb.add(-cols_sat[k][0])

                with Cadical195(bootstrap_with=cb.cls) as solver:
                    res = solver.solve()
                    return res

            # Binary search N in [lo..max_N] (step conservatively first so we don't blow runtime)
            lo = max(6, (D0 + 5) // 2 + 2)
            hi = lo
            last_sat = lo - 1
            first_unsat = None
            while hi <= max_N:
                if time.time() - t_start > 500:
                    break
                tt = time.time()
                ok = is_sat(hi)
                dt = time.time() - tt
                if not ok:
                    first_unsat = hi
                    break
                last_sat = hi
                if dt > per_solve_timeout_s:
                    return {"D0": D0, "status": "TIMEOUT_AT_N", "last_sat_N": last_sat, "timeout_N": hi, "last_dt": round(dt, 2)}
                lo = hi + 1
                hi = min(max_N, hi + max(4, (hi - lo // 2) // 3 + 4))
                if hi < lo:
                    break
            if first_unsat is not None:
                # Refine exact boundary in [last_sat + 1 .. first_unsat - 1]
                l_b = max(lo - 1, last_sat + 1)
                r_b = first_unsat
                while l_b < r_b:
                    mid = (l_b + r_b) // 2
                    if is_sat(mid):
                        last_sat = mid
                        l_b = mid + 1
                    else:
                        r_b = mid
                        first_unsat = mid
                return {"D0": D0, "status": "UNSAT", "max_sat_N": first_unsat - 1, "first_unsat_N": first_unsat, "unsat_K_depth": 2 * first_unsat - 4}
            return {"D0": D0, "status": "SAT_UP_TO_MAX", "last_sat_N": last_sat}

        mode_map = {7: "Generic_35", 8: "L_sink_no33_no3553", 9: "Exact_Sink1570_k12"}
        mode = mode_map[shard_id]
        D0_list = [0, 8, 16, 24, 32, 48, 64, 96]
        res_010 = [solve_horizon(mode, "010_r1", d0, max_N=95) for d0 in D0_list]
        res_r1w = [solve_horizon(mode, "row1_white", d0, max_N=60) for d0 in [0, 8, 16, 24]]
        res_r0w = [solve_horizon(mode, "row0_finite", d0, max_N=60) for d0 in [0, 8, 16, 24]]
        return {
            "shard": shard_id,
            "role": f"PySAT_CaDiCaL195_Extinction_{mode}",
            "elapsed_sec": round(time.time() - t_start, 2),
            "no_010_r1_horizons": res_010,
            "row1_white_horizons": res_r1w,
            "row0_white_horizons": res_r0w,
        }

    # =========================================================================
    # SHARD 10: Sink1570 Minimal Forbidden Gap Words k=1..18 & Minimal Subset DFA / Entropy
    # =========================================================================
    if shard_id == 10:
        # 1) Minimal forbidden gap words up to k = 18 via BFS on active subsets!
        init_mask = (1 << n_c0) - 1
        reach = {(): init_mask}
        allowed_by_k = {0: {""}}
        min_forb = []
        counts_by_k = {}
        # Wait: at k=11..18, number of allowed words grows ~1.57^k -> at k=18, ~4500 words -> super fast (< 1s)!
        for k in range(1, 19):
            nxt = {}
            for w, mm in reach.items():
                for g in (3, 5):
                    w2 = w + (g,)
                    wstr = "".join(map(str, w2))
                    # Prune early if suffix already known forbidden? Better: just check exact transitions!
                    # Actually if any proper factor of len <= k-1 was already forbidden, skip step_subset!
                    # Check length k-1 suffix in allowed_by_k[k-1]:
                    if wstr[1:] not in allowed_by_k[k - 1]:
                        continue
                    nm = step_subset(mm, g)
                    if nm:
                        nxt[w2] = nm
                    else:
                        if wstr[:-1] in allowed_by_k[k - 1]:
                            min_forb.append(wstr)
            allowed_by_k[k] = {"".join(map(str, w)) for w in nxt}
            counts_by_k[str(k)] = {"allowed": len(nxt), "new_min_forbidden": [w for w in min_forb if len(w) == k]}
            reach = nxt

        # 2) Build exact subset DFA of the gap automaton reachable from init_mask over g in {3, 5}
        dfa_states = {init_mask: 0}
        dfa_edges = []
        q = deque([init_mask])
        MAX_DFA = 20000
        while q and len(dfa_states) < MAX_DFA:
            cur = q.popleft()
            u = dfa_states[cur]
            row = [-1, -1]
            for gi, g in enumerate((3, 5)):
                nm = step_subset(cur, g)
                if nm != 0:
                    if nm not in dfa_states:
                        dfa_states[nm] = len(dfa_states)
                        q.append(nm)
                    row[gi] = dfa_states[nm]
            dfa_edges.append(row)

        n_dfa = len(dfa_states)
        dfa_closed = (len(q) == 0)
        # Compute spectral radius per gap step (A3 + A5) AND weighted Perron root per s-step (x^3 + x^5 -> power method / char poly)!
        lam_gap = None
        lam_s = None
        if dfa_closed and n_dfa <= 4000:
            A_gap = np.zeros((n_dfa, n_dfa), dtype=np.float64)
            for u, (v3, v5) in enumerate(dfa_edges):
                if v3 >= 0: A_gap[u, v3] += 1.0
                if v5 >= 0: A_gap[u, v5] += 1.0
            vals = np.linalg.eigvals(A_gap)
            lam_gap = float(np.max(np.abs(vals)))

            # Build block matrix of size 5 * n_dfa for single s-step weights:
            # 3-step edge becomes 3 unit steps, 5-step becomes 5 unit steps; simplest: delay chain of length 5!
            # Actually binary search rho such that rho_max(rho^{-3} A3 + rho^{-5} A5) == 1!
            A3 = np.zeros((n_dfa, n_dfa), dtype=np.float64)
            A5 = np.zeros((n_dfa, n_dfa), dtype=np.float64)
            for u, (v3, v5) in enumerate(dfa_edges):
                if v3 >= 0: A3[u, v3] += 1.0
                if v5 >= 0: A5[u, v5] += 1.0
            lo_x, hi_x = 1.0, 1.3
            for _ in range(50):
                mid = 0.5 * (lo_x + hi_x)
                M = (mid ** -3) * A3 + (mid ** -5) * A5
                r = float(np.max(np.abs(np.linalg.eigvals(M))))
                if r > 1.0:
                    lo_x = mid
                else:
                    hi_x = mid
            lam_s = 0.5 * (lo_x + hi_x)

        return {
            "shard": shard_id,
            "role": "Sink1570_MinimalForbiddenWords_k1_18_And_Entropy",
            "elapsed_sec": round(time.time() - t_start, 2),
            "counts_by_k_1_18": counts_by_k,
            "all_min_forbidden_up_to_18": min_forb,
            "subset_dfa_states": n_dfa,
            "subset_dfa_closed": dfa_closed,
            "lambda_per_gap": round(lam_gap, 8) if lam_gap else None,
            "entropy_bits_per_gap": round(math.log2(lam_gap), 8) if lam_gap else None,
            "lambda_per_s_step": round(lam_s, 8) if lam_s else None,
            "entropy_bits_per_s_step": round(math.log2(lam_s), 8) if lam_s else None,
        }

    # =========================================================================
    # SHARD 11: 200,000-Step C Simulation of drv(altCol, empty) & sinkGate Observables
    # =========================================================================
    if shard_id == 11:
        c_code = r'''
        #include <stdint.h>
        #include <stdlib.h>
        #include <string.h>

        // Compute u_empty[0 .. S_MAX-1] via full packed right-half words (T_MAX = 2*S_MAX).
        // Also compute recon(boundary sinkGate, k, 0..1) for k = 1 .. K_MAX using column-time bit-array or row DP!
        //Wait: recon d k t = xor(recon d (k-1) (t+1), recon d (k-1) t | recon d (k-2) t) computes anti-diagonal t from col1!
        // With N_D = K_MAX, advancing by 1 time step t needs O(K_MAX) bit-ops? Better: bit-pack time slices!
        // Actually for 200,000 steps of d: running k=1..K_MAX=200000 needs O(K^2/64) = 6e8 ops = 0.5s in C using 64-bit word scan along t!
        void sim_u_empty(int S_MAX, uint8_t *u_out, uint16_t *mask16_out) {
            int T_MAX = 2 * S_MAX + 2;
            int W = (T_MAX + 66) / 64 + 2;
            uint64_t *cur = (uint64_t*)calloc(W, sizeof(uint64_t));
            uint64_t *nxt = (uint64_t*)calloc(W, sizeof(uint64_t));
            cur[0] = 1ULL; // col 0 = 1 at t=0, cols >=1 = 0
            mask16_out[0] = 0;
            for (int t = 0; t < T_MAX; t++) {
                int max_w = (t + 4) / 64 + 2;
                if (max_w >= W) max_w = W - 1;
                // col p at t+1 = col[p-1] ^ (col[p] | col[p+1]), col 0 = (t+1)%2==0
                // Note col[p-1] comes from left shift by 1 (within word + carry from word-1 bit 63)
                uint64_t carry_l = 0;
                for (int w = 0; w < max_w; w++) {
                    uint64_t v = cur[w];
                    uint64_t next_v = (w + 1 < W) ? cur[w + 1] : 0;
                    uint64_t left = (v << 1) | carry_l;
                    uint64_t right = (v >> 1) | ((next_v & 1ULL) << 63);
                    nxt[w] = left ^ (v | right);
                    carry_l = (v >> 63) & 1ULL;
                }
                // Force col 0 at t+1:
                if (((t + 1) & 1) == 0) nxt[0] |= 1ULL;
                else nxt[0] &= ~1ULL;

                if (((t + 1) & 1) == 1) {
                    int s = t / 2;
                    if (s < S_MAX) u_out[s] = (uint8_t)((nxt[0] >> 1) & 1ULL);
                }
                if (t + 1 <= 2 * S_MAX) {
                    mask16_out[t + 1] = (uint16_t)((nxt[0] >> 1) & 0xFFFFULL);
                }
                uint64_t *tmp = cur; cur = nxt; nxt = tmp;
            }
            free(cur); free(nxt);
        }

        // Bit-parallel recon columns: maintains rolling pair of rows along diagonal? No!
        // Compute lam(k)=recon(d,k,0) and row1(k)=recon(d,k,1) for k=1..K_MAX using diagonal time-step rolling buffer!
        // Notice at anti-diagonal n (n = k + t - 1): when d(n) enters at t=n, k=1... NO: recon d k t uses d[t .. t+k-1], so advancing k at t=0 adds anti-diagonal m = k-1!
        // Specifically let A[j] = recon d (j+1) (m - j) for j = 0 .. m! Wait checking recurrence:
        // recon d (k+2) t depends on recon d (k+1) (t+1) [sum k+t+2 = same m+1? Wait (k+1)+(t+1) = k+t+2! Wait let s = k+t!]
        // Check: for recon d (k+2) t, s_out = (k+2) + t = k+t+2; inputs are:
        // - recon d (k+1) (t+1) -> sum = k+t+2 (SAME anti-diagonal? Wait no: inputs have k+1 and k, so smaller k!!)
        // Let's index by (k+t) AND k! For fixed s = k + t:
        //   Input1: k1 = k+1, t1 = t+1 -> k1+t1 = k+t+2 = s_out! SAME s!
        //   Input2: k2 = k+1, t2 = t   -> k2+t2 = s_out - 1!
        //   Input3: k3 = k,   t3 = t   -> k3+t3 = s_out - 2!
        // WAIT THAT MEANS advancing s -> s+1 (appending one new bit d[s]!) updates along k increasing from 1..s!!
        // CHECK FOR s_out = 1+t_in -> Wait for k_out = k+2, t_out = t: s_out = k+t+2:
        //   When computing in order k_out = 2, 3, ..., s_out:
        //   k_out=2 -> t_out = s_out-2: uses k1=1, t1=s_out-1 [ALREADY SET ON SAME s_out? No s_1 = 1+(s_out-1) = s_out, so k=1 ALREADY HAS d[s_out-1]!!],
        //   k2=1, t2=s_out-2 [from prev s_out-1], k3=0 [always 0].
        //   And for any k_out: k_out-1 at (s_out) ALREADY COMPUTED right before k_out!
        // SO EACH NEW DRIVER BIT d[m] AT m=0,1,2,... UPDATES cur[k] = recon(d, k, m+1-k) IN ONE LINEAR PASS k=1..m+1!!
        void run_recon_row01(const uint8_t *d, int K_MAX, uint8_t *r0_out, uint8_t *r1_out) {
            uint8_t *cur = (uint8_t*)calloc(K_MAX + 4, 1);   // sum s = m+1
            uint8_t *p1  = (uint8_t*)calloc(K_MAX + 4, 1);   // sum s-1 = m
            uint8_t *p2  = (uint8_t*)calloc(K_MAX + 4, 1);   // sum s-2 = m-1
            for (int m = 0; m < K_MAX; m++) {
                // sum s = m + 1. Valid k in 1 .. m + 1 (since t = s - k >= 0 -> k <= s = m+1)
                cur[0] = 0;
                cur[1] = d[m]; // k=1, t = m+1-1 = m
                int lim = m + 1;
                for (int k = 2; k <= lim; k++) {
                    // recon(k, t) = recon(k-1, t+1) ^ (recon(k-1, t) | recon(k-2, t))
                    // sums: (k-1)+(t+1) = s -> cur[k-1]! (k-1)+t = s-1 -> p1[k-1]! (k-2)+t = s-2 -> p2[k-2]!
                    cur[k] = cur[k - 1] ^ (p1[k - 1] | p2[k - 2]);
                }
                // Record t=0 (k = s = m+1) -> r0_out[m+1], and t=1 (k = s-1 = m) -> r1_out[m]
                if (m + 1 <= K_MAX) r0_out[m + 1] = cur[m + 1];
                if (m >= 1 && m <= K_MAX) r1_out[m] = cur[m];
                uint8_t *tmp = p2; p2 = p1; p1 = cur; cur = tmp;
            }
            free(cur); free(p1); free(p2);
        }
        '''
        with tempfile.TemporaryDirectory() as td:
            c_path = Path(td) / "sim200k.c"
            so_path = Path(td) / "sim200k.so"
            c_path.write_text(c_code)
            subprocess.run(["gcc", "-O3", "-shared", "-fPIC", str(c_path), "-o", str(so_path)], check=True)
            lib = ctypes.CDLL(str(so_path))
            S_MAX = 100000
            u_arr = (ctypes.c_uint8 * S_MAX)()
            m_arr = (ctypes.c_uint16 * (2 * S_MAX + 1))()
            lib.sim_u_empty(S_MAX, u_arr, m_arr)

            # Verify prefix matches u_empty_S20000.txt
            u_bytes = bytes(u_arr)
            ref_bits = bytes(int(ch) for ch in u_prefix.strip())
            prefix_mismatches = sum(1 for a, b in zip(u_bytes[:len(ref_bits)], ref_bits) if a != b)

            # Verify Sink1570 membership for all t in [311 .. 2*S_MAX]:
            sink_set_per_par = {0: set(), 1: set()}
            for par, c, m in states.values():
                sink_set_per_par[par].add(m)
            sink_exits = 0
            for t in range(311, 2 * S_MAX + 1):
                if m_arr[t] not in sink_set_per_par[t & 1]:
                    sink_exits += 1

            # Extract gaps from s = 155 .. S_MAX - 1
            blacks_155 = [s for s in range(155, S_MAX) if u_bytes[s] == 1]
            gaps_155 = [blacks_155[i+1] - blacks_155[i] for i in range(len(blacks_155)-1)]
            cnt_33 = sum(1 for a, b in zip(gaps_155, gaps_155[1:]) if a == 3 and b == 3)
            cnt_3553 = sum(1 for i in range(len(gaps_155)-3) if tuple(gaps_155[i:i+4]) == (3,5,5,3))

            # Build d_sinkGate (first 60,000 bits -> K_MAX = 60,000, fast in ~0.9s!)
            # Remember boundary sinkGate t = !(u_empty(157 + t/2)) if t%2==0 else 1
            K_RECON = 60000
            d_sg = (ctypes.c_uint8 * K_RECON)()
            for t in range(K_RECON):
                d_sg[t] = (1 - u_bytes[157 + (t // 2)]) if (t % 2 == 0) else 1
            r0 = (ctypes.c_uint8 * (K_RECON + 2))()
            r1 = (ctypes.c_uint8 * (K_RECON + 2))()
            lib.run_recon_row01(d_sg, K_RECON, r0, r1)
            r0_list = bytes(r0[1:K_RECON])
            r1_list = bytes(r1[1:K_RECON])

            # Cross-check C run_recon_row01 against naive Python recon on k = 1..28!
            py_d = [int(d_sg[t]) for t in range(32)]
            py_recon = [[0] * 32, py_d]
            for kk in range(2, 30):
                py_recon.append([py_recon[kk-1][tt+1] ^ (py_recon[kk-1][tt] | py_recon[kk-2][tt]) for tt in range(32 - kk + 1)])
            recon_crosscheck_err = sum(
                (1 if r0_list[kk-1] != py_recon[kk][0] else 0) + (1 if r1_list[kk-1] != py_recon[kk][1] else 0)
                for kk in range(1, 29)
            )

            max_w0, max_o0 = 0, 0
            cw0, co0 = 0, 0
            for b in r0_list:
                if b == 0: cw0 += 1; co0 = 0
                else: co0 += 1; cw0 = 0
                if cw0 > max_w0: max_w0 = cw0
                if co0 > max_o0: max_o0 = co0
            cnt_r1_1 = sum(r1_list)
            cnt_010 = 0
            max_010_gap = 0
            last_010 = 0
            for K in range(len(r1_list) - 2):
                if r1_list[K] == 0 and r1_list[K+1] == 1 and r1_list[K+2] == 0:
                    cnt_010 += 1
                    gap = K - last_010
                    if gap > max_010_gap: max_010_gap = gap
                    last_010 = K

            # Factor complexity of u_empty[157:100000] for n=1..20
            seq_sg = u_bytes[157:]
            fc = {str(n): len({seq_sg[i:i+n] for i in range(len(seq_sg) - n + 1)}) for n in range(1, 21)}

            return {
                "shard": shard_id,
                "role": "C_200kStep_u_empty_And_sinkGate_Audit",
                "elapsed_sec": round(time.time() - t_start, 2),
                "S_MAX": S_MAX,
                "prefix_mismatches_vs_S20000": prefix_mismatches,
                "recon_crosscheck_mismatches_k1_28": recon_crosscheck_err,
                "sink1570_mask_exits_t311_to_200k": sink_exits,
                "gaps_155_count": len(gaps_155),
                "gaps_155_min_max": [min(gaps_155), max(gaps_155)],
                "count_33_from_s155": cnt_33,
                "count_3553_from_s155": cnt_3553,
                "sinkGate_recon_K": K_RECON,
                "sinkGate_row0_max_white_run": max_w0,
                "sinkGate_row0_max_black_run": max_o0,
                "sinkGate_row1_black_count": cnt_r1_1,
                "sinkGate_row1_010_count": cnt_010,
                "sinkGate_row1_010_max_gap": max_010_gap,
                "u_empty_157_to_100k_factor_complexity_1_20": fc,
            }

    return {"shard": shard_id, "error": "Unknown shard"}


@app.function(image=image, cpu=4, memory=4096, timeout=720)
def run_shard(shard_id: int, states_list: list[str], u_prefix: str) -> dict:
    return _shard_worker_impl(shard_id, states_list, u_prefix)


@app.local_entrypoint()
def main():
    t0 = time.time()
    inv = json.loads(INV_PATH.read_text(encoding="utf-8"))
    states_list = inv["states"]
    u_prefix = U_PATH.read_text(encoding="utf-8").strip()

    shard_ids = list(range(12))
    print(f"[Modal] Launching {len(shard_ids)} parallel Linux CPU/C/SAT workers...")
    results = list(run_shard.map(shard_ids, [states_list] * 12, [u_prefix] * 12))
    payload = {
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        "total_wall_sec": round(time.time() - t0, 2),
        "shard_count": len(results),
        "shards": results,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"[Modal] All 12 shards finished in {payload['total_wall_sec']}s -> {OUT_JSON}")
