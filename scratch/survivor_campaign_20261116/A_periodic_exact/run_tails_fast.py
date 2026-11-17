import ctypes, json, time, sys, os
import numpy as np

U = open("../data/u_empty_S20000.txt").read().strip()

fc_lib = ctypes.CDLL("./fast_cyc.dll")
fc_lib.brent_scan_64.argtypes = [
    ctypes.c_uint64, ctypes.c_int, ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint64),
]
fc_lib.brent_scan_64.restype = ctypes.c_int

tc_lib = ctypes.CDLL("./tails_c.dll")
tc_lib.extract_col0_64.argtypes = [
    ctypes.c_uint64, ctypes.c_int, ctypes.c_uint64, ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_uint8)
]
tc_lib.extract_col0_64.restype = ctypes.c_int

tc_lib.prefix_pass_c.argtypes = [
    ctypes.POINTER(ctypes.c_uint8), ctypes.c_int, ctypes.c_uint8,
    ctypes.POINTER(ctypes.c_uint8)
]
tc_lib.prefix_pass_c.restype = ctypes.c_int

tc_lib.tail_cycle_c.argtypes = [
    ctypes.c_int, ctypes.POINTER(ctypes.c_uint8), ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_uint32), ctypes.c_uint32,
    ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)
]
tc_lib.tail_cycle_c.restype = ctypes.c_int

tc_lib.has010_cyclic_c.argtypes = [ctypes.POINTER(ctypes.c_uint8), ctypes.c_int]
tc_lib.has010_cyclic_c.restype = ctypes.c_uint64

tc_lib.minimize_kmp_c.argtypes = [ctypes.POINTER(ctypes.c_uint8), ctypes.c_int, ctypes.POINTER(ctypes.c_int32)]
tc_lib.minimize_kmp_c.restype = ctypes.c_int

tc_lib.try_global_sync_c.argtypes = [ctypes.POINTER(ctypes.c_uint8), ctypes.c_int, ctypes.POINTER(ctypes.c_uint8)]
tc_lib.try_global_sync_c.restype = ctypes.c_int

tc_lib.follow_to_sync_c.argtypes = [
    ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8), ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8), ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)
]
tc_lib.follow_to_sync_c.restype = ctypes.c_int


def necklaces_by_L(L):
    out = []
    def rec(prefix, s):
        if s == L:
            w = tuple(prefix)
            n = len(w)
            rots = [w[i:] + w[:i] for i in range(n)]
            if w == min(rots) and len(set(rots)) == n:
                out.append(w)
            return
        for g in (3, 5):
            if s + g <= L:
                prefix.append(g); rec(prefix, s + g); prefix.pop()
    rec([], 0)
    return out


def build_driver(b, w):
    tail = []
    for g in w:
        tail += [0] * (g - 1) + [1]
    L = len(tail)
    u_prefix = [int(U[s]) for s in range(b + 1)]
    def d(t):
        if t % 2 == 0:
            return 1
        s = t // 2
        v_s = u_prefix[s] if s <= b else tail[(s - b - 1) % L]
        return 1 - v_s
    return d, L


def compute_tail_col0(b, w, cap=300_000_000):
    d, L = build_driver(b, w)
    P = 2 * L
    assert P <= 64
    T0 = 2 * (b + 1)
    e_bits = 0
    for tau in range(P):
        e_bits |= d(T0 + tau) << tau
    mu = ctypes.c_uint64(); lam = ctypes.c_uint64()
    cnt1 = ctypes.c_uint64(); f1 = ctypes.c_uint64(); acc = ctypes.c_uint64()
    ok = fc_lib.brent_scan_64(
        ctypes.c_uint64(e_bits), P, cap,
        ctypes.byref(mu), ctypes.byref(lam), ctypes.byref(cnt1),
        ctypes.byref(f1), ctypes.byref(acc)
    )
    if not ok:
        return None
    mu_v, lam_v = int(mu.value), int(lam.value)
    col = np.empty(mu_v + lam_v, dtype=np.uint8)
    tc_lib.extract_col0_64(
        ctypes.c_uint64(e_bits), P, mu_v, lam_v,
        col.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))
    )
    return col[:mu_v], col[mu_v:], mu_v, lam_v, T0, d


class CascadeScratch:
    def __init__(self, init_pp=1024, init_lp=200_000):
        self.seen_cap = 0
        self.pre_cap = 0
        self.kmp_cap = 0
        self.stamp = 1
        self.ensure_pre(init_lp)
        self.ensure_tail(init_pp)

    def ensure_pre(self, lp):
        if lp + 16 > self.pre_cap:
            self.pre_cap = max(lp + 16, self.pre_cap * 2, 200_000)
            self.out_buf = np.empty(self.pre_cap, dtype=np.uint8)

    def ensure_kmp(self, pp):
        if pp + 16 > self.kmp_cap:
            self.kmp_cap = max(pp + 16, self.kmp_cap * 2, 4096)
            self.kmp_pi = np.empty(self.kmp_cap, dtype=np.int32)

    def ensure_tail(self, pp):
        need = 4 * pp + 16
        if need > self.seen_cap:
            self.seen_cap = max(need, self.seen_cap * 2)
            self.tail_buf = np.empty(self.seen_cap + 16, dtype=np.uint8)
            self.seen_k = np.empty(self.seen_cap, dtype=np.int32)
            self.seen_stamp = np.zeros(self.seen_cap, dtype=np.uint32)
            self.ensure_kmp(self.seen_cap)
            self.stamp = 1

    def next_stamp(self):
        self.stamp += 1
        if self.stamp >= 0xFFFFFFF0:
            self.seen_stamp.fill(0)
            self.stamp = 1
        return self.stamp


class TailCache:
    """Bounded/canonical cache of base periodic columns and their global-sync next cycles."""
    def __init__(self, scratch):
        self.scratch = scratch
        self.per_intern = {}
        self.per_arrays = []
        self.sync_info = {}    # pid -> (is_sync, next_pid)
        self.nonsync_cache = {}  # (pid, rot, s) -> (m0, extra, new_pid)

    def intern_per(self, arr):
        # Also minimize period via KMP first?
        pp = len(arr)
        self.scratch.ensure_kmp(pp)
        q = tc_lib.minimize_kmp_c(
            arr.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)), pp,
            self.scratch.kmp_pi.ctypes.data_as(ctypes.POINTER(ctypes.c_int32))
        )
        if q < pp:
            arr = arr[:q].copy()
        key = arr.tobytes()
        pid = self.per_intern.get(key)
        if pid is None:
            pid = len(self.per_arrays)
            self.per_intern[key] = pid
            self.per_arrays.append(arr)
        return pid

    def get_sync(self, pid):
        info = self.sync_info.get(pid)
        if info is None:
            arr = self.per_arrays[pid]
            pp = len(arr)
            sync_out = np.empty(pp, dtype=np.uint8)
            ok = tc_lib.try_global_sync_c(
                arr.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)), pp,
                sync_out.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))
            )
            if ok:
                next_pid = self.intern_per(sync_out)
                info = (True, next_pid)
            else:
                info = (False, -1)
            self.sync_info[pid] = info
        return info


def row1_exact_fast(b, w, scratch, cache=None):
    res = compute_tail_col0(b, w)
    if res is None:
        return None
    cur_pre, col_per, tail_mu, tail_lam, T0, d = res
    if cache is None:
        cache = TailCache(scratch)

    cur_pid = cache.intern_per(col_per)
    cur_rot = 0
    max_col_per = len(cache.per_arrays[cur_pid])
    m0_c = ctypes.c_int()
    m1_c = ctypes.c_int()
    rot_next_c = ctypes.c_int()

    for t in range(T0 - 1, 0, -1):
        cur_per = cache.per_arrays[cur_pid]
        pp = len(cur_per)
        if len(cur_pre) == 0:
            cur_pre = cur_per[cur_rot : cur_rot + 1].copy()
            cur_rot = (cur_rot + 1) % pp
        lp = len(cur_pre)
        scratch.ensure_pre(lp)
        dt = d(t)
        s = tc_lib.prefix_pass_c(
            cur_pre.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            lp, ctypes.c_uint8(dt),
            scratch.out_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))
        )

        is_sync, next_pid = cache.get_sync(cur_pid)
        if is_sync:
            next_per = cache.per_arrays[next_pid]
            q = len(next_per)
            scratch.ensure_tail(pp)
            ok = tc_lib.follow_to_sync_c(
                s, cur_rot,
                cur_per.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)), pp,
                next_per.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)), q,
                scratch.tail_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
                ctypes.byref(m0_c), ctypes.byref(rot_next_c)
            )
            assert ok == 1
            m0 = m0_c.value
            new_pid = next_pid
            new_rot = rot_next_c.value
            if m0 >= 2:
                cur_pre = np.concatenate((scratch.out_buf[:lp + 1], scratch.tail_buf[2 : m0 + 1]))
            elif m0 == 1:
                cur_pre = scratch.out_buf[:lp + 1].copy()
            else:
                cur_pre = scratch.out_buf[:lp].copy()
        else:
            ckey = (cur_pid, cur_rot, s)
            cached = cache.nonsync_cache.get(ckey)
            if cached is None:
                # Build shifted view of cur_per starting at cur_rot
                shifted = np.roll(cur_per, -cur_rot) if cur_rot != 0 else cur_per
                scratch.ensure_tail(pp)
                st = scratch.next_stamp()
                tc_lib.tail_cycle_c(
                    s, shifted.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)), pp,
                    scratch.tail_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
                    scratch.seen_k.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                    scratch.seen_stamp.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                    ctypes.c_uint32(st),
                    scratch.kmp_pi.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                    ctypes.byref(m0_c), ctypes.byref(m1_c)
                )
                m0 = m0_c.value
                m1 = m1_c.value
                new_pid = cache.intern_per(scratch.tail_buf[m0:m1])
                extra = scratch.tail_buf[2:m0].copy() if m0 > 2 else None
                cached = (m0, extra, new_pid)
                if len(cache.nonsync_cache) > 512:
                    cache.nonsync_cache.clear()
                cache.nonsync_cache[ckey] = cached
            m0, extra, new_pid = cached
            new_rot = 0
            if m0 >= 2:
                if extra is not None and len(extra) > 0:
                    cur_pre = np.concatenate((scratch.out_buf[:lp + 1], extra))
                else:
                    cur_pre = scratch.out_buf[:lp + 1].copy()
            elif m0 == 1:
                cur_pre = scratch.out_buf[:lp].copy()
            else:
                cur_pre = scratch.out_buf[:lp - 1].copy()

        cur_pid = new_pid
        cur_rot = new_rot
        new_pp = len(cache.per_arrays[cur_pid])
        if new_pp > max_col_per:
            max_col_per = new_pp

    # Final canonical left-trim on row 1 (c_1)
    cur_per = cache.per_arrays[cur_pid]
    pp = len(cur_per)
    lp = len(cur_pre)
    while lp > 0 and cur_pre[lp - 1] == cur_per[(cur_rot - 1) % pp]:
        lp -= 1
        cur_rot = (cur_rot - 1) % pp
    cnt010 = int(tc_lib.has010_cyclic_c(
        cur_per.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)), pp
    ))
    return {
        "T0": T0,
        "tail_mu": tail_mu,
        "tail_lam": tail_lam,
        "row1_preperiod": lp,
        "row1_period": pp,
        "row1_010_per_period": cnt010,
        "3A": bool(cnt010 > 0),
        "max_col_period": max_col_per,
        "unique_base_pers": len(cache.per_arrays),
    }


def validate_against_tails_log():
    scratch = CascadeScratch()
    lines = [l.strip() for l in open("tails.log") if l.strip().startswith("{")]
    print(f"Validating against all {len(lines)} lines in tails.log...")
    for line in lines:
        ref = json.loads(line)
        t0 = time.time()
        res = row1_exact_fast(ref["b"], tuple(ref["tail_word"]), scratch)
        dt = round(time.time() - t0, 3)
        for k in ["T0", "tail_mu", "tail_lam", "row1_preperiod", "row1_period", "row1_010_per_period", "3A", "max_col_period"]:
            assert res[k] == ref[k], f"Mismatch on b={ref['b']} w={ref['tail_word']} {k}: got {res[k]} vs {ref[k]}"
        if ref["L"] == 14:
            print(f"  L=14 b={ref['b']} match in {dt}s (was {ref['sec']}s in Python): base_pers={res['unique_base_pers']}")
    print("ALL 61 records in tails.log matched 100%!")


def main():
    mode = sys.argv[1]
    if mode == "validate":
        validate_against_tails_log()
        return

    Lmin = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    Lmax = int(sys.argv[3]) if len(sys.argv) > 3 else 18
    out_json = sys.argv[4] if len(sys.argv) > 4 else "tails_fast_results.json"
    log_path = sys.argv[5] if len(sys.argv) > 5 else "tails_fast.log"
    all_rots = (sys.argv[6] == "all_rots") if len(sys.argv) > 6 else True

    blacks = [i for i, c in enumerate(U) if c == '1' and i >= 146]
    bsel = [blacks[0], blacks[1], blacks[2]] + [min(blacks, key=lambda x: abs(x - y)) for y in (300, 1000, 3000)]

    tails = []
    for L in range(Lmin, Lmax + 1):
        for nk in necklaces_by_L(L):
            if all_rots:
                tails += sorted({nk[i:] + nk[:i] for i in range(len(nk))})
            else:
                tails.append(nk)

    log = open(log_path, "w", encoding="utf-8")
    def say(s):
        print(s, flush=True)
        log.write(s + "\n")
        log.flush()

    say(f"=== fast tails L={Lmin}..{Lmax} all_rots={all_rots} tail_words={len(tails)} bsel={bsel}")
    scratch = CascadeScratch()
    results = []
    t_start = time.time()
    for w in tails:
        cache = TailCache(scratch)
        for b in bsel:
            t0 = time.time()
            res = row1_exact_fast(b, w, scratch, cache=cache)
            rec = {"b": b, "tail_word": list(w), "L": sum(w)}
            if res is None:
                rec["status"] = "CAP_EXCEEDED"
            else:
                rec["status"] = "DECIDED"
                rec.update(res)
            rec["sec"] = round(time.time() - t0, 3)
            results.append(rec)
            say(json.dumps(rec))
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=1)
    say(f"=== done total={len(results)} wall={round(time.time() - t_start, 2)}s")


if __name__ == "__main__":
    main()
