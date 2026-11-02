import csv
from pathlib import Path

OUTLINES = Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\parallel_modal_verification_20261028_v1\outlines")


def step_aligned_list(acc, l1, l0):
    out = []
    cur = acc
    for b1, b0 in zip(l1, l0):
        cur = cur ^ (b1 or b0)
        out.append(cur)
    return out, cur


def step_pair(delta2, top_bit, state):
    p, trans0, per0, trans1, per1 = state
    c0 = (delta2 % 2 == 0)
    c1 = True if (delta2 % 2 == 1) else (not top_bit)
    trans_mid, acc_start = step_aligned_list(c1, trans1[1:], trans0)
    trans2 = [c0, c1] + trans_mid
    raw_per2, acc_end = step_aligned_list(acc_start, per1, per0)
    if acc_end == acc_start:
        return (p, trans1, per1, trans2, raw_per2)
    else:
        return (2 * p, trans1, per1 + per1, trans2, raw_per2 + [not x for x in raw_per2])


def eval_pair_col1(delta1, state, d):
    p, _, _, trans1, per1 = state
    if d < delta1:
        return trans1[d]
    return per1[(d - delta1) % p]


def flip_pair_col1(b, state):
    if not b:
        return state
    p, trans0, per0, trans1, per1 = state
    return (p, trans0, per0, [trans1[0]] + [not x for x in trans1[1:]], [not x for x in per1])


def init_cols12():
    return (2, [False], [True, False], [True, False], [True, False])


def init_d7_pair(b3):
    s = init_cols12()
    s = step_pair(3, False, s)
    s = step_pair(4, False, s)
    s = step_pair(5, False, s)
    s = step_pair(6, b3, s)
    s = step_pair(7, False, s)
    return s


def init_d9_pair(b3, b4):
    s = init_d7_pair(b3)
    s = step_pair(8, b4, s)
    s = step_pair(9, False, s)
    return s


def init_d11_pair(b3, b4, b5):
    s = init_d9_pair(b3, b4)
    s = step_pair(10, b5, s)
    s = step_pair(11, False, s)
    return s


def advance_odd(D, s, M, r, st):
    pair, prev_bit = st
    delta_even = D + 1 + 2 * s
    d_base = 2 * r + D + s
    s_even_false = step_pair(delta_even, False, pair)
    if delta_even <= d_base and (2 * M) % s_even_false[0] == 0:
        b_next = not eval_pair_col1(delta_even, s_even_false, d_base)
        if not (prev_bit and b_next):
            s_even_true = flip_pair_col1(b_next, s_even_false)
            s_next = step_pair(D + 2 + 2 * s, False, s_even_true)
            return (s_next, b_next)
    return None


def check_terminal_odd(D, s, M, r, reason, st):
    pair, prev_bit = st
    d_base = 2 * r + D + s
    if reason == "eliminated_odd_probe":
        delta_odd = D + 2 * s
        return (
            delta_odd <= d_base
            and (2 * M) % pair[0] == 0
            and (eval_pair_col1(delta_odd, pair, d_base) is False)
        )
    elif reason == "eliminated_GM_collision":
        delta_even = D + 1 + 2 * s
        s_even_false = step_pair(delta_even, False, pair)
        b_next = not eval_pair_col1(delta_even, s_even_false, d_base)
        return (
            delta_even <= d_base
            and (2 * M) % s_even_false[0] == 0
            and prev_bit
            and b_next
        )
    return False


def advance_even(D, s, M, r, st):
    pair, prev_bit = st
    delta_even = D + 2 * s
    d_base = 2 * r + D + s
    s_even_false = step_pair(delta_even, False, pair)
    if delta_even <= d_base and (2 * M) % s_even_false[0] == 0:
        b_next = not eval_pair_col1(delta_even, s_even_false, d_base)
        if not (prev_bit and b_next):
            s_even_true = flip_pair_col1(b_next, s_even_false)
            s_next = step_pair(D + 1 + 2 * s, False, s_even_true)
            return (s_next, b_next)
    return None


def check_terminal_even(D, s, M, r, reason, st):
    pair, prev_bit = st
    d_base = 2 * r + D + s
    delta_even = D + 2 * s
    delta_odd = D + 1 + 2 * s
    s_even_false = step_pair(delta_even, False, pair)
    b_next = not eval_pair_col1(delta_even, s_even_false, d_base)
    if reason == "eliminated_odd_probe":
        s_odd = step_pair(delta_odd, False, flip_pair_col1(b_next, s_even_false))
        return (
            delta_even <= d_base
            and delta_odd <= d_base
            and (2 * M) % s_even_false[0] == 0
            and (2 * M) % s_odd[0] == 0
            and (eval_pair_col1(delta_odd, s_odd, d_base) is False)
        )
    elif reason == "eliminated_GM_collision":
        return (
            delta_even <= d_base
            and (2 * M) % s_even_false[0] == 0
            and prev_bit
            and b_next
        )
    return False


def check_leaf_sem_lift(D, init_st, s, M, r, reason):
    def plain(r_val):
        st = init_st
        for k in range(s):
            st = advance_odd(D, k, M, r_val, st) if (D % 2 == 1) else advance_even(D, k, M, r_val, st)
            if st is None:
                return False
        return check_terminal_odd(D, s, M, r_val, reason, st) if (D % 2 == 1) else check_terminal_even(D, s, M, r_val, reason, st)

    if plain(r):
        return True, "plain"
    if r < 2 and plain(r + M):
        return True, "lifted(r<2)"
    return False, "FAILED"


for D, k_init in [(9, 4), (10, 4), (11, 5)]:
    csv_path = OUTLINES / f"delta{D}_bfs_rows.csv"
    rows = list(csv.DictReader(csv_path.open("r", encoding="utf-8")))
    leaves = [r for r in rows if r["status"] != "survives"]

    init_cache = {}
    ok_plain = 0
    ok_lifted = 0
    failures = []
    for row in leaves:
        key = row["u_prefix"][:k_init]
        bits = [c == "1" for c in key]
        if key not in init_cache:
            if D in (9, 10):
                b3, b4 = bits[2], bits[3]
                init_cache[key] = (init_d9_pair(b3, b4), b4)
            else:
                b3, b4, b5 = bits[2], bits[3], bits[4]
                init_cache[key] = (init_d11_pair(b3, b4, b5), b5)
        s = int(row["stage"])
        M = int(row["n_modulus"])
        r = int(row["n_residue"])
        reason = row["status"]
        ok, mode = check_leaf_sem_lift(D, init_cache[key], s, M, r, reason)
        if mode == "plain":
            ok_plain += 1
        elif mode == "lifted(r<2)":
            ok_lifted += 1
        else:
            failures.append((key, s, M, r, reason))
    print(f"Delta={D}: total_leaves={len(leaves)}, ok_plain={ok_plain}, ok_lifted={ok_lifted}, failures={len(failures)}")
    if failures:
        print("  FAILURES:", failures[:10])
