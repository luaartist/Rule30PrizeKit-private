"""Deep investigation of Attractors 2, 3, 4 in Z_odd under Theta f:
- Attractor 2: (00111)^inf (period 5)
- Attractor 3: (0001)^inf (period 4)
- Attractor 4: (0000001)^inf <-> (0010011)^inf (period 7)
Test:
1. Unconstrained f up to s0 <= 14 (K1 <= 29) for Attractors 2 & 3 (using fast DFS with early pruning).
2. Unconstrained f up to s0 <= 12 (K1 <= 25) for Attractor 4: do ANY hits give non-(1000)^inf tails for f?
3. {3,5}-gap f (and no-00 f) up to s0 <= 40 for ALL 14 cycles!
4. Also: test whether for Attractor 2 (00111)^inf or Attractor 3 (0001)^inf, ANY finite prefix L[1..K1-1]
   can keep zrow(L, 2s, 1) == 1 for long stretches, OR whether there is a backward/transducer obstruction!
"""
from __future__ import annotations
import json
from pathlib import Path
from test_zodd_tails import recon_from_f_and_check_tail

OUT = Path(__file__).parent


def dfs_unconstrained(cyc: str, max_s0: int, check_len: int = 120):
    """Test all prefixes f[0..s0-1] up to max_s0, pruning? Wait: we only know Theta f hits cyc AT s0,
    not before s0! So we iterate bitboard incrementally over prefixes of length max_s0,
    and at EACH depth s0 <= max_s0 we test whether matching cyc from K1=2*s0+1 works!
    Because the prefix computation is shared in a tree of depth max_s0, this does 2^{max_s0+1}
    total bitboard steps instead of max_s0 * 2^{max_s0}!"""
    p = len(cyc)
    tgt = [int(c) for c in cyc]
    hits = []

    def check_tail_from_state(Dm2, Dm1, n_init, f_pre, phase):
        f = list(f_pre)
        cur_Dm2, cur_Dm1 = Dm2, Dm1
        for n in range(n_init + 1, n_init + 1 + check_len):
            t_idx = n - 1
            mask = ((1 << (n + 1)) - 1) & ~1
            Y = ((cur_Dm1 << 1) | (cur_Dm2 << 2)) & (mask & ~3)
            tval = tgt[(phase + n) % p]
            if t_idx % 2 == 0:
                Z = (1 << 1) ^ Y
                Dn = Z
                sh = 1
                while sh <= n:
                    Dn ^= (Dn << sh)
                    sh <<= 1
                Dn &= mask
                if ((Dn >> n) & 1) != tval:
                    return None
                cur_Dm2, cur_Dm1 = cur_Dm1, Dn
            else:
                Dn0 = Y
                sh = 1
                while sh <= n:
                    Dn0 ^= (Dn0 << sh)
                    sh <<= 1
                Dn0 &= mask
                abit = ((Dn0 >> n) & 1) ^ tval
                f.append(abit)
                Dn = Dn0 if abit == 0 else (Dn0 ^ mask)
                cur_Dm2, cur_Dm1 = cur_Dm1, Dn
        return f

    def step_ab(Dm2, Dm1, n, abit):
        mask = ((1 << (n + 1)) - 1) & ~1
        Y = ((Dm1 << 1) | (Dm2 << 2)) & (mask & ~3)
        Z = (abit << 1) ^ Y
        Dn = Z
        sh = 1
        while sh <= n:
            Dn ^= (Dn << sh)
            sh <<= 1
        return Dn & mask

    # DFS over f[0..s0-1]
    def dfs(s0, Dm2, Dm1, f_pre):
        # Test matching cyc starting at K1 = 2*s0 + 1 (n_init = 2*s0)
        for phase in range(p):
            res = check_tail_from_state(Dm2, Dm1, 2 * s0, f_pre, phase)
            if res is not None:
                tail = res[s0:]
                # check if tail has period 4 = (1000)
                is_1000 = all(tail[i] == tail[i + 4] for i in range(20, len(tail) - 4)) and (
                    "".join(map(str, tail[20:24])) in ("1000", "0001", "0010", "0100")
                )
                hits.append({
                    "s0": s0, "phase": phase,
                    "f_prefix": "".join(map(str, f_pre)),
                    "f_tail_32": "".join(map(str, tail[:32])),
                    "is_1000_tail": is_1000,
                })
        if s0 == max_s0:
            return
        # Advance n = 2*s0 + 1 (abit = 1)
        n1 = 2 * s0 + 1
        D1 = step_ab(Dm2, Dm1, n1, 1)
        # Advance n = 2*s0 + 2 (abit = 0 or 1)
        n2 = 2 * s0 + 2
        for b in (0, 1):
            D2 = step_ab(Dm1, D1, n2, b)
            dfs(s0 + 1, D1, D2, f_pre + [b])

    dfs(0, 0, 0, [])
    return hits


def dfs_constrained(cyc: str, max_s0: int, mode: str, check_len: int = 120):
    """mode in {'no_00', 'gap35'}.
    For 'gap35', remember f = 1 - v where v has gaps in {3,5} (after some start, or everywhere).
    Wait: for gap35 EVERYWHERE (starting from a 0 in f = a 1 in v, or any prefix phase of 011/01111):
    Wait: in v, consecutive blacks have gap 3 or 5, meaning 0s in f are separated by 2 or 4 ones!
    Specifically, after f[s]=0, run of 1s must have length 2 or 4 (before next 0), i.e.,
    valid states of ones-run-since-last-0: {0, 1, 2, 3, 4}.
      state 0 (just saw 0): next must be 1 -> state 1
      state 1 (saw 01): next must be 1 -> state 2
      state 2 (saw 011): next can be 0 (-> state 0) or 1 (-> state 3)
      state 3 (saw 0111): next must be 1 -> state 4
      state 4 (saw 01111): next must be 0 (-> state 0).
    Wait: what if f has an arbitrary prefix BEFORE gap-law kicks in?
    Here let's test BOTH:
    - 'gap35_from_0': prefix obeys {3,5} gap-law from s=0 (starting from any of the 5 states)
    - 'no_00': f never has two consecutive 0s (and let's also check no 11111!).
    """
    p = len(cyc)
    tgt = [int(c) for c in cyc]
    hits = []

    def step_ab(Dm2, Dm1, n, abit):
        mask = ((1 << (n + 1)) - 1) & ~1
        Y = ((Dm1 << 1) | (Dm2 << 2)) & (mask & ~3)
        Z = (abit << 1) ^ Y
        Dn = Z
        sh = 1
        while sh <= n:
            Dn ^= (Dn << sh)
            sh <<= 1
        return Dn & mask

    def valid_next(state, b):
        if mode == "no_00":
            # state = prev bit (None, 0, 1)
            if state == 0 and b == 0:
                return None
            return b
        elif mode == "gap35":
            # state in (0,1,2,3,4) = consecutive 1s since last 0
            if state in (0, 1, 3):
                return state + 1 if b == 1 else None
            elif state == 2:
                return 0 if b == 0 else 3
            elif state == 4:
                return 0 if b == 0 else None
        raise ValueError(mode)

    def check_tail(Dm2, Dm1, n_init, f_pre, state, phase):
        f = list(f_pre)
        cur_Dm2, cur_Dm1 = Dm2, Dm1
        st = state
        for n in range(n_init + 1, n_init + 1 + check_len):
            t_idx = n - 1
            mask = ((1 << (n + 1)) - 1) & ~1
            Y = ((cur_Dm1 << 1) | (cur_Dm2 << 2)) & (mask & ~3)
            tval = tgt[(phase + n) % p]
            if t_idx % 2 == 0:
                Z = (1 << 1) ^ Y
                Dn = Z
                sh = 1
                while sh <= n:
                    Dn ^= (Dn << sh)
                    sh <<= 1
                Dn &= mask
                if ((Dn >> n) & 1) != tval:
                    return None
                cur_Dm2, cur_Dm1 = cur_Dm1, Dn
            else:
                Dn0 = Y
                sh = 1
                while sh <= n:
                    Dn0 ^= (Dn0 << sh)
                    sh <<= 1
                Dn0 &= mask
                abit = ((Dn0 >> n) & 1) ^ tval
                st = valid_next(st, abit)
                if st is None:
                    return None
                f.append(abit)
                Dn = Dn0 if abit == 0 else (Dn0 ^ mask)
                cur_Dm2, cur_Dm1 = cur_Dm1, Dn
        return f

    def dfs(s0, Dm2, Dm1, f_pre, state):
        for phase in range(p):
            res = check_tail(Dm2, Dm1, 2 * s0, f_pre, state, phase)
            if res is not None:
                hits.append({
                    "s0": s0, "phase": phase,
                    "f_prefix": "".join(map(str, f_pre)),
                    "f_tail_32": "".join(map(str, res[s0:s0+32])),
                })
        if s0 == max_s0:
            return
        n1 = 2 * s0 + 1
        D1 = step_ab(Dm2, Dm1, n1, 1)
        n2 = 2 * s0 + 2
        for b in (0, 1):
            nst = valid_next(state, b)
            if nst is not None:
                D2 = step_ab(Dm1, D1, n2, b)
                dfs(s0 + 1, D1, D2, f_pre + [b], nst)

    init_states = [None] if mode == "no_00" else [0, 1, 2, 3, 4]
    for ist in init_states:
        dfs(0, 0, 0, [], ist)
    return hits


def analyze_zrow_on_cycles():
    """Directly simulate zrow(P ++ C^inf) on finite prefixes P of length K1-1 for C in {00111, 0001}
    Wait: instead of guessing f, check what happens to L = P ++ C^inf under zrow!
    Wait: for fixed K1 and P, zrow(P ++ C^inf, t, 1) at t = 0..2*(K1//2) tests InX!
    Even better: check for C = 00111 (5 phases), what zrow(C^inf shifted, t, 1) does!
    Wait: if P=empty (K1=1), what does zrow(C^inf, 2s, 1) do? We know s0=0 failed!
    What if we check the EXACT reason 00111 and 0001 fail in Recon?
    Let's print the depth at which every prefix fails for C=00111 and C=0001!
    """
    pass


def main():
    print("=== 1. Unconstrained DFS up to s0 <= 14 for Attractors 2 & 3 & 1 ===")
    for cyc in ["0", "1", "001", "000101", "00111", "00001", "00101", "0001", "0011", "00010001010011"]:
        h = dfs_unconstrained(cyc, 14, check_len=100)
        print(f"Unconstrained {cyc} (s0<=14): {len(h)} hits")
        for item in h[:5]:
            print(" ", item)

    print("\n=== 2. Unconstrained DFS up to s0 <= 12 for Attractor 4 ===")
    for cyc in ["0000001", "0001001", "0010011", "0011111"]:
        h = dfs_unconstrained(cyc, 12, check_len=100)
        non_1000 = [x for x in h if not x["is_1000_tail"]]
        print(f"Unconstrained {cyc} (s0<=12): {len(h)} hits, non-(1000)^inf hits: {len(non_1000)}")
        if non_1000:
            print("  NON-1000:", non_1000[:5])

    print("\n=== 3. No-00 DFS up to s0 <= 22 for ALL 14 cycles ===")
    all_cycles = [
        "0", "1", "001", "0001", "0011", "00001", "00101", "00111",
        "000101", "0000001", "0001001", "0010011", "0011111", "00010001010011"
    ]
    no00_res = {}
    for cyc in all_cycles:
        h = dfs_constrained(cyc, 22, "no_00", check_len=100)
        no00_res[cyc] = len(h)
        print(f"no_00 {cyc} (s0<=22): {len(h)} hits")

    print("\n=== 4. Gap-{3,5} DFS up to s0 <= 50 for ALL 14 cycles ===")
    gap35_res = {}
    for cyc in all_cycles:
        h = dfs_constrained(cyc, 50, "gap35", check_len=120)
        gap35_res[cyc] = len(h)
        print(f"gap35 {cyc} (s0<=50): {len(h)} hits")

    (OUT / "cycles_deep_results.json").write_text(json.dumps({
        "no00_s0_le_22": no00_res,
        "gap35_s0_le_50": gap35_res,
    }, indent=1))


if __name__ == "__main__":
    main()
