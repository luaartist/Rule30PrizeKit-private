"""Check:
1. Exact SFT order and finite-radius forcing theorem for Z_all, Z_ge1, Z_odd, Z_even.
2. Diverse-beam / random-prefix search for {3,5}-gap v avoiding row-1 010.
3. Check InX compatibility of 00111, 0001, 0011, 00001, 00101, 0011111, etc. for larger K0 via backtracking on L[1..K0-1].
"""
import json, random, time
from itertools import product
from pathlib import Path
from sofic import Fout, trim, minimize, relabel, factor_dfa, min_dfa, count_words
from variants import R, pre, A

OUT = Path(__file__).parent

def check_sft_and_radius(S_rows, name, max_word_len=14):
    """Find minimal word length L0 such that Z_S is an SFT of memory L0-1,
    and minimal radius R0 such that F^m(w) 010-free for m in S_rows on a window of length L0+2*R0
    forces the center L0-subword to lie in L_{L0}(Z_S)."""
    G = R(S_rows)
    D, st = factor_dfa(G)
    # Count words of length 1..20
    cnts = count_words(G, 20)[1:]
    # Find saturation length where cnts[L] == cnts[L-1] (if entropy 0)
    sat_L = None
    for L in range(1, len(cnts)):
        if cnts[L] == cnts[L - 1]:
            sat_L = L  # 1-indexed: length L has same count as length L+1
            break
    # Extract all words of length L0 = sat_L + 1 in G
    def words_of_len(L):
        res = set()
        for s in G:
            # BFS/DFS of length L
            cur = [(s, "")]
            for _ in range(L):
                nxt = []
                for u, w in cur:
                    for lbl, v in G[u].items():
                        nxt.append((v, w + str(lbl)))
                cur = nxt
            for _, w in cur:
                res.add(w)
        return res

    L0 = (sat_L + 1) if sat_L is not None else 12
    allowed_L0 = words_of_len(L0)
    allowed_L0m1 = words_of_len(L0 - 1)
    # Verify SFT of order L0-1: every word of length L0+1 whose two L0-subwords are in allowed_L0 is in G?
    # Better: check if |allowed_L0| == |allowed_{L0-1}| and right/left extensions are unique!
    allowed_L0p1 = words_of_len(L0 + 1)
    is_unique_ext = (len(allowed_L0) == len(allowed_L0m1) == len(allowed_L0p1))

    # Find minimal R0 such that any word w of length L0 + 2*R0 whose F^m(w) avoids 010 for all m in S_rows
    # must have w[R0 : R0 + L0] in allowed_L0.
    max_m = max(S_rows)
    # Wait: F^m reduces length by 2*m! So R0 must be >= max_m + 1 to even test one 3-bit 010 in F^{max_m}!
    # Actually we can represent the constraint via DFA/backtracking on w of length L0 + 2*R0,
    # OR even better: use preimage without trim_left? No, backward automaton!
    # Wait: let's test R0 directly using backward graph!
    # Better yet: build the deterministic graph for {w : F^m(w) avoids 010 for m in S_rows}
    # by keeping states of length 2*max_m + 2? Actually for R0 up to 25, can we check via DP/BFS?
    # Let's check for small R0 by building preimage WITHOUT trimming left-infinite paths?
    # Wait: we want ALL finite words w of length L0 + 2*R0 such that for each m in S_rows,
    # F^m(w) (which has length L0 + 2*(R0 - m)) contains NO 010!
    # Wait: that is JUST: w is accepted by the UNTRIMMED finite-word intersection automaton!
    # Let's build the exact finite-word automaton accepting {w : ∀ m in S_rows, F^m(w) has no 010}
    # Wait: on a finite word w[0..N-1], F^m(w) is defined on [m .. N-1-m], and 010 is checked on [m .. N-3-m].
    # That is a sliding window check! Actually, let's build the finite-word right-resolving graph
    # BEFORE trimming!Wait: in variants.py, `pre` does `trim(H)` at each step!
    # If we DON'T `trim`, `H_S` accepts bi-infinite OR one-sided OR finite? Wait: `pre` starts from `g in G`,
    # and if `G` was not trimmed, wait: for finite words, `010` at row `m` only constrains positions >= 2*m + 2!
    # So we can check directly for R0 = max_m + 1 .. 30 using a backward/forward DP or SAT-like search?
    # Wait: 2^{L0 + 2*R0} is too big for R0=20; instead, track valid states of the untrimmed product!
    # Actually let's check via the trimmed/untrimmed graph:
    # A word w of length L0 + 2*R0 is locally valid for S_rows iff there exists an infinite word? NO, finite!
    # Wait: for each m in S_rows, F^m(w) avoiding 010 on [m .. N-1-m] is equivalent to:
    # w starts at ANY state of the untrimmed graph of F^{-m}(A) (all (a,b) pairs at each level!),
    # reads w, and doesn't fall off!
    # Even simpler: at each step c in {0,1} added to the right of w, we just update the m-th row's last bits!
    # Notice: as you append bit w[i] on the right, you immediately compute:
    # row_1[i-1], row_2[i-2], ..., row_{max_m}[i-max_m]!!
    # So the exact Markov state at index i is JUST the diagonal (w[i-1], w[i], row_1[i-1], row_1[i-2], ..., row_{max_m}[...]) — NO!
    # Wait: row_{m}[j] only needs row_{m-1}[j-1], row_{m-1}[j], row_{m-1}[j+1].
    # At step i (just read w[i]), we know w[i] = row_0[i].
    # For m = 1..max_m, to compute row_m[i-m], we need row_{m-1}[i-m-1], row_{m-1}[i-m], row_{m-1}[i-m+1], which are ALREADY computed at steps i-2, i-1, i!
    # Wait: the state needed to check 010 on row_m (for m in S_rows) is JUST the last 2 bits of row_m (when valid) plus the last 2 bits of each row 0..max_m-1 — that's 2*(max_m + 1) bits!
    # For max_m = 15 (Z_odd), 2*(15+1) = 32 bits (too large for full enumeration), whereas for max_m = 5 (Z_all), 2*6 = 12 bits = 4096 states!
    return {
        "name": name,
        "S_rows": S_rows,
        "rr_states": len(G),
        "sat_L": sat_L,
        "L0": L0,
        "num_words_L0": len(allowed_L0),
        "unique_ext_at_L0": is_unique_ext,
        "words_len_1_20": cnts,
    }

def check_radius_Z_all():
    """For Z_all (S=[0,1,2,3,4,5]), exact state is last 2 bits of rows 0..5 -> <= 4096 states!
    Check minimal R0 such that valid words of length L0+2*R0 force center L0-word into Z_all."""
    G = R([0, 1, 2, 3, 4, 5])
    # Extract L_5(Z_all)
    allowed5 = set()
    for s in G:
        cur = [(s, "")]
        for _ in range(5):
            cur = [(v, w + str(l)) for u, w in cur for l, v in G[u].items()]
        for _, w in cur:
            allowed5.add(w)
    # Wait: test finite words of length 5 + 2*R0 by DFS? No, 4096-state NFA/BFS!
    # Actually let's compute the reachable set of (last2_row0..5, center_word) using BFS!
    # Wait: at i = 0,1: only row 0 has 2 bits. At i = 2: row 1 gets bit 1. ... At i = 2*R0 + 4: all rows 0..5 have been checked!
    # Let's represent state at step i (after reading w[0..i]) as tuple of tuples:
    # row[m] = last 2 bits of row m (for m=0..min(5, i//2)), plus row 0..5 lengths!
    # Even simpler: at step i, we need last 2 bits of row m that have been computed so far:
    # After reading w[0..i], we have row_0[0..i], row_1[1..i-1], ..., row_m[m..i-m] (valid for i >= 2m)!
    # We check 010 on row_m as soon as i - m >= m + 2, i.e., i >= 2m + 2!
    # Specifically, for each m in 0..5, once i >= 2m, row_m[i-m] is computed from row_{m-1}[i-m-1, i-m, i-m+1]!
    # So we store (last 3 bits of each row m for m=0..5, or last 2 bits + newly computed bit)!
    # Let's just store the anti-diagonal / last 2 bits of each row 0..5!
    # Wait: to compute row_m[i-m] at step i, we need row_{m-1}[i-m-1], row_{m-1}[i-m], row_{m-1}[i-m+1].
    # At step i-1, we had row_{m-1}[i-m-1] and row_{m-1}[i-m] (the last 2 bits of row_{m-1}!).
    # At step i, we FIRST compute new row_{m-1}[i-m+1], THEN compute row_m[i-m] BEFORE overwriting row_{m-1}'s 2-bit buffer!
    # THAT MEANS: ONLY 2 BITS PER ROW (12 bits total!) are needed!
    results = []
    for R0 in range(6, 15):
        N = 5 + 2 * R0
        # BFS over i = 0 .. N-1, tracking set of (state_12bits_or_init, center5_word)
        # Wait: for i < 2*m, row_m has < 2 bits, so represent row_m as tuple of up to 2 bits!
        init_rows = ((), (), (), (), (), ())
        states = {(init_rows, "")}
        for i in range(N):
            nxt_states = set()
            for rows, cw in states:
                for b in (0, 1):
                    # update rows 0..5 sequentially
                    new_rows = [None] * 6
                    ok = True
                    # row 0: append b
                    r0 = rows[0] + (b,)
                    if len(r0) >= 3 and r0[-3:] == (0, 1, 0):
                        ok = False
                    new_rows[0] = r0[-2:]
                    prev_full = r0  # has up to 3 bits: (r0[i-2], r0[i-1], r0[i])
                    for m in range(1, 6):
                        if ok and len(prev_full) == 3:
                            val = Fout(prev_full[0], prev_full[1], prev_full[2])
                            rm = rows[m] + (val,)
                            if len(rm) >= 3 and rm[-3:] == (0, 1, 0):
                                ok = False
                                break
                            new_rows[m] = rm[-2:]
                            prev_full = rm
                        else:
                            new_rows[m] = rows[m]
                            prev_full = ()
                    if ok:
                        ncw = cw + (str(b) if R0 <= i < R0 + 5 else "")
                        nxt_states.add((tuple(new_rows), ncw))
            states = nxt_states
        center_words = {cw for _, cw in states}
        bad_centers = sorted(center_words - allowed5)
        results.append({"R0": R0, "N": N, "num_center_words": len(center_words), "bad_centers": bad_centers})
        if not bad_centers:
            break
    return {"allowed5": sorted(allowed5), "R0_scan": results}

def diverse_beam_search_gap(Kstart=200, beam_width=2000, max_steps=200, seed=42):
    """Beam search keeping a stratified/random sample across depths & gap patterns, not just max_n."""
    rng = random.Random(seed)
    # Start with v[0]=1
    Dm2, Dm1 = 0, 1 << 1
    Dn = step_diag(Dm1, Dm2, 2, 0)
    beam = [(Dn, Dm1, 2, 0, (Dn >> 1) & 1)]
    best_depth = 1
    for s in range(max_steps):
        nxt = []
        for Dm1, Dm2, n, a2, a1 in beam:
            for g in (3, 5):
                vb = [0] * (g - 1) + [1]
                cDm1, cDm2, cn, ca2, ca1 = Dm1, Dm2, n, a2, a1
                ok = True
                for val in vb:
                    for ab in (1, 1 - val):
                        cn += 1
                        cDn = step_diag(cDm1, cDm2, cn, ab)
                        cb = (cDn >> (cn - 1)) & 1
                        if cn - 4 >= Kstart and (ca2, ca1, cb) == (0, 1, 0):
                            ok = False
                            break
                        ca2, ca1 = ca1, cb
                        cDm2, cDm1 = cDm1, cDn
                    if not ok:
                        break
                if ok:
                    best_depth = max(best_depth, cn - 1)
                    nxt.append((cDm1, cDm2, cn, ca2, ca1))
        if not nxt:
            return {"Kstart": Kstart, "died_at_step": s, "best_depth": best_depth}
        if len(nxt) > beam_width:
            # Keep mix: top 500 deepest, bottom 500 shallowest, and 1000 random
            nxt.sort(key=lambda x: x[2])
            half = beam_width // 4
            sel = nxt[:half] + nxt[-half:] + rng.sample(nxt[half:-half], beam_width - 2 * half)
            beam = sel
        else:
            beam = nxt
    return {"Kstart": Kstart, "survived": True, "best_depth": best_depth, "alive": len(beam)}

def pxor(x, nb):
    s = 1
    while s < nb:
        x ^= (x << s)
        s <<= 1
    return x & ((1 << nb) - 1)

def step_diag(Dm1, Dm2, n, abit):
    X = ((Dm1 >> 1) | Dm2) & ((1 << (n - 1)) - 1)
    P = pxor(X, n - 1)
    full = (1 << (n + 1)) - 1
    Dn = P << 2
    if abit:
        Dn ^= full & ~1
    return Dn & full & ~1

if __name__ == "__main__":
    t0 = time.time()
    print("=== SFT check ===")
    sft_res = []
    for name, S_rows in [
        ("Z_all", [0, 1, 2, 3, 4, 5]),
        ("Z_ge1", [1, 2, 3, 4, 5]),
        ("Z_odd", [1, 3, 5, 7, 9, 11, 13, 15]),
        ("Z_even", [0, 2, 4, 6, 8, 10, 12, 14]),
    ]:
        r = check_sft_and_radius(S_rows, name)
        sft_res.append(r)
        print(name, {k: v for k, v in r.items() if k != "words_len_1_20"})

    print("=== Z_all exact R0 scan ===")
    rz = check_radius_Z_all()
    print(rz)

    print("=== Diverse beam search for gap-law v ===")
    beam_res = []
    for ks in (100, 150, 200, 300, 500):
        br = diverse_beam_search_gap(Kstart=ks, beam_width=2000, max_steps=200)
        beam_res.append(br)
        print(br)

    out = {"sft": sft_res, "Z_all_R0": rz, "diverse_beam": beam_res, "seconds": round(time.time() - t0, 2)}
    (OUT / "sft_and_beam.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
