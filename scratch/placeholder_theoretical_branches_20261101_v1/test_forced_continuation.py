"""
Clean, verified, non-duplicating forced-continuation checker for Rule 30 Branch A canonical slices.
Replaces unrestricted tail branching with deterministic bit-forcing from finite Golden Mean seeds.
"""

def reconLeft(a, d, r, memo=None):
    if memo is None:
        memo = {}
    key = (d, r)
    if key in memo:
        return memo[key]
    if d == 0:
        res = False
    elif d == 1:
        res = False if (r % 2 == 0) else bool(a(r // 2))
    else:
        p = reconLeft(a, d - 1, r + 1, memo)
        q = reconLeft(a, d - 1, r, memo)
        s = reconLeft(a, d - 2, r, memo)
        res = p ^ (q or s)
    memo[key] = res
    return res

def golden_mean_tuples(length):
    if length <= 0:
        return [()]
    tails = [()]
    for _ in range(length):
        nxt = []
        for t in tails:
            nxt.append(t + (False,))
            if not t or not t[-1]:
                nxt.append(t + (True,))
        tails = nxt
    return tails

def test_forced_continuation_slice(Delta, max_stages=25):
    # Canonical n = 2: b0=0, b1=0, b2=1, b3=0
    # M = 2*n + Delta = 4 + Delta
    M = 4 + Delta
    m0 = (M - 1) // 2
    free_bits = m0 - 4
    seeds = golden_mean_tuples(free_bits)
    
    # Parity alignment:
    # If M is even: j_force = 0 on d + r = (M + s) + (s + 0) = M + 2s = 2(m0 + s) + 2
    # If M is odd:  j_force = 1 on d + r = (M + s) + (s + 1) = M + 2s + 1 = 2(m0 + s) + 2
    j_force = 0 if (M % 2 == 0) else 1
    j_check = 1 - j_force
    
    elimination_stages = []
    
    for seed in seeds:
        # Carrier dictionary: fixed prefix + seed
        carrier_dict = {0: False, 1: False, 2: True, 3: False}
        for idx, bit in enumerate(seed):
            carrier_dict[4 + idx] = bit
            
        stage = 0
        eliminated = False
        
        while stage < max_stages:
            target_m = m0 + stage
            
            # Helper carrier with target_m zeroed out
            def zeroAt_carrier(idx):
                if idx == target_m:
                    return False
                return carrier_dict.get(idx, False)
            
            # Step 1: Force bit at target_m using probe j_force
            memo_force = {}
            val_at_zero = reconLeft(zeroAt_carrier, M + stage, stage + j_force, memo_force)
            forced_bit = not val_at_zero
            carrier_dict[target_m] = forced_bit
            
            # Step 2: Check Golden Mean constraint with previous bit
            prev_bit = carrier_dict.get(target_m - 1, False)
            if prev_bit and forced_bit:
                eliminated = True
                elimination_stages.append(stage)
                break
                
            # Step 3: Check consistency with probe j_check
            memo_check = {}
            def current_carrier(idx):
                return carrier_dict.get(idx, False)
            check_val = reconLeft(current_carrier, M + stage, stage + j_check, memo_check)
            if not check_val:
                eliminated = True
                elimination_stages.append(stage)
                break
                
            # Both checks passed; single forced bit accepted, advance stage by exactly 1
            stage += 1
            
        if not eliminated:
            print(f"Warning: Seed {seed} survived {max_stages} stages for Delta={Delta}!")
            return False, free_bits, len(seeds), None
            
    max_elim = max(elimination_stages) if elimination_stages else 0
    return True, free_bits, len(seeds), max_elim

def run_suite():
    print(f"{'Delta':<6} | {'Free Bits':<10} | {'GM Seeds':<10} | {'All Eliminated By Stage':<25}")
    print("-" * 60)
    for Delta in range(12, 28):
        success, free_bits, seed_count, max_elim = test_forced_continuation_slice(Delta)
        print(f"{Delta:<6} | {free_bits:<10} | {seed_count:<10} | {max_elim:<25}")

if __name__ == "__main__":
    run_suite()
