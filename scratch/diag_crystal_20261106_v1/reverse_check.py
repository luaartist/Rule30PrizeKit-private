import sys
from pathlib import Path
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
P = Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\diag_crystal_20261106_v1")

rule = lambda a, b, c: a ^ (b | c)

# CORRECT: recon a k t = cell at depth k, time t, driven by a WHITE WALL at depth 0
# (left side) and column -1 sequence a.  So cells at depth k are x_t(-k) where the
# LEFT BOUNDARY x_t(0) = false for all t (white wall), and x_t(1) = a(t).
# the recurrence runs the rule LEFTWARD: cell (-k) at t+1 uses cells (-(k-1)), (-k), (-(k+1)).
def recon_left(a, K, T):
    """R[k][t] = cell at position -(k) at time t, given wall x(0)=0, col(-1)=a."""
    R = [[0] * (T + 2) for _ in range(K + 2)]
    # x_t(0) = 0 (white wall); x_t(1) = a(t)  -- but index convention: cell (1) is to the
    # RIGHT of the wall; cell (-1) is a(t); cell (-2) is recon k=2 etc.
    # We need x at positions -k for k = 1..K: recon a k t = x_t(-k)
    # Forward: x_{t+1}(0) = x_t(-1) xor (x_t(0) or x_t(1)) = a(t) xor (0 or wall1)
    for t in range(T + 1):
        R[0][t] = 0         # x_t(0) = 0    -- white wall at depth 0
        R[1][t] = a[t]      # x_t(-1) = a(t)
    # forward rule at the wall position 0: x_{t+1}(0) = x_t(-1) ^ (x_t(0) | x_t(1))
    # but x_t(0) is pinned to 0 by the wall, so x_{t+1}(0) = a(t) ^ x_t(1).  For a WHITE WALL
    # x_{t+1}(0) = 0 must hold: forces x_t(1) = a(t). So x_t(1) = a(t).
    # Now propagate leftward: x_{t+1}(-k) = x_t(-(k+1)) ^ (x_t(-k) | x_t(-(k-1)))
    for t in range(T + 1):
        for k in range(1, K + 1):
            if k == 1:
                # x_{t+1}(-1) = x_t(-2) ^ (x_t(-1) | x_t(0)) = R[2][t] ^ (R[1][t] | 0)
                pass
            pass
    # Since recon a (k+2) t = xor (recon a (k+1) (t+1)) (recon a (k+1) t || recon a k t)
    # with recon a 0 t = false (deeper left implies white?), read the docstring differently:
    # recon a k t is the cell at depth k, so k=0 is the WALL (false), k=1 is a(t)???
    # Docstring: "the sideways reconstruction from a column-1 sequence a and the white wall:
    #             recon a k t is the cell at depth k and time t."
    # But def says recon a 0 t = false, recon a 1 t = a t. So "column -1 sequence a" means
    # a is the values of cell (-1)? and recon a k t = cell (-1 + ... ) hmm.
    # Check with the rule: recon a (k+2) t = xor(recon a (k+1) (t+1)) (recon a (k+1) t || recon a k t)
    # Substituting k=0: recon a 2 t = xor (recon a 1 (t+1)) (recon a 1 t || recon a 0 t)
    #                         = xor (a(t+1)) (a(t) || false) = a(t+1) ^ a(t)
    # The FORWARD rule for cell (-2) at t+1:
    #   x_{t+1}(-2) = x_t(-3) ^ (x_t(-2) | x_t(-1))
    # If recon a k t = x_t(-k), then x_{t+1}(-2) = recon a 2 (t+1) = a(t+2) ^ a(t+1)
    # For this to match, we need a(t+2) ^ a(t+1) = x_t(-3) ^ (x_t(-2) | x_t(-1))
    # So a must be the LEFT-DRIVEN half: cell (-1) driven by a white wall at depth 0.
    return None

# Based on the docstring "column -1" actually means the sequence a IS x(-1) at all t,
# and recon produces cells LEFT of it: recon a k t = x_t(-1-k) for k >= 0? Let's test:
# recon a 0 t = false = x_t(?) -- so k=0 is deeper left: x_t(-1-0) = x_t(-1) = a(t) != false.
# Contradiction. Try recon a k t = x_t(-2+k)? no.
# READ THE ZEROW TERM: recon a 0 t = false. In the forward rule at cell (-1):
#   x_{t+1}(-1) = x_t(-2) ^ (x_t(-1) | x_t(0))
# If recon a k t = x_t(1-k) with k=0 -> x_t(1), k=1 -> x_t(0), k=2 -> x_t(-1)...
# then recon a 0 t = x_t(1) = false: that IS the white wall at position +1?? and
# recon a 1 t = x_t(0) = a(t): the driver itself.
# CHECK: recon a (k+2) t = xor(recon a (k+1) (t+1)) (recon a (k+1) t || recon a k t)
# k=0: recon a 2 t = xor(x_{t+1}(0)) (x_{t+1}(0)||x_t(1))??? hmm let's just check numerically
# against the ACTUAL rule-30 evolution. we'll define recon2 exactly as the Lean def:
def recon_def(a, K, T):
    R = [[0] * (T + 2) for _ in range(K + 1)]
    for t in range(T + 2):
        R[0][t] = 0
        R[1][t] = a[t] if t < len(a) else 0
    for k in range(K - 1):
        for t in range(T + 1):
            R[k + 2][t] = R[k + 1][t + 1] ^ (R[k + 1][t] | R[k][t])
    return R

# and compare recon_def a k t against actual forward rule 30 cells to find the coordinate is.
T = 120
W = T + 4
rows, cur = [], [0]*(2*W+1); cur[W] = 1
for _ in range(T+1):
    rows.append(list(cur))
    left = [0]+cur[:-1]; right = cur[1:]+[0]
    cur = [l ^ (1 if (c or r) else 0) for l, c, r in zip(left, cur, right)]

# the driven-left half: x_t(-k) for k = 1..30 driven by the CENTRE column c(t) = rows[t][W]
centre = [rows[t][W] for t in range(T+1)]
R = recon_def(centre, 30, 119)
# find the coordinate: R[k][t] equals rows[t][W - shift] for which shift?
for shift in range(1, 5):
    bad = sum(1 for k in range(1, 25) for t in range(100) if R[k][t] != rows[t][W - k + shift - 1])
    print(f"  shift {shift}: disagreements {bad}")
