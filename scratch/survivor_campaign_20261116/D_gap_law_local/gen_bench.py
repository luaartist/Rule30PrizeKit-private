"""Generate BenchKernel.lean to test Lean 4 kernel speed for:
1) 293 steps of bit-packed drv
2) Checking 1727-state trap via (a) 10 Nat bitmasks, (b) compressed binary Trie
"""
from collections import deque

T_SIM = 400
row = 1
rows = [row]
for t in range(T_SIM):
    nxt = (row << 1) ^ (row | (row >> 1))
    nxt &= ~1
    if (t + 1) % 2 == 0:
        nxt |= 1
    row = nxt
    rows.append(row)

v = [(rows[2 * s + 1] >> 1) & 1 for s in range(T_SIM // 2)]

def actual_state(t, w=16):
    return (rows[t] >> 1) & ((1 << w) - 1)

def step(state, even, x, w=16):
    full = (1 if even else 0) | (state << 1) | (x << (w + 1))
    nxt = (full << 1) ^ (full | (full >> 1))
    return (nxt >> 1) & ((1 << w) - 1)

start = (actual_state(293), 293 % 2 == 0, 0)
seen = {start}
dq = deque([start])
while dq:
    st, even, c = dq.popleft()
    neven = not even
    for x in (0, 1):
        ns = step(st, even, x)
        nc = c
        if not neven:  # new time is odd
            b = ns & 1
            d = c + 1
            if b:
                assert d in (3, 5)
                nc = 0
            else:
                assert d < 5
                nc = d
        nn = (ns, neven, nc)
        if nn not in seen:
            seen.add(nn)
            dq.append(nn)

print("Trap size at t0=293:", len(seen), "start st:", start[0], "row293 low17:", rows[293] & ((1 << 17) - 1))

# Build 10 tries (even in {False, True}, c in 0..4)
def build_trie(states, depth=16):
    if depth == 0:
        assert states == {0}
        return "Trie.leaf"
    if not states:
        return "Trie.empty"
    lo = {s >> 1 for s in states if (s & 1) == 0}
    hi = {s >> 1 for s in states if (s & 1) == 1}
    l_str = build_trie(lo, depth - 1) if lo else "Trie.empty"
    r_str = build_trie(hi, depth - 1) if hi else "Trie.empty"
    return f"(Trie.node {l_str} {r_str})"

tries = {}
masks = {}
for even in (False, True):
    for c in range(5):
        sts = {st for (st, ev, cc) in seen if ev == even and cc == c}
        tries[(even, c)] = build_trie(sts)
        m = 0
        for st in sts:
            m |= (1 << st)
        masks[(even, c)] = m

lines = []
lines.append("import Ruliology.CellularAutomata.Rule30PeriodTwoSideways")
lines.append("open Ruliology.CellularAutomata.Rule30Ether")
lines.append("")
lines.append("def stepDrvNat (aNext : Bool) (r : Nat) : Nat :=")
lines.append("  let body := (r <<< 1) ^^^ (r ||| (r >>> 1))")
lines.append("  ((body >>> 1) <<< 1) ||| aNext.toNat")
lines.append("")
lines.append("def runDrvNat : Nat → Nat → Nat")
lines.append("  | 0, r => r")
lines.append("  | t + 1, r => stepDrvNat ((t + 1) % 2 == 0) (runDrvNat t r)")
lines.append("")
lines.append(f"theorem row293_check : ((runDrvNat 293 1) >>> 1) % 65536 = {start[0]} := by decide")
lines.append("")
lines.append("inductive Trie where")
lines.append("  | empty : Trie")
lines.append("  | leaf : Trie")
lines.append("  | node : Trie → Trie → Trie")
lines.append("")
lines.append("def Trie.mem : Trie → Nat → Bool")
lines.append("  | .empty, _ => false")
lines.append("  | .leaf, s => s == 0")
lines.append("  | .node l r, s => if s % 2 == 0 then l.mem (s / 2) else r.mem (s / 2)")
lines.append("")
lines.append("def stepWin16 (even : Bool) (st : Nat) (x : Bool) : Nat :=")
lines.append("  let full := even.toNat ||| (st <<< 1) ||| (x.toNat <<< 17)")
lines.append("  let nxt := (full <<< 1) ^^^ (full ||| (full >>> 1))")
lines.append("  (nxt >>> 1) &&& 65535")
lines.append("")
lines.append("def trieList : List Trie := [")
for idx, (even, c) in enumerate([(ev, cc) for ev in (False, True) for cc in range(5)]):
    sep = "," if idx < 9 else ""
    lines.append(f"  {tries[(even, c)]}{sep}")
lines.append("]")
lines.append("")
lines.append("def inTrap (even : Bool) (c st : Nat) : Bool :=")
lines.append("  (trieList.getD ((if even then 5 else 0) + c) .empty).mem st")
lines.append("")
lines.append("def checkStep (even : Bool) (c st : Nat) : Bool :=")
lines.append("  let neven := !even")
lines.append("  [false, true].all fun x =>")
lines.append("    let ns := stepWin16 even st x")
lines.append("    if even then")
lines.append("      let b := ns % 2 == 1")
lines.append("      let d := c + 1")
lines.append("      if b then (d == 3 || d == 5) && inTrap neven 0 ns")
lines.append("      else decide (d < 5) && inTrap neven d ns")
lines.append("    else")
lines.append("      inTrap neven c ns")
lines.append("")
lines.append("def checkTrieAux (even : Bool) (c : Nat) : Trie → Nat → Nat → Bool")
lines.append("  | .empty, _, _ => true")
lines.append("  | .leaf, acc, _ => checkStep even c acc")
lines.append("  | .node l r, acc, bit => checkTrieAux even c l acc (bit * 2) && checkTrieAux even c r (acc + bit) (bit * 2)")
lines.append("")
lines.append("def checkAllTries : Bool :=")
lines.append("  let pairs := [(false,0),(false,1),(false,2),(false,3),(false,4),(true,0),(true,1),(true,2),(true,3),(true,4)]")
lines.append("  pairs.all fun (ev, c) => checkTrieAux ev c (trieList.getD ((if ev then 5 else 0) + c) .empty) 0 1")
lines.append("")
lines.append("theorem trap_trie_ok : checkAllTries = true := by decide")
lines.append("#print axioms row293_check")
lines.append("#print axioms trap_trie_ok")

open("BenchKernel.lean", "w").write("\n".join(lines) + "\n")
print("Wrote BenchKernel.lean, bytes:", sum(len(l) + 1 for l in lines))
