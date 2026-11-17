"""Generate BenchKernel2.lean using pure Bool + List Bool + Trie (zero Nat bitwise ops!)."""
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

def actual_bits(t, w=16):
    return tuple(bool((rows[t] >> p) & 1) for p in range(1, w + 1))

def rule(a, b, c):
    return a != (b or c)

def step_bits(bits, even, x):
    seq = [even] + list(bits) + [x]
    return tuple(rule(seq[i], seq[i + 1], seq[i + 2]) for i in range(16))

start = (actual_bits(293), 293 % 2 == 0, 0)
seen = {start}
dq = deque([start])
while dq:
    bits, even, c = dq.popleft()
    neven = not even
    for x in (False, True):
        nbits = step_bits(bits, even, x)
        nc = c
        if even:  # even=True -> neven=False -> odd time
            b = nbits[0]
            d = c + 1
            if b:
                assert d in (3, 5)
                nc = 0
            else:
                assert d < 5
                nc = d
        nn = (nbits, neven, nc)
        if nn not in seen:
            seen.add(nn)
            dq.append(nn)

print("Trap size:", len(seen))

def build_trie(bit_tuples, idx=0):
    if idx == 16:
        return "Trie.leaf"
    lo = [t for t in bit_tuples if not t[idx]]
    hi = [t for t in bit_tuples if t[idx]]
    l_str = build_trie(lo, idx + 1) if lo else "Trie.empty"
    r_str = build_trie(hi, idx + 1) if hi else "Trie.empty"
    return f"(Trie.node {l_str} {r_str})"

tries = {}
for even in (False, True):
    for c in range(5):
        bts = [bits for (bits, ev, cc) in seen if ev == even and cc == c]
        tries[(even, c)] = build_trie(bts) if bts else "Trie.empty"

def fmt_bools(bs):
    return "[" + ",".join("true" if b else "false" for b in bs) + "]"

lines = []
lines.append("import Ruliology.CellularAutomata.Rule30PeriodTwoSideways")
lines.append("open Ruliology.CellularAutomata.Rule30Ether")
lines.append("open Ruliology.CellularAutomata.Rule30Jen")
lines.append("open Ruliology.CellularAutomata.Rule30PeriodTwoCoupled")
lines.append("open Ruliology.CellularAutomata.Rule30PeriodTwoSideways")
lines.append("")
lines.append("set_option maxRecDepth 200000")
lines.append("")
lines.append("def buildRow (f : Nat → Bool) : Nat → Nat → List Bool")
lines.append("  | _, 0 => []")
lines.append("  | p, n + 1 => f p :: buildRow f (p + 1) n")
lines.append("")
lines.append("def stepTail : List Bool → List Bool")
lines.append("  | a :: b :: c :: rest => rule a b c :: stepTail (b :: c :: rest)")
lines.append("  | _ => []")
lines.append("")
lines.append("def stepRow (cNext : Bool) (row : List Bool) : List Bool := cNext :: stepTail row")
lines.append("")
lines.append("def runRows : Nat → Nat → List Bool → List Bool")
lines.append("  | _, 0, row => row")
lines.append("  | t, k + 1, row => runRows (t + 1) k (stepRow (altCol (t + 1)) row)")
lines.append("")
lines.append(f"def row293Prefix : List Bool := runRows 0 293 (altCol 0 :: buildRow empty 1 {293 + 16})")
lines.append(f"theorem row293_check : row293Prefix = {fmt_bools([False] + list(start[0]))} := by decide")
lines.append("")
lines.append("inductive Trie where")
lines.append("  | empty : Trie")
lines.append("  | leaf : Trie")
lines.append("  | node : Trie → Trie → Trie")
lines.append("")
lines.append("def Trie.mem : Trie → List Bool → Bool")
lines.append("  | .leaf, [] => true")
lines.append("  | .node l r, false :: bs => l.mem bs")
lines.append("  | .node l r, true :: bs => r.mem bs")
lines.append("  | _, _ => false")
lines.append("")
lines.append("def trieList : List Trie := [")
for idx, (even, c) in enumerate([(ev, cc) for ev in (False, True) for cc in range(5)]):
    sep = "," if idx < 9 else ""
    lines.append(f"  {tries[(even, c)]}{sep}")
lines.append("]")
lines.append("")
lines.append("def inTrap (even : Bool) (c : Nat) (st : List Bool) : Bool :=")
lines.append("  (trieList.getD ((if even then 5 else 0) + c) .empty).mem st")
lines.append("")
lines.append("def checkStep (even : Bool) (c : Nat) (st : List Bool) : Bool :=")
lines.append("  let neven := !even")
lines.append("  [false, true].all fun x =>")
lines.append("    let ns := stepTail (even :: (st ++ [x]))")
lines.append("    if even then")
lines.append("      let b := ns.headD false")
lines.append("      let d := c + 1")
lines.append("      if b then (d == 3 || d == 5) && inTrap neven 0 ns")
lines.append("      else decide (d < 5) && inTrap neven d ns")
lines.append("    else")
lines.append("      inTrap neven c ns")
lines.append("")
lines.append("def checkTrieAux (even : Bool) (c : Nat) (revAcc : List Bool) : Trie → Bool")
lines.append("  | .empty => true")
lines.append("  | .leaf => checkStep even c revAcc.reverse")
lines.append("  | .node l r => checkTrieAux even c (false :: revAcc) l && checkTrieAux even c (true :: revAcc) r")
lines.append("")
lines.append("def checkAllTries : Bool :=")
lines.append("  let pairs := [(false,0),(false,1),(false,2),(false,3),(false,4),(true,0),(true,1),(true,2),(true,3),(true,4)]")
lines.append("  pairs.all fun (ev, c) => checkTrieAux ev c [] (trieList.getD ((if ev then 5 else 0) + c) .empty)")
lines.append("")
lines.append("theorem trap_trie_ok : checkAllTries = true := by decide")
lines.append("#print axioms row293_check")
lines.append("#print axioms trap_trie_ok")

open("BenchKernel2.lean", "w").write("\n".join(lines) + "\n")
print("Wrote BenchKernel2.lean, bytes:", sum(len(l) + 1 for l in lines))
