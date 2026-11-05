#!/usr/bin/env python3
"""Generate BranchC_M44_Witnesses.lean from m44_witnesses.json (SAT witnesses, scratch).
Each witness: shape checks (prefix 0101.. alternating to k0, a_k0=a_k0+1=0, k0 even>=4, k0 < M/2, Golden-Mean on listed bits)
+ survival of stages 0..S-1 via `decide +kernel` (no native_decide). Does NOT claim optimality of S."""
import json
W = json.load(open("m44_witnesses.json"))
o = []
o.append('''/-!
# Branch C survivors at larger M (SCRATCH): refute the "all fail by stage 9" proposal
Each theorem says: the listed carrier satisfies the Branch C shape (our predicate) and holds stages 0..S-1.
This is a LOWER bound on survival only.  Optimal depth (stage S fails for ALL carriers) is a separate, costlier exclusion.
-/
namespace BranchCWitness

def recoverLeftBit (p q r : Bool) : Bool :=
  xor p (q || r)

def reconLeft (a : Nat → Bool) : Nat → Nat → Bool
  | 0, r => decide (r % 2 = 0)
  | 1, r => if r % 2 = 0 then true else !(a (r / 2))
  | d + 2, r =>
      recoverLeftBit
        (reconLeft a (d + 1) (r + 1))
        (reconLeft a (d + 1) r)
        (reconLeft a d r)

def stageOk (c : Nat → Bool) (M s : Nat) : Bool :=
  reconLeft c (M + s) s && reconLeft c (M + s) (s + 1)

def bitsOf (l : List Bool) : Nat → Bool := fun i => l.getD i false

/-- shape check on a finite bit list: a_i = (i%2==1) for i<k0, a_k0 = a_(k0+1) = 0,
    k0 even >= 4, k0 < M/2, no adjacent ones in the list, b0=0. -/
def shapeOk (l : List Bool) (M k0 : Nat) : Bool :=
  decide (4 ≤ k0) && decide (k0 % 2 = 0) && decide (k0 < M / 2) &&
  (List.range k0).all (fun i => l.getD i false == decide (i % 2 = 1)) &&
  (l.getD k0 false == false) && (l.getD (k0 + 1) false == false) &&
  (List.range l.length).all (fun i => !(l.getD i false && l.getD (i + 1) false))
''')
for w in W:
    bits = ",".join("true" if c == "1" else "false" for c in w["bits"])
    nm = f"w{w['M']}_k{w['k0']}"
    o.append(f"""
def {nm}_bits : List Bool := [{bits}]

theorem {nm}_shape : shapeOk {nm}_bits {w['M']} {w['k0']} = true := by decide

theorem {nm}_survives_{w['S']}_stages :
    (List.range {w['S']}).all (fun s => stageOk (bitsOf {nm}_bits) {w['M']} s) = true := by
  decide +kernel

#print axioms {nm}_survives_{w['S']}_stages
""")
o.append("end BranchCWitness\n")
open("BranchC_M44_Witnesses.lean", "w", encoding="utf-8", newline="\n").write("".join(o))
print("ok", len(W))
