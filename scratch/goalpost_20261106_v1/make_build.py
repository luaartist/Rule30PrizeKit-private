import pathlib
p = pathlib.Path("BUILD.lean")

hdr = """import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30PeriodTwoSideways
open Rule30Jen
open Rule30PeriodTwoCoupled (altCol)

set_option maxRecDepth 1000000

namespace Build

/-! ## Packed recurrence -/

def step (y : Nat) : Nat := 2 * y ^^^ (y ||| y / 2)
def force (r : Bool) (y : Nat) : Nat := 2 * (y / 2) + (if r then 1 else 0)
def B : Nat \u2192 Nat
  | 0 => 1
  | t + 1 => force (altCol (t + 1)) (step (B t))

def empty : Nat \u2192 Bool := fun _ => false
def uEmpty (s : Nat) : Bool := Rule30Ether.drv altCol empty (2*s+1) 1
def ub (s : Nat) : Bool := (B (2*s+1)).testBit 1

theorem uEmpty_eq_ub (s : Nat) : uEmpty s = ub s := by
  show Rule30Ether.drv altCol empty (2*s+1) 1 = (B (2*s+1)).testBit 1
  sorry

def trace (S : Nat) : List Bool := (List.range S).map ub
def pCount (w : List Bool) (n : Nat) : Nat :=
  (List.range (w.length - n + 1)).map (fun i => (w.drop i).take n) |>.eraseDups.length

/-! ## BUILD 1: the rho-map counting lemma -/

def rho (T P j : Nat) : Nat := if j < T then j else T + (j - T) % P

theorem rho_lt (T P j : Nat) (hP : 0 < P) : rho T P j < T + P := by
  unfold rho; split
  \u00b7 omega
  \u00b7 have hm : (j - T) % P < P := Nat.mod_lt _ hP; omega

/-- BUILD 1: the counting lemma. -/
theorem periodic_bounds_factors (T P : Nat) (hP : 0 < P)
    (h : \u2200 s, T \u2264 s \u2192 ub (s + P) = ub s) (S n : Nat) :
    pCount (trace S) n \u2264 P + T := by
  sorry

/-! ## BUILD 2: the Diophantine port -/

theorem uEmpty_dioph :
    \u2203 D : Nat \u2192 Nat \u2192 Prop,
      (\u2200 t p, D t p \u2194 Rule30Ether.drv altCol empty t p) := by
  sorry

theorem uEmpty_poly :
    \u2203 poly : Nat \u2192 Prop,
      \u2200 s, uEmpty s = true \u2194 poly s := by
  sorry

/-! ## BUILD 3: the certificate tree -/

structure CertLeaf where
  period : Nat
  onset : Nat
  witness : Nat
  hP : period > 0
  hw : witness \u2265 onset
  hne : ub witness \u2260 ub (witness + period)

inductive CertTree where
  | leaf : CertLeaf \u2192 CertTree
  | node : (P : Nat) \u2192 (children : List CertTree) \u2192 CertTree

theorem certTree_sound (tree : CertTree)
    (hcov : \u2200 T P : Nat, 0 < P \u2192
      \u2203 leaf_in_tree : CertLeaf, T \u2264 leaf_in_tree.onset \u2227 P = leaf_in_tree.period) :
    CQ01Empty := by
  sorry

/-! ## BUILD 4: the reverse test -/

theorem reverse_test
    (hn : \u2203 n\u2080 k : Nat, 0 < k \u2227 \u2200 n, n\u2080 \u2264 n \u2192 pCount (trace 4000) n = k) :
    \u2203 T P : Nat, 0 < P \u2227 \u2200 s, T \u2264 s \u2192 uEmpty (s + P) = uEmpty s := by
  sorry

/-! ## THE STATIONARY TARGET -/

theorem stationary_target : \u2200 n : Nat, 1 \u2264 n \u2192 pCount (trace 4000) (n + 1) > pCount (trace 4000) n := by
  sorry

end Build

#print axioms Build.periodic_bounds_factors
#print axioms Build.uEmpty_dioph
#print axioms Build.certTree_sound
#print axioms Build.reverse_test
#print axioms Build.stationary_target
"""

p.write_text(hdr, encoding="utf-8")
print(f"wrote {len(hdr)} bytes")
