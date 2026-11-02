#!/usr/bin/env python3
"""Generate BranchC_M19_k4_Exclusion.lean : universal-over-tails exclusion for (M=19,k0=4).
Reads reconLeft/cone locality text so the Lean file is self-contained.
Coverage: stages s=0..9 (S=10), probes read d+r <= M+2s+1 = 38 => carrier index i <= 18.
Free bits: a6..a18 (13 bits), everything else fixed by the Branch C shape (0,1,0,1,0,0)."""
import sys
M = int(sys.argv[1]) if len(sys.argv) > 1 else 19
K = int(sys.argv[2]) if len(sys.argv) > 2 else 4
S = int(sys.argv[3]) if len(sys.argv) > 3 else 10
pre = [i % 2 for i in range(K)] + [0, 0]          # a0..a_{K+1}
first_free = K + 2
last = (M + 2 * (S - 1) + 1 - 2) // 2             # max index with 2i+2 <= M+2(S-1)+1
fv = list(range(first_free, last + 1))
V = " ".join(f"x{i}" for i in fv)
A = " ".join(f"(a {i})" for i in fv)
tag = f"m{M}_k{K}"

def pat(i):
    return "true" if (i < K and i % 2 == 1) else "false"

out = []
out.append(f"""/-!
# Branch C universal-over-tails exclusion, M={M}, k0={K}, stages 0..{S-1} (SCRATCH)
Statement: every carrier with a0..a{K+1} = {''.join(map(str,pre))} and Golden-Mean on a{first_free}..a{last+1}
fails at least one probe of stages 0..{S-1}.  Proof = cone locality (indices > {last} are not read)
+ finite check over the {len(fv)} free bits (`decide +kernel`, no `native_decide`).
NOT a Branch C exclusion for all (M,k0).  The shape is OUR predicate (see README_BRANCH_C.md).
-/
namespace BranchCExcl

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

theorem reconLeft_cone_locality (a b : Nat → Bool) :
    ∀ (d r : Nat),
      (∀ i : Nat, 2 * i + 2 ≤ d + r → a i = b i) →
      reconLeft a d r = reconLeft b d r
  | 0, r, _hEq => rfl
  | 1, r, hEq => by
      dsimp [reconLeft]
      by_cases hEven : r % 2 = 0
      · simp [hEven]
      · simp [hEven]
        have hBound : 2 * (r / 2) + 2 ≤ 1 + r := by omega
        rw [hEq (r / 2) hBound]
  | d + 2, r, hEq => by
      dsimp [reconLeft]
      have ih1 := reconLeft_cone_locality a b (d + 1) (r + 1) (fun i hi => hEq i (by omega))
      have ih2 := reconLeft_cone_locality a b (d + 1) r (fun i hi => hEq i (by omega))
      have ih3 := reconLeft_cone_locality a b d r (fun i hi => hEq i (by omega))
      rw [ih1, ih2, ih3]

def stageOk (c : Nat → Bool) (M s : Nat) : Bool :=
  reconLeft c (M + s) s && reconLeft c (M + s) (s + 1)

theorem stageOk_congr (a c : Nat → Bool) (M s : Nat)
    (h : ∀ i, 2 * i + 2 ≤ M + s + (s + 1) → a i = c i) :
    stageOk a M s = stageOk c M s := by
  unfold stageOk
  rw [reconLeft_cone_locality a c (M + s) s (fun i hi => h i (by omega)),
      reconLeft_cone_locality a c (M + s) (s + 1) (fun i hi => h i (by omega))]

def surv (c : Nat → Bool) : Bool :=
  {" && ".join(f"stageOk c {M} {s}" for s in range(S))}

def cOf ({V} : Bool) : Nat → Bool := fun i =>
  match i with""")
for i in range(first_free):
    out.append(f"  | {i} => {pat(i)}")
for i in fv:
    out.append(f"  | {i} => x{i}")
out.append("  | _ => false\n")
gm = " && ".join(f"!(x{i} && x{i+1})" for i in range(first_free, last))
out.append(f"""theorem finite_core : ∀ {V} : Bool,
    ({gm}) = true →
    surv (cOf {V}) = false := by
  decide +kernel
""")
agree = "\n".join(f"    | {i} => exact {'h'+str(i)}" for i in range(first_free))
agree2 = "\n".join(f"    | {i} => rfl" for i in fv)
hyps = " ".join(f"(h{i} : a {i} = {pat(i)})" for i in range(first_free))
gmh = " ".join(f"(hgm : ∀ i, {first_free - 1} ≤ i → i < {last} → (a i && a (i + 1)) = false)".split())
rws = ", ".join(f"stageOk_congr a (cOf {A}) {M} {s} (fun i hi => hAgree i (by omega))" for s in range(S))
gms = "\n".join(f"  have g{i} := hgm {i} (by omega) (by omega)" for i in range(first_free, last))
gmsimp = ", ".join(f"g{i}" for i in range(first_free, last))
out.append(f"""theorem {tag}_exclusion (a : Nat → Bool)
    {hyps}
    {gmh} :
    surv a = false := by
  have hAgree : ∀ i : Nat, i ≤ {last} → a i = cOf {A} i := by
    intro i hi
    match i with""")
out.append(agree)
out.append(agree2)
out.append(f"    | n + {last+1} => omega")
out.append(f"""  have hS : surv a = surv (cOf {A}) := by
    unfold surv
    rw [{rws}]
{gms}
  have hg : ({gm.replace('x', 'a ')}) = true := by
    simp [{gmsimp}]
  rw [hS]
  exact finite_core {A} hg

#print axioms {tag}_exclusion

end BranchCExcl
""")
open(f"BranchC_{tag}_Exclusion.lean", "w", encoding="utf-8", newline="\n").write("\n".join(out))
print("wrote", f"BranchC_{tag}_Exclusion.lean", "free bits", len(fv), "last index", last)
