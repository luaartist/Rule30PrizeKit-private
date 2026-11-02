/-!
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

def w44_k4_bits : List Bool := [false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false]

theorem w44_k4_shape : shapeOk w44_k4_bits 44 4 = true := by decide

theorem w44_k4_survives_12_stages :
    (List.range 12).all (fun s => stageOk (bitsOf w44_k4_bits) 44 s) = true := by
  decide +kernel

#print axioms w44_k4_survives_12_stages

def w44_k8_bits : List Bool := [false,true,false,true,false,true,false,true,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false]

theorem w44_k8_shape : shapeOk w44_k8_bits 44 8 = true := by decide

theorem w44_k8_survives_12_stages :
    (List.range 12).all (fun s => stageOk (bitsOf w44_k8_bits) 44 s) = true := by
  decide +kernel

#print axioms w44_k8_survives_12_stages

def w42_k4_bits : List Bool := [false,true,false,true,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,true,false,false,true,false,false,false,false,false]

theorem w42_k4_shape : shapeOk w42_k4_bits 42 4 = true := by decide

theorem w42_k4_survives_10_stages :
    (List.range 10).all (fun s => stageOk (bitsOf w42_k4_bits) 42 s) = true := by
  decide +kernel

#print axioms w42_k4_survives_10_stages

def w46_k6_bits : List Bool := [false,true,false,true,false,true,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false]

theorem w46_k6_shape : shapeOk w46_k6_bits 46 6 = true := by decide

theorem w46_k6_survives_10_stages :
    (List.range 10).all (fun s => stageOk (bitsOf w46_k6_bits) 46 s) = true := by
  decide +kernel

#print axioms w46_k6_survives_10_stages
end BranchCWitness
