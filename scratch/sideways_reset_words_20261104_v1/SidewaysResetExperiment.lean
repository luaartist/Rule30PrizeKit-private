namespace SidewaysResetExperiment

def step (u : Bool) (s : Bool × Bool) : Bool × Bool :=
  (s.2, xor u (s.2 || s.1))

def run : List Bool → Bool × Bool → Bool × Bool
  | [], s => s
  | u :: us, s => run us (step u s)

theorem force_black_010 (x y : Bool) :
    (run [false, true, false] (x, y)).2 = true := by
  cases x <;> cases y <;> rfl

theorem reset_0100 (x y : Bool) :
    run [false, true, false, false] (x, y) = (true, true) := by
  cases x <;> cases y <;> rfl

theorem reset_0101 (x y : Bool) :
    run [false, true, false, true] (x, y) = (true, false) := by
  cases x <;> cases y <;> rfl

end SidewaysResetExperiment
