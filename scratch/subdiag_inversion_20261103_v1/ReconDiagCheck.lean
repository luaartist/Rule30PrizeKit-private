import Ruliology.CellularAutomata.Rule30ZeroBoundary

open Ruliology.CellularAutomata.Rule30ZeroBoundary

/-! Verify or refute the document's load-bearing "diagonal boundary identity" `recon a k k = a k`. -/

-- What depth-2 actually is:
example (a : Nat → Bool) (t : Nat) : recon a 2 t = xor (a (t + 1)) (a t) := by
  rw [recon_two]
  simp [recon]

-- Therefore the diagonal at k = 2 is a xor, NOT the driver:
theorem recon_diag_two (a : Nat → Bool) : recon a 2 2 = xor (a 3) (a 2) := by
  rw [recon_two]
  simp [recon]

-- And a concrete refutation of `recon a k k = a k`:
theorem recon_diag_false :
    ∃ a : Nat → Bool, recon a 2 2 ≠ a 2 := by
  refine ⟨fun n => decide (n < 4), ?_⟩
  rw [recon_diag_two]
  decide

#print axioms recon_diag_two
#print axioms recon_diag_false