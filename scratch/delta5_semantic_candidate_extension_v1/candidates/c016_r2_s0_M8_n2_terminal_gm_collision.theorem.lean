import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 0 8 2 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 8 2

/-- Exact semantic checker result established by kernel reduction. -/
theorem c016_r2_s0_M8_n2_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 8 2 = false := by
  decide

#print axioms c016_r2_s0_M8_n2_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
