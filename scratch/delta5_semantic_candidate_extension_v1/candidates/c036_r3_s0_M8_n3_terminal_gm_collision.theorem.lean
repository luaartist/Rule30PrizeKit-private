import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 0 8 3 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 8 3

/-- Exact semantic checker result established by kernel reduction. -/
theorem c036_r3_s0_M8_n3_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 8 3 = false := by
  decide

#print axioms c036_r3_s0_M8_n3_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
