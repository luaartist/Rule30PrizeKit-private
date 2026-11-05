import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 0 8 1 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 8 1

/-- Exact semantic checker result established by kernel reduction. -/
theorem c002_r1_s0_M8_n1_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 8 1 = false := by
  decide

#print axioms c002_r1_s0_M8_n1_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
