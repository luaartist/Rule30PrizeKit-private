import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 1 16 2 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 16 2

/-- Exact semantic checker result established by kernel reduction. -/
theorem c018_r2_s1_M16_n2_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 16 2 = false := by
  decide

#print axioms c018_r2_s1_M16_n2_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
