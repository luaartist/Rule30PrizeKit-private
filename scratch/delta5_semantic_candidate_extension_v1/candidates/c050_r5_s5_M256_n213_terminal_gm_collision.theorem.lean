import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 5 256 213 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 256 213

/-- Exact semantic checker result established by kernel reduction. -/
theorem c050_r5_s5_M256_n213_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 256 213 = false := by
  decide

#print axioms c050_r5_s5_M256_n213_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
