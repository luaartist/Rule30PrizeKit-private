import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 5 256 217 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 256 217

/-- Exact semantic checker result established by kernel reduction. -/
theorem c014_r1_s5_M256_n217_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 256 217 = false := by
  decide

#print axioms c014_r1_s5_M256_n217_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
