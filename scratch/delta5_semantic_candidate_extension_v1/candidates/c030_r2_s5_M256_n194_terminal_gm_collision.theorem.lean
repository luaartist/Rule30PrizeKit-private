import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 5 256 194 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 256 194

/-- Exact semantic checker result established by kernel reduction. -/
theorem c030_r2_s5_M256_n194_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 256 194 = false := by
  decide

#print axioms c030_r2_s5_M256_n194_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
