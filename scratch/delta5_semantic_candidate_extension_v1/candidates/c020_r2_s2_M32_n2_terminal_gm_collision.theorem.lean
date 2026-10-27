import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 2 32 2 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 32 2

/-- Exact semantic checker result established by kernel reduction. -/
theorem c020_r2_s2_M32_n2_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 32 2 = false := by
  decide

#print axioms c020_r2_s2_M32_n2_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
