import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 2 32 25 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 32 25

/-- Exact semantic checker result established by kernel reduction. -/
theorem c006_r1_s2_M32_n25_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 32 25 = false := by
  decide

#print axioms c006_r1_s2_M32_n25_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
