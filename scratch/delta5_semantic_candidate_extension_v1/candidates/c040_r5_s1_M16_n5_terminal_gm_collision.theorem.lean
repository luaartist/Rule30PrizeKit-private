import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 1 16 5 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 16 5

/-- Exact semantic checker result established by kernel reduction. -/
theorem c040_r5_s1_M16_n5_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 16 5 = false := by
  decide

#print axioms c040_r5_s1_M16_n5_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
