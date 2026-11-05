import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 1 16 9 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 16 9

/-- Exact semantic checker result established by kernel reduction. -/
theorem c004_r1_s1_M16_n9_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 16 9 = false := by
  decide

#print axioms c004_r1_s1_M16_n9_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
