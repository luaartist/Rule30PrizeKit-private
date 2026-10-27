import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 4 128 85 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 128 85

/-- Exact semantic checker result established by kernel reduction. -/
theorem c048_r5_s4_M128_n85_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 128 85 = false := by
  decide

#print axioms c048_r5_s4_M128_n85_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
