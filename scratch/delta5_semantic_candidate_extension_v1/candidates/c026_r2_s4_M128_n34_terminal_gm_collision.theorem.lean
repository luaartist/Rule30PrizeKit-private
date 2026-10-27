import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 4 128 34 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 128 34

/-- Exact semantic checker result established by kernel reduction. -/
theorem c026_r2_s4_M128_n34_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 128 34 = false := by
  decide

#print axioms c026_r2_s4_M128_n34_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
