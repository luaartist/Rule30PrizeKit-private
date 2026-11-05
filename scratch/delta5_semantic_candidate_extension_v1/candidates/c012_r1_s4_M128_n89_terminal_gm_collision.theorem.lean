import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 4 128 89 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 128 89

/-- Exact semantic checker result established by kernel reduction. -/
theorem c012_r1_s4_M128_n89_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 128 89 = false := by
  decide

#print axioms c012_r1_s4_M128_n89_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
