import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 7 1024 962 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 1024 962

/-- Exact semantic checker result established by kernel reduction. -/
theorem c034_r2_s7_M1024_n962_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 1024 962 = false := by
  decide

#print axioms c034_r2_s7_M1024_n962_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
