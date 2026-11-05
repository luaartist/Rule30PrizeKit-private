import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 3 64 2 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 64 2

/-- Exact semantic checker result established by kernel reduction. -/
theorem c022_r2_s3_M64_n2_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 64 2 = false := by
  decide

#print axioms c022_r2_s3_M64_n2_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
