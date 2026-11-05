import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 3 64 34 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 64 34

/-- Exact semantic checker result established by kernel reduction. -/
theorem c024_r2_s3_M64_n34_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 64 34 = false := by
  decide

#print axioms c024_r2_s3_M64_n34_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
