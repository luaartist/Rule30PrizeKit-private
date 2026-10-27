import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 3 64 53 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 64 53

/-- Exact semantic checker result established by kernel reduction. -/
theorem c046_r5_s3_M64_n53_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 64 53 = false := by
  decide

#print axioms c046_r5_s3_M64_n53_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
