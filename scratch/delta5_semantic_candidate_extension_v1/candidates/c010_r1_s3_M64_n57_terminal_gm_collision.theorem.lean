import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 3 64 57 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 64 57

/-- Exact semantic checker result established by kernel reduction. -/
theorem c010_r1_s3_M64_n57_terminal_gm_collision_checker_result :
    checkCertTree checkLeafSem candidateTree 64 57 = false := by
  decide

#print axioms c010_r1_s3_M64_n57_terminal_gm_collision_checker_result

end WolframRule30CertificateSoundness
