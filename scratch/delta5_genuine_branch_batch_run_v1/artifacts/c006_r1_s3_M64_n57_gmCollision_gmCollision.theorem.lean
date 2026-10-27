import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Frozen direct-split witness/closure candidate; no assumptions or added axioms. -/
def candidateTree : CertTree := .split2 3 64 57 (.leaf 4 128 57 .gmCollision) (.leaf 4 128 121 .gmCollision)

#eval checkCertTree checkLeafSem candidateTree 64 57

/-- Exact semantic checker Boolean with no hypotheses. -/
theorem c006_r1_s3_M64_n57_gmCollision_gmCollision_result :
    checkCertTree checkLeafSem candidateTree 64 57 = false := by
  decide

#print axioms c006_r1_s3_M64_n57_gmCollision_gmCollision_result

end WolframRule30CertificateSoundness
