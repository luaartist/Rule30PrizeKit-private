import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Frozen direct-split witness/closure candidate; no assumptions or added axioms. -/
def candidateTree : CertTree := .split2 3 64 34 (.leaf 4 128 34 .gmCollision) (.leaf 4 128 98 .oddProbe)

#eval checkCertTree checkLeafSem candidateTree 64 34

/-- Exact semantic checker Boolean with no hypotheses. -/
theorem c009_r2_s3_M64_n34_gmCollision_oddProbe_result :
    checkCertTree checkLeafSem candidateTree 64 34 = false := by
  decide

#print axioms c009_r2_s3_M64_n34_gmCollision_oddProbe_result

end WolframRule30CertificateSoundness
