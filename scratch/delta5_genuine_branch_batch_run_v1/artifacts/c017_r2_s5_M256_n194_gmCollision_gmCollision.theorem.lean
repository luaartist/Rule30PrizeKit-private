import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Frozen direct-split witness/closure candidate; no assumptions or added axioms. -/
def candidateTree : CertTree := .split2 5 256 194 (.leaf 6 512 194 .gmCollision) (.leaf 6 512 450 .gmCollision)

#eval checkCertTree checkLeafSem candidateTree 256 194

/-- Exact semantic checker Boolean with no hypotheses. -/
theorem c017_r2_s5_M256_n194_gmCollision_gmCollision_result :
    checkCertTree checkLeafSem candidateTree 256 194 = false := by
  decide

#print axioms c017_r2_s5_M256_n194_gmCollision_gmCollision_result

end WolframRule30CertificateSoundness
