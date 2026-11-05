import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Frozen direct-split witness/closure candidate; no assumptions or added axioms. -/
def candidateTree : CertTree := .split2 5 256 213 (.leaf 6 512 213 .gmCollision) (.leaf 6 512 469 .oddProbe)

#eval checkCertTree checkLeafSem candidateTree 256 213

/-- Exact semantic checker Boolean with no hypotheses. -/
theorem c019_r5_s5_M256_n213_gmCollision_oddProbe_result :
    checkCertTree checkLeafSem candidateTree 256 213 = false := by
  decide

#print axioms c019_r5_s5_M256_n213_gmCollision_oddProbe_result

end WolframRule30CertificateSoundness
