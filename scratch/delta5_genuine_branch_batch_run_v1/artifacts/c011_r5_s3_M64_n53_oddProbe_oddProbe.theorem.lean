import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Frozen direct-split witness/closure candidate; no assumptions or added axioms. -/
def candidateTree : CertTree := .split2 3 64 53 (.leaf 4 128 53 .oddProbe) (.leaf 4 128 117 .oddProbe)

#eval checkCertTree checkLeafSem candidateTree 64 53

/-- Exact semantic checker Boolean with no hypotheses. -/
theorem c011_r5_s3_M64_n53_oddProbe_oddProbe_result :
    checkCertTree checkLeafSem candidateTree 64 53 = false := by
  decide

#print axioms c011_r5_s3_M64_n53_oddProbe_oddProbe_result

end WolframRule30CertificateSoundness
