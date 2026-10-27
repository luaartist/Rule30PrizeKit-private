import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Frozen direct-split witness/closure candidate; no assumptions or added axioms. -/
def candidateTree : CertTree := .split2 5 256 194 (.leaf 6 512 194 .gmCollision) (.leaf 6 512 450 .gmCollision)

#eval checkCertTree checkLeafSem candidateTree 256 194

end WolframRule30CertificateSoundness
