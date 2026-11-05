import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Frozen direct-split witness/closure candidate; no assumptions or added axioms. -/
def candidateTree : CertTree := .split2 5 256 213 (.leaf 6 512 213 .gmCollision) (.leaf 6 512 469 .gmCollision)

#eval checkCertTree checkLeafSem candidateTree 256 213

end WolframRule30CertificateSoundness
