import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Frozen direct-split witness/closure candidate; no assumptions or added axioms. -/
def candidateTree : CertTree := .split2 0 8 3 (.leaf 1 16 3 .gmCollision) (.leaf 1 16 11 .gmCollision)

#eval checkCertTree checkLeafSem candidateTree 8 3

end WolframRule30CertificateSoundness
