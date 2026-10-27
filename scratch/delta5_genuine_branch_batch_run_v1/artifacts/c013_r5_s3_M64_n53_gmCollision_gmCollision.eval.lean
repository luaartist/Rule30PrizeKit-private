import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Frozen direct-split witness/closure candidate; no assumptions or added axioms. -/
def candidateTree : CertTree := .split2 3 64 53 (.leaf 4 128 53 .gmCollision) (.leaf 4 128 117 .gmCollision)

#eval checkCertTree checkLeafSem candidateTree 64 53

end WolframRule30CertificateSoundness
