import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Frozen direct-split witness/closure candidate; no assumptions or added axioms. -/
def candidateTree : CertTree := .split2 3 64 57 (.leaf 4 128 57 .gmCollision) (.leaf 4 128 121 .gmCollision)

#eval checkCertTree checkLeafSem candidateTree 64 57

end WolframRule30CertificateSoundness
