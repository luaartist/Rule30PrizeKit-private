import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Frozen direct-split witness/closure candidate; no assumptions or added axioms. -/
def candidateTree : CertTree := .split2 3 64 34 (.leaf 4 128 34 .gmCollision) (.leaf 4 128 98 .gmCollision)

#eval checkCertTree checkLeafSem candidateTree 64 34

end WolframRule30CertificateSoundness
