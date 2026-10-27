import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Smoke-test tree; no assumptions and no added axioms. -/
def smokeTree : CertTree := .split2 7 1024 962 (.leaf 8 2048 962 .gmCollision) (.leaf 8 2048 1986 .gmCollision)

#eval checkCertTree checkLeafSem smokeTree 1024 962

end WolframRule30CertificateSoundness
