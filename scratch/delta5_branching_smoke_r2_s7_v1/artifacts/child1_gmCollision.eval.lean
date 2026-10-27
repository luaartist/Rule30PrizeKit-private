import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Smoke-test tree; no assumptions and no added axioms. -/
def smokeTree : CertTree := .leaf 8 2048 1986 .gmCollision

#eval checkCertTree checkLeafSem smokeTree 2048 1986

end WolframRule30CertificateSoundness
