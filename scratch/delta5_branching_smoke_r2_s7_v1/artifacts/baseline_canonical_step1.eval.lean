import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Smoke-test tree; no assumptions and no added axioms. -/
def smokeTree : CertTree := .step1 7 1024 962 (.leaf 8 1024 962 .gmCollision)

#eval checkCertTree checkLeafSem smokeTree 1024 962

end WolframRule30CertificateSoundness
