import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Smoke-test tree; no assumptions and no added axioms. -/
def smokeTree : CertTree := .split2 7 1024 962 (.leaf 8 2048 962 .gmCollision) (.leaf 8 2048 1986 .gmCollision)

#eval checkCertTree checkLeafSem smokeTree 1024 962

/-- Exact Boolean result of the semantic checker. -/
theorem assembled_split2_alternative_checker_result :
    checkCertTree checkLeafSem smokeTree 1024 962 = true := by
  decide

#print axioms assembled_split2_alternative_checker_result

end WolframRule30CertificateSoundness
