import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Smoke-test tree; no assumptions and no added axioms. -/
def smokeTree : CertTree := .leaf 8 2048 962 .gmCollision

#eval checkCertTree checkLeafSem smokeTree 2048 962

/-- Exact Boolean result of the semantic checker. -/
theorem child0_gmCollision_checker_result :
    checkCertTree checkLeafSem smokeTree 2048 962 = true := by
  decide

#print axioms child0_gmCollision_checker_result

end WolframRule30CertificateSoundness
