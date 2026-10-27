import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Smoke-test tree; no assumptions and no added axioms. -/
def smokeTree : CertTree := .step1 7 1024 962 (.leaf 8 1024 962 .gmCollision)

#eval checkCertTree checkLeafSem smokeTree 1024 962

/-- Exact Boolean result of the semantic checker. -/
theorem baseline_canonical_step1_checker_result :
    checkCertTree checkLeafSem smokeTree 1024 962 = true := by
  decide

#print axioms baseline_canonical_step1_checker_result

end WolframRule30CertificateSoundness
