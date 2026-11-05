import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 2 32 21 .oddProbe

#eval checkCertTree checkLeafSem candidateTree 32 21

/-- Exact semantic checker result established by kernel reduction. -/
theorem c041_r5_s2_M32_n21_terminal_odd_probe_checker_result :
    checkCertTree checkLeafSem candidateTree 32 21 = false := by
  decide

#print axioms c041_r5_s2_M32_n21_terminal_odd_probe_checker_result

end WolframRule30CertificateSoundness
