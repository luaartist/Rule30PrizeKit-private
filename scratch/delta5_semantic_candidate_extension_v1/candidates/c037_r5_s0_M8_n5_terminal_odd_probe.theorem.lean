import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 0 8 5 .oddProbe

#eval checkCertTree checkLeafSem candidateTree 8 5

/-- Exact semantic checker result established by kernel reduction. -/
theorem c037_r5_s0_M8_n5_terminal_odd_probe_checker_result :
    checkCertTree checkLeafSem candidateTree 8 5 = false := by
  decide

#print axioms c037_r5_s0_M8_n5_terminal_odd_probe_checker_result

end WolframRule30CertificateSoundness
