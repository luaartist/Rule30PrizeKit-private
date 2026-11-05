import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 0 8 3 .oddProbe

#eval checkCertTree checkLeafSem candidateTree 8 3

/-- Exact semantic checker result established by kernel reduction. -/
theorem c035_r3_s0_M8_n3_terminal_odd_probe_checker_result :
    checkCertTree checkLeafSem candidateTree 8 3 = false := by
  decide

#print axioms c035_r3_s0_M8_n3_terminal_odd_probe_checker_result

end WolframRule30CertificateSoundness
