import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 0 8 1 .oddProbe

#eval checkCertTree checkLeafSem candidateTree 8 1

/-- Exact semantic checker result established by kernel reduction. -/
theorem c001_r1_s0_M8_n1_terminal_odd_probe_checker_result :
    checkCertTree checkLeafSem candidateTree 8 1 = false := by
  decide

#print axioms c001_r1_s0_M8_n1_terminal_odd_probe_checker_result

end WolframRule30CertificateSoundness
