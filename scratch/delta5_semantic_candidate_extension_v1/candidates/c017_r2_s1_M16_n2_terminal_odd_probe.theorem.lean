import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 1 16 2 .oddProbe

#eval checkCertTree checkLeafSem candidateTree 16 2

/-- Exact semantic checker result established by kernel reduction. -/
theorem c017_r2_s1_M16_n2_terminal_odd_probe_checker_result :
    checkCertTree checkLeafSem candidateTree 16 2 = false := by
  decide

#print axioms c017_r2_s1_M16_n2_terminal_odd_probe_checker_result

end WolframRule30CertificateSoundness
