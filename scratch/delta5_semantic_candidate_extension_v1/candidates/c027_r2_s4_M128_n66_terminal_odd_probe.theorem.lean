import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 4 128 66 .oddProbe

#eval checkCertTree checkLeafSem candidateTree 128 66

/-- Exact semantic checker result established by kernel reduction. -/
theorem c027_r2_s4_M128_n66_terminal_odd_probe_checker_result :
    checkCertTree checkLeafSem candidateTree 128 66 = false := by
  decide

#print axioms c027_r2_s4_M128_n66_terminal_odd_probe_checker_result

end WolframRule30CertificateSoundness
