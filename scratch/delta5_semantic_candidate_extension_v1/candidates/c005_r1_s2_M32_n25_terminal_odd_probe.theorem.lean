import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 2 32 25 .oddProbe

#eval checkCertTree checkLeafSem candidateTree 32 25

/-- Exact semantic checker result established by kernel reduction. -/
theorem c005_r1_s2_M32_n25_terminal_odd_probe_checker_result :
    checkCertTree checkLeafSem candidateTree 32 25 = false := by
  decide

#print axioms c005_r1_s2_M32_n25_terminal_odd_probe_checker_result

end WolframRule30CertificateSoundness
