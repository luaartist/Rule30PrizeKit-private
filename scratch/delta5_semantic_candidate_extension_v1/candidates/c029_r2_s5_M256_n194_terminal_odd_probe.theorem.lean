import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 5 256 194 .oddProbe

#eval checkCertTree checkLeafSem candidateTree 256 194

/-- Exact semantic checker result established by kernel reduction. -/
theorem c029_r2_s5_M256_n194_terminal_odd_probe_checker_result :
    checkCertTree checkLeafSem candidateTree 256 194 = false := by
  decide

#print axioms c029_r2_s5_M256_n194_terminal_odd_probe_checker_result

end WolframRule30CertificateSoundness
