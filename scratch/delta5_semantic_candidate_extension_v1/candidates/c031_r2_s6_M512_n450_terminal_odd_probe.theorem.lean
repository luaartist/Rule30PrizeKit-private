import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 6 512 450 .oddProbe

#eval checkCertTree checkLeafSem candidateTree 512 450

/-- Exact semantic checker result established by kernel reduction. -/
theorem c031_r2_s6_M512_n450_terminal_odd_probe_checker_result :
    checkCertTree checkLeafSem candidateTree 512 450 = false := by
  decide

#print axioms c031_r2_s6_M512_n450_terminal_odd_probe_checker_result

end WolframRule30CertificateSoundness
