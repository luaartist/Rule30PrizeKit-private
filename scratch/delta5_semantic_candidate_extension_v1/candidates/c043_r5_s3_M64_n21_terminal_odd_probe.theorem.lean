import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 3 64 21 .oddProbe

#eval checkCertTree checkLeafSem candidateTree 64 21

/-- Exact semantic checker result established by kernel reduction. -/
theorem c043_r5_s3_M64_n21_terminal_odd_probe_checker_result :
    checkCertTree checkLeafSem candidateTree 64 21 = false := by
  decide

#print axioms c043_r5_s3_M64_n21_terminal_odd_probe_checker_result

end WolframRule30CertificateSoundness
