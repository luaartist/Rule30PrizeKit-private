import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 3 64 25 .oddProbe

#eval checkCertTree checkLeafSem candidateTree 64 25

/-- Exact semantic checker result established by kernel reduction. -/
theorem c007_r1_s3_M64_n25_terminal_odd_probe_checker_result :
    checkCertTree checkLeafSem candidateTree 64 25 = false := by
  decide

#print axioms c007_r1_s3_M64_n25_terminal_odd_probe_checker_result

end WolframRule30CertificateSoundness
