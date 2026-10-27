import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 1 16 9 .oddProbe

#eval checkCertTree checkLeafSem candidateTree 16 9

end WolframRule30CertificateSoundness
