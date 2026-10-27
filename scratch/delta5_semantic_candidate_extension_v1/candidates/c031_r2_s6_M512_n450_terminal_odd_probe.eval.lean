import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 6 512 450 .oddProbe

#eval checkCertTree checkLeafSem candidateTree 512 450

end WolframRule30CertificateSoundness
