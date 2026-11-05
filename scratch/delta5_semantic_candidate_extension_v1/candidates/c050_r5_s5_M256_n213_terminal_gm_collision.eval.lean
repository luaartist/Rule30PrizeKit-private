import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 5 256 213 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 256 213

end WolframRule30CertificateSoundness
