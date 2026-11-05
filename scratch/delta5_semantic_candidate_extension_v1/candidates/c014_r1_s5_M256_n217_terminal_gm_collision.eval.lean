import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 5 256 217 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 256 217

end WolframRule30CertificateSoundness
