import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 0 8 1 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 8 1

end WolframRule30CertificateSoundness
