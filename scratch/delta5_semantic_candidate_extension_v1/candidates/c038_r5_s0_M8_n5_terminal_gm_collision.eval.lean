import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 0 8 5 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 8 5

end WolframRule30CertificateSoundness
