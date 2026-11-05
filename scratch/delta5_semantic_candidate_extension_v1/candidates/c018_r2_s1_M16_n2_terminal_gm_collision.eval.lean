import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 1 16 2 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 16 2

end WolframRule30CertificateSoundness
