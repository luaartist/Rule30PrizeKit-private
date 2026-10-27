import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 4 128 34 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 128 34

end WolframRule30CertificateSoundness
