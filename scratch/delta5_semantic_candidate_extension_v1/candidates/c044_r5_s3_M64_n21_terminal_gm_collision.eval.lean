import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 3 64 21 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 64 21

end WolframRule30CertificateSoundness
