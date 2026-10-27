import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 2 32 21 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 32 21

end WolframRule30CertificateSoundness
