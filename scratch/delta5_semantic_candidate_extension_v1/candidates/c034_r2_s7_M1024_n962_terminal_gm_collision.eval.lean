import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

/-- Generated noncanonical candidate with no assumptions or added axioms. -/
def candidateTree : CertTree := .leaf 7 1024 962 .gmCollision

#eval checkCertTree checkLeafSem candidateTree 1024 962

end WolframRule30CertificateSoundness
