import Rule30DeltaSliceCertificateChecker

namespace WolframRule30CertificateSoundness

def probe_candidate : CertTree := .leaf 0 8 1 .oddProbe

#eval checkCertTree checkLeafSem probe_candidate 8 1

end WolframRule30CertificateSoundness