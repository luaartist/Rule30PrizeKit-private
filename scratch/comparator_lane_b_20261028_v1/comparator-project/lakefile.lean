import Lake
open Lake DSL

package rule30pkg where
  version := v!"0.1.0"

@[default_target]
lean_lib Rule30 where
  globs := #[
    .one `Rule30DeltaSliceCertificateChecker,
    .one `Rule30Delta7SliceCertificateChecker,
    .one `Delta8PortScratch,
    .one `Rule30Delta9SliceCertificateChecker,
    .one `Rule30Delta10SliceCertificateChecker,
    .one `Rule30Delta11SliceCertificateChecker,
    .submodules `ComparatorChallenges
  ]
