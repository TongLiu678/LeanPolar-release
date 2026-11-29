# Representative source map

All 259 modules are replayed; this is an orientation map, not the audit allowlist.

- States and phase rays: `LeanPolar/Jones/PhaseRay.lean`,
  `LeanPolar/Jones/PurePoincareSphere.lean`.
- Jones devices and composition: `LeanPolar/Jones/StandardDevices.lean`,
  `LeanPolar/Jones/ParameterizedDevices.lean`.
- Direct ideal H,V,D,A,R,L measurements and reconstruction:
  `LeanPolar/Jones/IdealSixMeasurement.lean`,
  `LeanPolar/Examples/JonesIdealSixMeasurementChecks.lean`.
- Restricted uniaxial optic-axis Maxwell anchor:
  `LeanPolar/Maxwell/UniaxialOpticAxis.lean`,
  `LeanPolar/Maxwell/UniaxialIdealSixMeasurement.lean`,
  `LeanPolar/Examples/UniaxialIdealSixMeasurementChecks.lean`.
- Root-import consumer: `LeanPolar/Examples/EndToEndMeasurementRootImportChecks.lean`.
- Exact certificate examples: `LeanPolar/Examples/CovarianceConeCertificateChecks.lean`,
  `LeanPolar/Examples/FiniteHullStokesChecks.lean`,
  `LeanPolar/Examples/FiniteHullMuellerSeparation.lean`,
  `LeanPolar/Examples/JonesFamilyCertificatePipelineChecks.lean`,
  `LeanPolar/Examples/UnitBoxMuellerCertificateChecks.lean`.

The certificate examples contain exact source-level fixture constants. The
compiled audit explicitly discloses their allowed native-decide dependencies.
No real data, interval producer, historical aggregate statistic, or empirical
validity is inferred from these checks.
