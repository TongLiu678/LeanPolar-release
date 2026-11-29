module

public import LeanPolar.Verification.Certificate

/-!
# Total Boolean checker for exact-rational reconstruction certificates

The checker is executable and deliberately small.  Its producer may be Python
or any other untrusted program; a successful result is connected to the Prop
specification and exact-real corollaries below.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace CertificateChecker

/-- Total Boolean checker for the exact certificate specification. -/
def check (certificate : ReconstructionCertificate) : Bool :=
  decide (certificate.sourceHash = expectedSourceHash) &&
  decide (certificate.modelHash = expectedModelHash) &&
  decide (certificate.arithmeticSemantics = .exactRational) &&
  decide (certificate.producerVersion ≠ "") &&
  decide (∀ channel, (certificate.inputMeasurement channel).Ordered) &&
  decide (∀ channel coefficient,
    (certificate.calibration channel coefficient).Ordered) &&
  decide (∀ channel, (certificate.noise channel).Ordered) &&
  decide (∀ coordinate, (certificate.output coordinate).Ordered) &&
  decide (∀ channel, (certificate.inputMeasurement channel).IsPoint) &&
  decide (∀ channel coefficient,
    (certificate.calibration channel coefficient).IsPoint) &&
  decide (∀ channel, (certificate.noise channel).IsPoint) &&
  decide (∀ coordinate, (certificate.output coordinate).IsPoint) &&
  decide (∀ channel coefficient,
    certificate.calibrationPoint channel coefficient =
      idealModulation channel coefficient) &&
  decide (∀ channel, certificate.noisePoint channel = 0) &&
  decide (∀ channel,
    certificate.inputPoint channel = idealMeasure certificate.truth channel) &&
  decide (certificate.outputPoint = idealReconstruct certificate.inputPoint) &&
  decide (0 ≤ certificate.outputPoint.s0) &&
  decide (0 ≤ certificate.physicalityMarginLower) &&
  decide (certificate.physicalityMarginLower ≤
    physicalityMargin certificate.outputPoint) &&
  decide (0 ≤ certificate.measurementResidualUpper) &&
  decide (residualLInf certificate.inputPoint ≤
    certificate.measurementResidualUpper) &&
  decide (0 ≤ certificate.reconstructionErrorUpper) &&
  decide (l1Error certificate.outputPoint certificate.truth ≤
    certificate.reconstructionErrorUpper)

theorem check_eq_true_iff {certificate : ReconstructionCertificate} :
    check certificate = true ↔ certificate.Checkable := by
  simp [check, ReconstructionCertificate.Checkable, and_assoc]

/-- Boolean checker soundness. -/
theorem check_sound {certificate : ReconstructionCertificate}
    (hCheck : check certificate = true) : certificate.Valid := by
  exact ReconstructionCertificate.checkable_iff_valid.mp
    (check_eq_true_iff.mp hCheck)

/-- A successful check entails exact-real Stokes physicality. -/
theorem check_physical {certificate : ReconstructionCertificate}
    (hCheck : check certificate = true) : certificate.outputPoint.toReal.Physical :=
  (check_sound hCheck).outputPhysical

/-- A successful check connects the point output to LeanPolar's existing
exact-real reconstruction. -/
theorem check_output_exactReal {certificate : ReconstructionCertificate}
    (hCheck : check certificate = true) :
    certificate.outputPoint.toReal =
      IdealLinear.reconstruct (measurementToReal certificate.inputPoint) :=
  (check_sound hCheck).outputMatchesExactReal

/-- A successful check preserves the claimed residual upper bound over reals. -/
theorem check_residual_bound_exactReal {certificate : ReconstructionCertificate}
    (hCheck : check certificate = true) :
    (residualLInf certificate.inputPoint : ℝ) ≤
      (certificate.measurementResidualUpper : ℝ) :=
  (check_sound hCheck).residualBoundExactReal

/-- A successful check preserves the claimed reconstruction-error upper bound
over reals. -/
theorem check_reconstruction_error_bound_exactReal
    {certificate : ReconstructionCertificate}
    (hCheck : check certificate = true) :
    (l1Error certificate.outputPoint certificate.truth : ℝ) ≤
      (certificate.reconstructionErrorUpper : ℝ) :=
  (check_sound hCheck).reconstructionErrorBoundExactReal

end CertificateChecker

end Verification

end LeanPolar
