module

public import LeanPolar.Verification.ConeAlignedFullStokesChecker
public import LeanPolar.Verification.FullStokesRobustSoundness
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Exact-real soundness of cone-aligned full-Stokes certificates

The raw uncertain forward model is inherited from the six-state robust
certificate.  The final checked algorithm contracts the raw inverse's three
polarized coordinates and proves the contracted output physical.  All accuracy
bounds are measured against the original, uncontracted truth and therefore
include the declared contraction bias.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace ConeAlignedFullStokesCertificate

noncomputable def actualMeasurement
    (certificate : ConeAlignedFullStokesCertificate)
    (actual : FullStokesModulation (Fin 6))
    (noise : IdealSixAnalyzer.Measurement) : IdealSixAnalyzer.Measurement :=
  certificate.raw.actualMeasurement actual noise

noncomputable def actualEstimate
    (certificate : ConeAlignedFullStokesCertificate)
    (measurement : IdealSixAnalyzer.Measurement) : Stokes :=
  ConeAlignedFullStokes.reconstruct
    (certificate.polarizationScale : ℝ) measurement

structure ExactRealGuarantee
    (certificate : ConeAlignedFullStokesCertificate)
    (measurement : IdealSixAnalyzer.Measurement) : Prop where
  s0Error :
    |(certificate.actualEstimate measurement).s0 - certificate.raw.truth.toReal.s0| ≤
      (certificate.reconstructionLInfUpper : ℝ)
  s1Error :
    |(certificate.actualEstimate measurement).s1 - certificate.raw.truth.toReal.s1| ≤
      (certificate.reconstructionLInfUpper : ℝ)
  s2Error :
    |(certificate.actualEstimate measurement).s2 - certificate.raw.truth.toReal.s2| ≤
      (certificate.reconstructionLInfUpper : ℝ)
  s3Error :
    |(certificate.actualEstimate measurement).s3 - certificate.raw.truth.toReal.s3| ≤
      (certificate.reconstructionLInfUpper : ℝ)
  l1Error :
    IdealFullStokes.l1ReconstructionError
        (certificate.actualEstimate measurement) certificate.raw.truth.toReal ≤
      (certificate.reconstructionL1Upper : ℝ)
  measurementError : ∀ channel,
    |measurement channel -
        IdealSixAnalyzer.measure certificate.raw.truth.toReal channel| ≤
      (certificate.raw.measurementEnclosureUpper : ℝ)
  measurementInBox : ∀ channel,
    (certificate.raw.inputMeasurement channel).ContainsReal (measurement channel)
  outputInBox :
    RealStokesInBox (certificate.actualEstimate measurement) certificate.output
  outputPhysical : (certificate.actualEstimate measurement).Physical

theorem Valid.exactRealGuarantee
    {certificate : ConeAlignedFullStokesCertificate}
    (valid : certificate.Valid)
    (actual : FullStokesModulation (Fin 6))
    (noise : IdealSixAnalyzer.Measurement)
    (hRealization : certificate.raw.AdmissibleRealization actual noise) :
    certificate.ExactRealGuarantee
      (certificate.actualMeasurement actual noise) := by
  have hRawValid : certificate.raw.ForwardValid := valid.2.1
  have hRaw := hRawValid.exactRealForwardGuarantee actual noise hRealization
  have hScaleNonnegativeRat : 0 ≤ certificate.polarizationScale :=
    valid.scale_nonnegative
  have hScaleUpperRat : certificate.polarizationScale ≤ 1 := valid.scale_upper
  have hScaleNonnegative : (0 : ℝ) ≤ certificate.polarizationScale := by
    exact_mod_cast hScaleNonnegativeRat
  have hScaleUpper : (certificate.polarizationScale : ℝ) ≤ 1 := by
    exact_mod_cast hScaleUpperRat
  rcases hRawValid.2.2.1 with
    ⟨_hCalibrationRadius, _hNoiseRadius, _hPositive,
      _hCalibrationBoxes, _hNoiseBoxes, _hInputBoxes, hRawOutputBoxes⟩
  have hContractedOutputBoxes := valid.2.2.2.1.2.2
  have hRaw0 :
      (RationalInterval.centered certificate.raw.truth.s0
        certificate.raw.coordinateError).ContainsReal
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s0 := by
    simpa [actualMeasurement, hRawOutputBoxes 0,
      FullStokesRobustReconstructionCertificate.expectedOutput] using
      hRaw.outputInBox.1
  have hRaw1 :
      (RationalInterval.centered certificate.raw.truth.s1
        certificate.raw.coordinateError).ContainsReal
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s1 := by
    simpa [actualMeasurement, hRawOutputBoxes 1,
      FullStokesRobustReconstructionCertificate.expectedOutput] using
      hRaw.outputInBox.2.1
  have hRaw2 :
      (RationalInterval.centered certificate.raw.truth.s2
        certificate.raw.coordinateError).ContainsReal
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s2 := by
    simpa [actualMeasurement, hRawOutputBoxes 2,
      FullStokesRobustReconstructionCertificate.expectedOutput] using
      hRaw.outputInBox.2.2.1
  have hRaw3 :
      (RationalInterval.centered certificate.raw.truth.s3
        certificate.raw.coordinateError).ContainsReal
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s3 := by
    simpa [actualMeasurement, hRawOutputBoxes 3,
      FullStokesRobustReconstructionCertificate.expectedOutput] using
      hRaw.outputInBox.2.2.2
  have hRaw0Error :
      |(IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s0 -
          certificate.raw.truth.toReal.s0| ≤
        (certificate.raw.coordinateError : ℝ) := by
    have hIcc :
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s0 ∈
          Set.Icc
            ((certificate.raw.truth.s0 : ℝ) -
              (certificate.raw.coordinateError : ℝ))
            ((certificate.raw.truth.s0 : ℝ) +
              (certificate.raw.coordinateError : ℝ)) := by
      simpa [RationalInterval.ContainsReal, RationalInterval.centered] using hRaw0
    simpa [RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mp hIcc)
  have hRaw1Error :
      |(IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s1 -
          certificate.raw.truth.toReal.s1| ≤
        (certificate.raw.coordinateError : ℝ) := by
    have hIcc :
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s1 ∈
          Set.Icc
            ((certificate.raw.truth.s1 : ℝ) -
              (certificate.raw.coordinateError : ℝ))
            ((certificate.raw.truth.s1 : ℝ) +
              (certificate.raw.coordinateError : ℝ)) := by
      simpa [RationalInterval.ContainsReal, RationalInterval.centered] using hRaw1
    simpa [RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mp hIcc)
  have hRaw2Error :
      |(IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s2 -
          certificate.raw.truth.toReal.s2| ≤
        (certificate.raw.coordinateError : ℝ) := by
    have hIcc :
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s2 ∈
          Set.Icc
            ((certificate.raw.truth.s2 : ℝ) -
              (certificate.raw.coordinateError : ℝ))
            ((certificate.raw.truth.s2 : ℝ) +
              (certificate.raw.coordinateError : ℝ)) := by
      simpa [RationalInterval.ContainsReal, RationalInterval.centered] using hRaw2
    simpa [RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mp hIcc)
  have hRaw3Error :
      |(IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s3 -
          certificate.raw.truth.toReal.s3| ≤
        (certificate.raw.coordinateError : ℝ) := by
    have hIcc :
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s3 ∈
          Set.Icc
            ((certificate.raw.truth.s3 : ℝ) -
              (certificate.raw.coordinateError : ℝ))
            ((certificate.raw.truth.s3 : ℝ) +
              (certificate.raw.coordinateError : ℝ)) := by
      simpa [RationalInterval.ContainsReal, RationalInterval.centered] using hRaw3
    simpa [RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mp hIcc)
  have hContracted1 := ConeAlignedFullStokes.contracted_coordinate_error
    hScaleNonnegative hScaleUpper hRaw1Error
  have hContracted2 := ConeAlignedFullStokes.contracted_coordinate_error
    hScaleNonnegative hScaleUpper hRaw2Error
  have hContracted3 := ConeAlignedFullStokes.contracted_coordinate_error
    hScaleNonnegative hScaleUpper hRaw3Error
  have hOutput0 :
      (certificate.output 0).ContainsReal
        (certificate.actualEstimate
          (certificate.actualMeasurement actual noise)).s0 := by
    rw [hContractedOutputBoxes 0]
    simpa [expectedOutput, actualEstimate, ConeAlignedFullStokes.reconstruct,
      ConeAlignedFullStokes.contract] using hRaw0
  have hOutput1 :
      (certificate.output 1).ContainsReal
        (certificate.actualEstimate
          (certificate.actualMeasurement actual noise)).s1 := by
    rw [hContractedOutputBoxes 1]
    have hScaled :
        |(certificate.polarizationScale : ℝ) *
            (IdealFullStokes.reconstruct
              (certificate.actualMeasurement actual noise)).s1 -
          (certificate.polarizationScale : ℝ) *
            certificate.raw.truth.toReal.s1| ≤
          (certificate.polarizationScale : ℝ) *
            (certificate.raw.coordinateError : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hScaleNonnegative]
      exact mul_le_mul_of_nonneg_left hRaw1Error hScaleNonnegative
    simpa [expectedOutput, actualEstimate, ConeAlignedFullStokes.reconstruct,
      ConeAlignedFullStokes.contract, RationalInterval.ContainsReal,
      RationalInterval.centered, RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mpr hScaled)
  have hOutput2 :
      (certificate.output 2).ContainsReal
        (certificate.actualEstimate
          (certificate.actualMeasurement actual noise)).s2 := by
    rw [hContractedOutputBoxes 2]
    have hScaled :
        |(certificate.polarizationScale : ℝ) *
            (IdealFullStokes.reconstruct
              (certificate.actualMeasurement actual noise)).s2 -
          (certificate.polarizationScale : ℝ) *
            certificate.raw.truth.toReal.s2| ≤
          (certificate.polarizationScale : ℝ) *
            (certificate.raw.coordinateError : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hScaleNonnegative]
      exact mul_le_mul_of_nonneg_left hRaw2Error hScaleNonnegative
    simpa [expectedOutput, actualEstimate, ConeAlignedFullStokes.reconstruct,
      ConeAlignedFullStokes.contract, RationalInterval.ContainsReal,
      RationalInterval.centered, RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mpr hScaled)
  have hOutput3 :
      (certificate.output 3).ContainsReal
        (certificate.actualEstimate
          (certificate.actualMeasurement actual noise)).s3 := by
    rw [hContractedOutputBoxes 3]
    have hScaled :
        |(certificate.polarizationScale : ℝ) *
            (IdealFullStokes.reconstruct
              (certificate.actualMeasurement actual noise)).s3 -
          (certificate.polarizationScale : ℝ) *
            certificate.raw.truth.toReal.s3| ≤
          (certificate.polarizationScale : ℝ) *
            (certificate.raw.coordinateError : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hScaleNonnegative]
      exact mul_le_mul_of_nonneg_left hRaw3Error hScaleNonnegative
    simpa [expectedOutput, actualEstimate, ConeAlignedFullStokes.reconstruct,
      ConeAlignedFullStokes.contract, RationalInterval.ContainsReal,
      RationalInterval.centered, RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mpr hScaled)
  have hOutputInBox :
      RealStokesInBox
        (certificate.actualEstimate (certificate.actualMeasurement actual noise))
        certificate.output := ⟨hOutput0, hOutput1, hOutput2, hOutput3⟩
  rcases valid.2.2.2.2 with
    ⟨_hIntensity, _hMarginNonnegative, _hMargin,
      _hLInfNonnegative, hLInfClaim, _hL1Nonnegative, hL1Claim⟩
  have hLInfClaimReal :
      (certificate.expectedLInfError : ℝ) ≤
        (certificate.reconstructionLInfUpper : ℝ) := by
    exact_mod_cast hLInfClaim
  have hL1ClaimReal :
      (certificate.expectedL1Error : ℝ) ≤
        (certificate.reconstructionL1Upper : ℝ) := by
    exact_mod_cast hL1Claim
  have hCoordinate0ToLInf :
      (certificate.coordinateError 0 : ℝ) ≤
        (certificate.expectedLInfError : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _)
      (le_max_left (max (certificate.coordinateError 0)
        (certificate.coordinateError 1)) _)
  have hCoordinate1ToLInf :
      (certificate.coordinateError 1 : ℝ) ≤
        (certificate.expectedLInfError : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _)
      (le_max_left (max (certificate.coordinateError 0)
        (certificate.coordinateError 1)) _)
  have hCoordinate2ToLInf :
      (certificate.coordinateError 2 : ℝ) ≤
        (certificate.expectedLInfError : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _)
      (le_max_right _ (max (certificate.coordinateError 2)
        (certificate.coordinateError 3)))
  have hCoordinate3ToLInf :
      (certificate.coordinateError 3 : ℝ) ≤
        (certificate.expectedLInfError : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _)
      (le_max_right _ (max (certificate.coordinateError 2)
        (certificate.coordinateError 3)))
  have h0Error :
      |(certificate.actualEstimate
          (certificate.actualMeasurement actual noise)).s0 -
          certificate.raw.truth.toReal.s0| ≤
        (certificate.coordinateError 0 : ℝ) := by
    simpa [actualEstimate, ConeAlignedFullStokes.reconstruct,
      ConeAlignedFullStokes.contract, coordinateError] using hRaw0Error
  have h1Error :
      |(certificate.actualEstimate
          (certificate.actualMeasurement actual noise)).s1 -
          certificate.raw.truth.toReal.s1| ≤
        (certificate.coordinateError 1 : ℝ) := by
    simpa [actualEstimate, ConeAlignedFullStokes.reconstruct,
      ConeAlignedFullStokes.contract, coordinateError, RationalStokes.toReal,
      ← Rat.cast_abs] using hContracted1
  have h2Error :
      |(certificate.actualEstimate
          (certificate.actualMeasurement actual noise)).s2 -
          certificate.raw.truth.toReal.s2| ≤
        (certificate.coordinateError 2 : ℝ) := by
    simpa [actualEstimate, ConeAlignedFullStokes.reconstruct,
      ConeAlignedFullStokes.contract, coordinateError, RationalStokes.toReal,
      ← Rat.cast_abs] using hContracted2
  have h3Error :
      |(certificate.actualEstimate
          (certificate.actualMeasurement actual noise)).s3 -
          certificate.raw.truth.toReal.s3| ≤
        (certificate.coordinateError 3 : ℝ) := by
    simpa [actualEstimate, ConeAlignedFullStokes.reconstruct,
      ConeAlignedFullStokes.contract, coordinateError, RationalStokes.toReal,
      ← Rat.cast_abs] using hContracted3
  exact {
    s0Error := h0Error.trans (hCoordinate0ToLInf.trans hLInfClaimReal)
    s1Error := h1Error.trans (hCoordinate1ToLInf.trans hLInfClaimReal)
    s2Error := h2Error.trans (hCoordinate2ToLInf.trans hLInfClaimReal)
    s3Error := h3Error.trans (hCoordinate3ToLInf.trans hLInfClaimReal)
    l1Error := by
      unfold IdealFullStokes.l1ReconstructionError
      have hSum :
          |(certificate.actualEstimate
              (certificate.actualMeasurement actual noise)).s0 -
              certificate.raw.truth.toReal.s0| +
            |(certificate.actualEstimate
              (certificate.actualMeasurement actual noise)).s1 -
              certificate.raw.truth.toReal.s1| +
            |(certificate.actualEstimate
              (certificate.actualMeasurement actual noise)).s2 -
              certificate.raw.truth.toReal.s2| +
            |(certificate.actualEstimate
              (certificate.actualMeasurement actual noise)).s3 -
              certificate.raw.truth.toReal.s3| ≤
            (certificate.expectedL1Error : ℝ) := by
        simpa [expectedL1Error, add_assoc] using
          add_le_add (add_le_add (add_le_add h0Error h1Error) h2Error) h3Error
      exact hSum.trans hL1ClaimReal
    measurementError := hRaw.measurementError
    measurementInBox := hRaw.measurementInBox
    outputInBox := hOutputInBox
    outputPhysical := valid.outputBoxPhysicalReal hOutputInBox
  }

end ConeAlignedFullStokesCertificate

namespace ConeAlignedFullStokesChecker

theorem check_exactRealGuarantee
    {certificate : ConeAlignedFullStokesCertificate}
    (hCheck : check certificate = true)
    (actual : FullStokesModulation (Fin 6))
    (noise : IdealSixAnalyzer.Measurement)
    (hRealization : certificate.raw.AdmissibleRealization actual noise) :
    certificate.ExactRealGuarantee
      (certificate.actualMeasurement actual noise) :=
  (check_sound hCheck).exactRealGuarantee actual noise hRealization

end ConeAlignedFullStokesChecker

end Verification

end LeanPolar
