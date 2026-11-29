module

public import LeanPolar.Verification.FullStokesRobustChecker
public import LeanPolar.Reconstruction.FullStokesErrorBounds
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact-real soundness of accepted six-state full-Stokes certificates

This theorem quantifies over every exact-real `6×4` modulation matrix and
six-channel additive-noise vector in the checked uniform boxes.  It makes no
claim about floating-point execution or whether a real instrument satisfies
those declared boxes.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace FullStokesRobustReconstructionCertificate

def realCalibrationRadius
    (certificate : FullStokesRobustReconstructionCertificate) :
    FullStokesModulation (Fin 6) :=
  fun _channel _coefficient => (certificate.calibrationRadius : ℝ)

def realNoiseRadius (certificate : FullStokesRobustReconstructionCertificate) :
    IdealSixAnalyzer.Measurement :=
  fun _channel => (certificate.noiseRadius : ℝ)

def AdmissibleRealization
    (certificate : FullStokesRobustReconstructionCertificate)
    (actual : FullStokesModulation (Fin 6))
    (noise : IdealSixAnalyzer.Measurement) : Prop :=
  Interval.MatrixComponentwiseRadius IdealSixAnalyzer.modulation
      certificate.realCalibrationRadius actual ∧
    Interval.ComponentwiseRadius 0 certificate.realNoiseRadius noise

noncomputable def actualMeasurement
    (certificate : FullStokesRobustReconstructionCertificate)
    (actual : FullStokesModulation (Fin 6))
    (noise : IdealSixAnalyzer.Measurement) : IdealSixAnalyzer.Measurement :=
  FullStokesRobustSpecification.synthesize actual 0 noise certificate.truth.toReal

structure ExactRealGuarantee
    (certificate : FullStokesRobustReconstructionCertificate)
    (measurement : IdealSixAnalyzer.Measurement) : Prop where
  s0Error :
    |(IdealFullStokes.reconstruct measurement).s0 - certificate.truth.toReal.s0| ≤
      (certificate.reconstructionLInfUpper : ℝ)
  s1Error :
    |(IdealFullStokes.reconstruct measurement).s1 - certificate.truth.toReal.s1| ≤
      (certificate.reconstructionLInfUpper : ℝ)
  s2Error :
    |(IdealFullStokes.reconstruct measurement).s2 - certificate.truth.toReal.s2| ≤
      (certificate.reconstructionLInfUpper : ℝ)
  s3Error :
    |(IdealFullStokes.reconstruct measurement).s3 - certificate.truth.toReal.s3| ≤
      (certificate.reconstructionLInfUpper : ℝ)
  l1Error :
    IdealFullStokes.l1ReconstructionError
        (IdealFullStokes.reconstruct measurement) certificate.truth.toReal ≤
      (certificate.reconstructionL1Upper : ℝ)
  measurementError : ∀ channel,
    |measurement channel -
        IdealSixAnalyzer.measure certificate.truth.toReal channel| ≤
      (certificate.measurementEnclosureUpper : ℝ)
  measurementInBox : ∀ channel,
    (certificate.inputMeasurement channel).ContainsReal (measurement channel)
  outputInBox :
    RealStokesInBox (IdealFullStokes.reconstruct measurement) certificate.output
  outputPhysical : (IdealFullStokes.reconstruct measurement).Physical

/-- Exact-real facts about the uncertain forward model and raw inverse before
any physicalizing postprocessor is applied. -/
structure ExactRealForwardGuarantee
    (certificate : FullStokesRobustReconstructionCertificate)
    (measurement : IdealSixAnalyzer.Measurement) : Prop where
  s0Error :
    |(IdealFullStokes.reconstruct measurement).s0 - certificate.truth.toReal.s0| ≤
      (certificate.reconstructionLInfUpper : ℝ)
  s1Error :
    |(IdealFullStokes.reconstruct measurement).s1 - certificate.truth.toReal.s1| ≤
      (certificate.reconstructionLInfUpper : ℝ)
  s2Error :
    |(IdealFullStokes.reconstruct measurement).s2 - certificate.truth.toReal.s2| ≤
      (certificate.reconstructionLInfUpper : ℝ)
  s3Error :
    |(IdealFullStokes.reconstruct measurement).s3 - certificate.truth.toReal.s3| ≤
      (certificate.reconstructionLInfUpper : ℝ)
  l1Error :
    IdealFullStokes.l1ReconstructionError
        (IdealFullStokes.reconstruct measurement) certificate.truth.toReal ≤
      (certificate.reconstructionL1Upper : ℝ)
  measurementError : ∀ channel,
    |measurement channel -
        IdealSixAnalyzer.measure certificate.truth.toReal channel| ≤
      (certificate.measurementEnclosureUpper : ℝ)
  measurementInBox : ∀ channel,
    (certificate.inputMeasurement channel).ContainsReal (measurement channel)
  outputInBox :
    RealStokesInBox (IdealFullStokes.reconstruct measurement) certificate.output

theorem ForwardValid.calibrationRadius_nonnegative
    {certificate : FullStokesRobustReconstructionCertificate}
    (valid : certificate.ForwardValid) : 0 ≤ certificate.calibrationRadius :=
  valid.2.2.1.1

theorem ForwardValid.noiseRadius_nonnegative
    {certificate : FullStokesRobustReconstructionCertificate}
    (valid : certificate.ForwardValid) : 0 ≤ certificate.noiseRadius :=
  valid.2.2.1.2.1

theorem ForwardValid.forwardRadius_nonnegative
    {certificate : FullStokesRobustReconstructionCertificate}
    (valid : certificate.ForwardValid) : 0 ≤ certificate.forwardRadius := by
  have hFull : 0 ≤ certificate.truth.fullL1 := by
    dsimp [RationalStokes.fullL1]
    exact add_nonneg
      (add_nonneg
        (add_nonneg (abs_nonneg certificate.truth.s0)
          (abs_nonneg certificate.truth.s1))
        (abs_nonneg certificate.truth.s2))
      (abs_nonneg certificate.truth.s3)
  exact add_nonneg
    (mul_nonneg valid.calibrationRadius_nonnegative hFull)
    valid.noiseRadius_nonnegative

theorem Valid.calibrationRadius_nonnegative
    {certificate : FullStokesRobustReconstructionCertificate}
    (valid : certificate.Valid) : 0 ≤ certificate.calibrationRadius :=
  valid.2.2.1.1

theorem Valid.noiseRadius_nonnegative
    {certificate : FullStokesRobustReconstructionCertificate}
    (valid : certificate.Valid) : 0 ≤ certificate.noiseRadius :=
  valid.2.2.1.2.1

theorem Valid.forwardRadius_nonnegative
    {certificate : FullStokesRobustReconstructionCertificate}
    (valid : certificate.Valid) : 0 ≤ certificate.forwardRadius := by
  have hFull : 0 ≤ certificate.truth.fullL1 := by
    dsimp [RationalStokes.fullL1]
    exact add_nonneg
      (add_nonneg
        (add_nonneg (abs_nonneg certificate.truth.s0)
          (abs_nonneg certificate.truth.s1))
        (abs_nonneg certificate.truth.s2))
      (abs_nonneg certificate.truth.s3)
  exact add_nonneg
    (mul_nonneg valid.calibrationRadius_nonnegative hFull)
    valid.noiseRadius_nonnegative

/-- Forward-model and raw-inverse soundness without claiming that the raw
independent output box lies inside the Stokes cone. -/
theorem ForwardValid.exactRealForwardGuarantee
    {certificate : FullStokesRobustReconstructionCertificate}
    (valid : certificate.ForwardValid)
    (actual : FullStokesModulation (Fin 6))
    (noise : IdealSixAnalyzer.Measurement)
    (hRealization : certificate.AdmissibleRealization actual noise) :
    certificate.ExactRealForwardGuarantee
      (certificate.actualMeasurement actual noise) := by
  rcases valid.2.2.1 with
    ⟨hCalibrationRadius, _hNoiseRadius, _hPositive,
      _hCalibrationBoxes, _hNoiseBoxes, hInputBoxes, hOutputBoxes⟩
  rcases valid.2.2.2 with
    ⟨_hMeasurementNonnegative, hMeasurementClaim,
      _hLInfNonnegative, hLInfClaim, _hL1Nonnegative, hL1Claim⟩
  let calibration : FullStokesCalibrationSet := {
    nominal := IdealSixAnalyzer.modulation
    radius := certificate.realCalibrationRadius
    radius_nonnegative := by
      intro channel coefficient
      exact (Rat.cast_nonneg (K := ℝ)).2 hCalibrationRadius
    bias := none
  }
  have hActual : calibration.AdmissibleModulation actual := by
    simpa [calibration, AdmissibleRealization,
      FullStokesCalibrationSet.AdmissibleModulation] using hRealization.1
  have hBias : calibration.AdmissibleBias (0 : IdealSixAnalyzer.Measurement) := by
    simp [calibration, FullStokesCalibrationSet.AdmissibleBias]
  have hForwardRadiusEquality (channel : Fin 6) :
      FullStokesRobustSpecification.forwardErrorBound calibration
          certificate.realNoiseRadius certificate.truth.toReal channel =
        (certificate.forwardRadius : ℝ) := by
    simp [FullStokesRobustSpecification.forwardErrorBound,
      FullStokesRobustSpecification.coefficientPerturbationBound, calibration,
      realCalibrationRadius, realNoiseRadius,
      FullStokesCalibrationSet.biasRadius, forwardRadius,
      RationalStokes.fullL1, RationalStokes.toReal]
    simp only [← Rat.cast_abs]
    ring
  have hForward (channel : Fin 6) :
      |certificate.actualMeasurement actual noise channel -
          IdealSixAnalyzer.measure certificate.truth.toReal channel| ≤
        (certificate.forwardRadius : ℝ) := by
    have h := FullStokesRobustSpecification.forward_error_bound
      certificate.truth.toReal hActual hBias hRealization.2 channel
    rw [hForwardRadiusEquality channel] at h
    simpa [actualMeasurement, calibration,
      FullStokesRobustSpecification.nominalMeasurement,
      FullStokesCalibrationSet.nominalBias, IdealSixAnalyzer.measure] using h
  let perturbation : IdealSixAnalyzer.Measurement :=
    fun channel => certificate.actualMeasurement actual noise channel -
      IdealSixAnalyzer.measure certificate.truth.toReal channel
  have hPerturbation :
      IdealFullStokes.ComponentwiseBoundedNoise
        (certificate.forwardRadius : ℝ) perturbation := by
    intro channel
    simpa [perturbation] using hForward channel
  have hMeasurementEquality :
      IdealFullStokes.addNoise
          (IdealSixAnalyzer.measure certificate.truth.toReal) perturbation =
        certificate.actualMeasurement actual noise := by
    funext channel
    simp [IdealFullStokes.addNoise, perturbation]
  have h0Raw := IdealFullStokes.reconstruct_addNoise_s0_error
    certificate.truth.toReal perturbation hPerturbation
  have h1Raw := IdealFullStokes.reconstruct_addNoise_s1_error
    certificate.truth.toReal perturbation hPerturbation
  have h2Raw := IdealFullStokes.reconstruct_addNoise_s2_error
    certificate.truth.toReal perturbation hPerturbation
  have h3Raw := IdealFullStokes.reconstruct_addNoise_s3_error
    certificate.truth.toReal perturbation hPerturbation
  have hL1Raw := IdealFullStokes.reconstruct_addNoise_l1_error
    certificate.truth.toReal perturbation hPerturbation
  rw [hMeasurementEquality] at h0Raw h1Raw h2Raw h3Raw hL1Raw
  have hLInfClaimReal :
      2 * (certificate.forwardRadius : ℝ) ≤
        (certificate.reconstructionLInfUpper : ℝ) := by
    have hClaim :
        (2 * certificate.forwardRadius : ℚ) ≤
          certificate.reconstructionLInfUpper := by
      simpa [coordinateError] using hLInfClaim
    simpa using (Rat.cast_le (K := ℝ)).2 hClaim
  have hMeasurementClaimReal :
      (certificate.forwardRadius : ℝ) ≤
        (certificate.measurementEnclosureUpper : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).2 hMeasurementClaim
  have hL1ClaimReal :
      8 * (certificate.forwardRadius : ℝ) ≤
        (certificate.reconstructionL1Upper : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).2 hL1Claim
  have hIdealMeasurementCast (channel : Fin 6) :
      (fullStokesIdealMeasure certificate.truth channel : ℝ) =
        IdealSixAnalyzer.measure certificate.truth.toReal channel := by
    fin_cases channel <;>
      simp [fullStokesIdealMeasure, fullStokesIdealModulation,
        RationalStokes.fullCoordinates, RationalStokes.toReal,
        IdealSixAnalyzer.measure, IdealSixAnalyzer.modulation,
        FullStokesPolarimeter.measure, Stokes.fullCoordinates, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ]
  have hMeasurementInBox (channel : Fin 6) :
      (certificate.inputMeasurement channel).ContainsReal
        (certificate.actualMeasurement actual noise channel) := by
    rw [hInputBoxes channel]
    simpa [expectedInput, RationalInterval.ContainsReal,
      RationalInterval.centered, hIdealMeasurementCast channel] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mpr (hForward channel))
  have hOutput0 :
      (certificate.output 0).ContainsReal
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s0 := by
    rw [hOutputBoxes 0]
    simpa [expectedOutput, RationalInterval.ContainsReal,
      RationalInterval.centered, coordinateError, RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mpr h0Raw)
  have hOutput1 :
      (certificate.output 1).ContainsReal
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s1 := by
    rw [hOutputBoxes 1]
    simpa [expectedOutput, RationalInterval.ContainsReal,
      RationalInterval.centered, coordinateError, RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mpr h1Raw)
  have hOutput2 :
      (certificate.output 2).ContainsReal
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s2 := by
    rw [hOutputBoxes 2]
    simpa [expectedOutput, RationalInterval.ContainsReal,
      RationalInterval.centered, coordinateError, RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mpr h2Raw)
  have hOutput3 :
      (certificate.output 3).ContainsReal
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s3 := by
    rw [hOutputBoxes 3]
    simpa [expectedOutput, RationalInterval.ContainsReal,
      RationalInterval.centered, coordinateError, RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mpr h3Raw)
  exact {
    s0Error := h0Raw.trans hLInfClaimReal
    s1Error := h1Raw.trans hLInfClaimReal
    s2Error := h2Raw.trans hLInfClaimReal
    s3Error := h3Raw.trans hLInfClaimReal
    l1Error := hL1Raw.trans hL1ClaimReal
    measurementError := fun channel =>
      (hForward channel).trans hMeasurementClaimReal
    measurementInBox := hMeasurementInBox
    outputInBox := ⟨hOutput0, hOutput1, hOutput2, hOutput3⟩
  }

theorem Valid.exactRealGuarantee
    {certificate : FullStokesRobustReconstructionCertificate}
    (valid : certificate.Valid)
    (actual : FullStokesModulation (Fin 6))
    (noise : IdealSixAnalyzer.Measurement)
    (hRealization : certificate.AdmissibleRealization actual noise) :
    certificate.ExactRealGuarantee
      (certificate.actualMeasurement actual noise) := by
  rcases valid.2.2.1 with
    ⟨hCalibrationRadius, hNoiseRadius, _hPositive,
      _hCalibrationBoxes, _hNoiseBoxes, hInputBoxes, hOutputBoxes⟩
  rcases valid.2.2.2 with
    ⟨_hIntensity, _hMarginNonnegative, _hMargin,
      _hMeasurementNonnegative, hMeasurementClaim,
      _hLInfNonnegative, hLInfClaim, _hL1Nonnegative, hL1Claim⟩
  let calibration : FullStokesCalibrationSet := {
    nominal := IdealSixAnalyzer.modulation
    radius := certificate.realCalibrationRadius
    radius_nonnegative := by
      intro channel coefficient
      exact (Rat.cast_nonneg (K := ℝ)).2 hCalibrationRadius
    bias := none
  }
  have hActual : calibration.AdmissibleModulation actual := by
    simpa [calibration, AdmissibleRealization,
      FullStokesCalibrationSet.AdmissibleModulation] using hRealization.1
  have hBias : calibration.AdmissibleBias (0 : IdealSixAnalyzer.Measurement) := by
    simp [calibration, FullStokesCalibrationSet.AdmissibleBias]
  have hForwardRadiusEquality (channel : Fin 6) :
      FullStokesRobustSpecification.forwardErrorBound calibration
          certificate.realNoiseRadius certificate.truth.toReal channel =
        (certificate.forwardRadius : ℝ) := by
    simp [FullStokesRobustSpecification.forwardErrorBound,
      FullStokesRobustSpecification.coefficientPerturbationBound, calibration,
      realCalibrationRadius, realNoiseRadius,
      FullStokesCalibrationSet.biasRadius, forwardRadius,
      RationalStokes.fullL1, RationalStokes.toReal]
    simp only [← Rat.cast_abs]
    ring
  have hForward (channel : Fin 6) :
      |certificate.actualMeasurement actual noise channel -
          IdealSixAnalyzer.measure certificate.truth.toReal channel| ≤
        (certificate.forwardRadius : ℝ) := by
    have h := FullStokesRobustSpecification.forward_error_bound
      certificate.truth.toReal hActual hBias hRealization.2 channel
    rw [hForwardRadiusEquality channel] at h
    simpa [actualMeasurement, calibration,
      FullStokesRobustSpecification.nominalMeasurement,
      FullStokesCalibrationSet.nominalBias, IdealSixAnalyzer.measure] using h
  let perturbation : IdealSixAnalyzer.Measurement :=
    fun channel => certificate.actualMeasurement actual noise channel -
      IdealSixAnalyzer.measure certificate.truth.toReal channel
  have hPerturbation :
      IdealFullStokes.ComponentwiseBoundedNoise
        (certificate.forwardRadius : ℝ) perturbation := by
    intro channel
    simpa [perturbation] using hForward channel
  have hMeasurementEquality :
      IdealFullStokes.addNoise
          (IdealSixAnalyzer.measure certificate.truth.toReal) perturbation =
        certificate.actualMeasurement actual noise := by
    funext channel
    simp [IdealFullStokes.addNoise, perturbation]
  have h0Raw := IdealFullStokes.reconstruct_addNoise_s0_error
    certificate.truth.toReal perturbation hPerturbation
  have h1Raw := IdealFullStokes.reconstruct_addNoise_s1_error
    certificate.truth.toReal perturbation hPerturbation
  have h2Raw := IdealFullStokes.reconstruct_addNoise_s2_error
    certificate.truth.toReal perturbation hPerturbation
  have h3Raw := IdealFullStokes.reconstruct_addNoise_s3_error
    certificate.truth.toReal perturbation hPerturbation
  have hL1Raw := IdealFullStokes.reconstruct_addNoise_l1_error
    certificate.truth.toReal perturbation hPerturbation
  rw [hMeasurementEquality] at h0Raw h1Raw h2Raw h3Raw hL1Raw
  have hLInfClaimReal :
      2 * (certificate.forwardRadius : ℝ) ≤
        (certificate.reconstructionLInfUpper : ℝ) := by
    have hClaim :
        (2 * certificate.forwardRadius : ℚ) ≤
          certificate.reconstructionLInfUpper := by
      simpa [coordinateError] using hLInfClaim
    simpa using (Rat.cast_le (K := ℝ)).2 hClaim
  have hMeasurementClaimReal :
      (certificate.forwardRadius : ℝ) ≤
        (certificate.measurementEnclosureUpper : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).2 hMeasurementClaim
  have hL1ClaimReal :
      8 * (certificate.forwardRadius : ℝ) ≤
        (certificate.reconstructionL1Upper : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).2 hL1Claim
  have hIdealMeasurementCast (channel : Fin 6) :
      (fullStokesIdealMeasure certificate.truth channel : ℝ) =
        IdealSixAnalyzer.measure certificate.truth.toReal channel := by
    fin_cases channel <;>
      simp [fullStokesIdealMeasure, fullStokesIdealModulation,
        RationalStokes.fullCoordinates, RationalStokes.toReal,
        IdealSixAnalyzer.measure, IdealSixAnalyzer.modulation,
        FullStokesPolarimeter.measure, Stokes.fullCoordinates, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ]
  have hMeasurementInBox (channel : Fin 6) :
      (certificate.inputMeasurement channel).ContainsReal
        (certificate.actualMeasurement actual noise channel) := by
    rw [hInputBoxes channel]
    simpa [expectedInput, RationalInterval.ContainsReal,
      RationalInterval.centered, hIdealMeasurementCast channel] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mpr (hForward channel))
  have hOutput0 :
      (certificate.output 0).ContainsReal
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s0 := by
    rw [hOutputBoxes 0]
    simpa [expectedOutput, RationalInterval.ContainsReal,
      RationalInterval.centered, coordinateError, RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mpr h0Raw)
  have hOutput1 :
      (certificate.output 1).ContainsReal
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s1 := by
    rw [hOutputBoxes 1]
    simpa [expectedOutput, RationalInterval.ContainsReal,
      RationalInterval.centered, coordinateError, RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mpr h1Raw)
  have hOutput2 :
      (certificate.output 2).ContainsReal
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s2 := by
    rw [hOutputBoxes 2]
    simpa [expectedOutput, RationalInterval.ContainsReal,
      RationalInterval.centered, coordinateError, RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mpr h2Raw)
  have hOutput3 :
      (certificate.output 3).ContainsReal
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)).s3 := by
    rw [hOutputBoxes 3]
    simpa [expectedOutput, RationalInterval.ContainsReal,
      RationalInterval.centered, coordinateError, RationalStokes.toReal] using
      (Interval.mem_Icc_sub_add_iff_abs_sub_le.mpr h3Raw)
  have hOutputInBox :
      RealStokesInBox
        (IdealFullStokes.reconstruct
          (certificate.actualMeasurement actual noise)) certificate.output :=
    ⟨hOutput0, hOutput1, hOutput2, hOutput3⟩
  exact {
    s0Error := h0Raw.trans hLInfClaimReal
    s1Error := h1Raw.trans hLInfClaimReal
    s2Error := h2Raw.trans hLInfClaimReal
    s3Error := h3Raw.trans hLInfClaimReal
    l1Error := hL1Raw.trans hL1ClaimReal
    measurementError := fun channel =>
      (hForward channel).trans hMeasurementClaimReal
    measurementInBox := hMeasurementInBox
    outputInBox := hOutputInBox
    outputPhysical := valid.outputBoxPhysicalReal hOutputInBox
  }

end FullStokesRobustReconstructionCertificate

namespace FullStokesRobustCertificateChecker

theorem check_exactRealGuarantee
    {certificate : FullStokesRobustReconstructionCertificate}
    (hCheck : check certificate = true)
    (actual : FullStokesModulation (Fin 6))
    (noise : IdealSixAnalyzer.Measurement)
    (hRealization : certificate.AdmissibleRealization actual noise) :
    certificate.ExactRealGuarantee
      (certificate.actualMeasurement actual noise) :=
  (check_sound hCheck).exactRealGuarantee actual noise hRealization

end FullStokesRobustCertificateChecker

end Verification

end LeanPolar
