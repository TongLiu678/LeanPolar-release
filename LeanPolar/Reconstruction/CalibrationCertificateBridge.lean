module

public import LeanPolar.Verification.FullStokesRobustSoundness
import Mathlib.Tactic.Ring

/-!
# Calibration-interval bridge for full-Stokes certificates

The calibration model stores componentwise coefficient and noise radii, while
the proof-carrying full-Stokes certificate deliberately uses a scalar radius
for a compact serialized schema.  This file proves the refinement step between
the two interfaces.  The bridge is exact-real and symbolic: it does not claim
that a laboratory calibration has been measured, and it does not model
floating-point execution.
-/

@[expose] public section

namespace LeanPolar

namespace FullStokesCalibrationSet

open Verification

/-! ## Scalar envelopes for componentwise calibration intervals -/

def UniformRadiusBound (calibration : FullStokesCalibrationSet)
    (radius : ℝ) : Prop :=
  0 ≤ radius ∧
    ∀ channel coefficient, calibration.radius channel coefficient ≤ radius

def uniformForwardErrorBound (radius : ℝ)
    (noiseRadius : IdealSixAnalyzer.Measurement) (s : Stokes)
    (channel : Fin 6) : ℝ :=
  radius * (|s.s0| + |s.s1| + |s.s2| + |s.s3|) + noiseRadius channel

theorem coefficientPerturbationBound_le_uniform
    {calibration : FullStokesCalibrationSet} {radius : ℝ}
    (hRadius : calibration.UniformRadiusBound radius) (s : Stokes)
    (channel : Fin 6) :
    FullStokesRobustSpecification.coefficientPerturbationBound
        calibration s channel ≤
      radius * (|s.s0| + |s.s1| + |s.s2| + |s.s3|) := by
  have h0 := mul_le_mul_of_nonneg_right (hRadius.2 channel 0)
    (abs_nonneg s.s0)
  have h1 := mul_le_mul_of_nonneg_right (hRadius.2 channel 1)
    (abs_nonneg s.s1)
  have h2 := mul_le_mul_of_nonneg_right (hRadius.2 channel 2)
    (abs_nonneg s.s2)
  have h3 := mul_le_mul_of_nonneg_right (hRadius.2 channel 3)
    (abs_nonneg s.s3)
  dsimp [FullStokesRobustSpecification.coefficientPerturbationBound]
  calc
    calibration.radius channel 0 * |s.s0| +
        calibration.radius channel 1 * |s.s1| +
        calibration.radius channel 2 * |s.s2| +
        calibration.radius channel 3 * |s.s3| ≤
      radius * |s.s0| + radius * |s.s1| +
        radius * |s.s2| + radius * |s.s3| := by
          exact add_le_add (add_le_add (add_le_add h0 h1) h2) h3
    _ = radius * (|s.s0| + |s.s1| + |s.s2| + |s.s3|) := by ring

theorem forward_error_bound_of_uniformRadius
    {calibration : FullStokesCalibrationSet} {radius : ℝ}
    (hRadius : calibration.UniformRadiusBound radius)
    (hNoBias : calibration.bias = none)
    {actual : FullStokesModulation (Fin 6)}
    {noise noiseRadius : IdealSixAnalyzer.Measurement} (s : Stokes)
    (hActual : calibration.AdmissibleModulation actual)
    (hNoise : Interval.ComponentwiseRadius 0 noiseRadius noise)
    (channel : Fin 6) :
    |FullStokesRobustSpecification.synthesize actual 0 noise s channel -
        FullStokesRobustSpecification.nominalMeasurement calibration s channel| ≤
      uniformForwardErrorBound radius noiseRadius s channel := by
  have hBase := FullStokesRobustSpecification.forward_error_bound
    (calibration := calibration) s hActual
    (by
      rw [FullStokesCalibrationSet.AdmissibleBias, hNoBias]) hNoise channel
  have hCoeff := coefficientPerturbationBound_le_uniform hRadius s channel
  have hBiasRadius : calibration.biasRadius channel = 0 := by
    simp [FullStokesCalibrationSet.biasRadius, hNoBias]
  calc
    |FullStokesRobustSpecification.synthesize actual 0 noise s channel -
        FullStokesRobustSpecification.nominalMeasurement calibration s channel| ≤
      FullStokesRobustSpecification.forwardErrorBound
        calibration noiseRadius s channel := hBase
    _ ≤ uniformForwardErrorBound radius noiseRadius s channel := by
      dsimp [FullStokesRobustSpecification.forwardErrorBound,
        uniformForwardErrorBound]
      rw [hBiasRadius]
      simpa using add_le_add_right hCoeff (noiseRadius channel)

/-! ## Refinement into the serialized Paper-A realization predicate -/

theorem admissibleRealization_of_certificateRadius
    {certificate :
      Verification.FullStokesRobustReconstructionCertificate}
    {calibration : FullStokesCalibrationSet}
    (hNominal : calibration.nominal = IdealSixAnalyzer.modulation)
    (hRadius : ∀ channel coefficient,
      calibration.radius channel coefficient ≤
        (certificate.calibrationRadius : ℝ))
    (hNoBias : calibration.bias = none)
    {actual : FullStokesModulation (Fin 6)}
    {noise : IdealSixAnalyzer.Measurement}
    (hActual : calibration.AdmissibleModulation actual)
    (hNoise : Interval.ComponentwiseRadius 0
      (fun _channel => (certificate.noiseRadius : ℝ)) noise) :
    Verification.FullStokesRobustReconstructionCertificate.AdmissibleRealization
      certificate actual noise := by
  constructor
  · intro channel coefficient
    rw [Interval.mem_Icc_sub_add_iff_abs_sub_le]
    have hAbs := calibration.admissibleModulation_abs_sub_le
      hActual channel coefficient
    rw [hNominal] at hAbs
    exact hAbs.trans (hRadius channel coefficient)
  · change Interval.ComponentwiseRadius 0
      (fun _channel => (certificate.noiseRadius : ℝ)) noise
    exact hNoise

theorem exactRealGuarantee_of_certificateRadius
    {certificate :
      Verification.FullStokesRobustReconstructionCertificate}
    (hValid : certificate.Valid)
    {calibration : FullStokesCalibrationSet}
    (hNominal : calibration.nominal = IdealSixAnalyzer.modulation)
    (hRadius : ∀ channel coefficient,
      calibration.radius channel coefficient ≤
        (certificate.calibrationRadius : ℝ))
    (hNoBias : calibration.bias = none)
    {actual : FullStokesModulation (Fin 6)}
    {noise : IdealSixAnalyzer.Measurement}
    (hActual : calibration.AdmissibleModulation actual)
    (hNoise : Interval.ComponentwiseRadius 0
      (fun _channel => (certificate.noiseRadius : ℝ)) noise) :
    certificate.ExactRealGuarantee
      (certificate.actualMeasurement actual noise) :=
  hValid.exactRealGuarantee actual noise
    (admissibleRealization_of_certificateRadius hNominal hRadius hNoBias
      hActual hNoise)

end FullStokesCalibrationSet

end LeanPolar
