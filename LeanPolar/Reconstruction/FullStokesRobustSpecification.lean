module

public import LeanPolar.Instrument.FullStokesCalibrationSet
import Mathlib.Tactic.Ring

/-!
# Robust forward specification for six-state full-Stokes measurements

The bounds include all four Stokes coordinates.  In particular, perturbations
in the fourth modulation column contribute proportionally to `|S₃|`.
-/

@[expose] public section

namespace LeanPolar

namespace FullStokesRobustSpecification

def synthesize (modulation : FullStokesModulation (Fin 6))
    (bias noise : IdealSixAnalyzer.Measurement) (s : Stokes) :
    IdealSixAnalyzer.Measurement :=
  fun channel =>
    FullStokesPolarimeter.measure modulation s channel + bias channel + noise channel

def nominalMeasurement (calibration : FullStokesCalibrationSet) (s : Stokes) :
    IdealSixAnalyzer.Measurement :=
  fun channel =>
    FullStokesPolarimeter.measure calibration.nominal s channel +
      calibration.nominalBias channel

def AdmissibleNoise (noiseRadius noise : IdealSixAnalyzer.Measurement) : Prop :=
  Interval.ComponentwiseRadius 0 noiseRadius noise

def RobustMeasurementRelation (calibration : FullStokesCalibrationSet)
    (noiseRadius : IdealSixAnalyzer.Measurement) (s : Stokes)
    (center tolerance : IdealSixAnalyzer.Measurement) : Prop :=
  (∀ channel, 0 ≤ noiseRadius channel) ∧
    ∀ modulation bias noise,
      calibration.AdmissibleModulation modulation →
      calibration.AdmissibleBias bias →
      AdmissibleNoise noiseRadius noise →
      ∀ channel,
        |center channel - synthesize modulation bias noise s channel| ≤
          tolerance channel

theorem measure_sub_measure_eq
    (actual nominal : FullStokesModulation (Fin 6)) (s : Stokes)
    (channel : Fin 6) :
    FullStokesPolarimeter.measure actual s channel -
        FullStokesPolarimeter.measure nominal s channel =
      (actual channel 0 - nominal channel 0) * s.s0 +
      (actual channel 1 - nominal channel 1) * s.s1 +
      (actual channel 2 - nominal channel 2) * s.s2 +
      (actual channel 3 - nominal channel 3) * s.s3 := by
  simp [FullStokesPolarimeter.measure, Stokes.fullCoordinates, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]
  ring

def coefficientPerturbationBound (calibration : FullStokesCalibrationSet)
    (s : Stokes) (channel : Fin 6) : ℝ :=
  calibration.radius channel 0 * |s.s0| +
    calibration.radius channel 1 * |s.s1| +
    calibration.radius channel 2 * |s.s2| +
    calibration.radius channel 3 * |s.s3|

def forwardErrorBound (calibration : FullStokesCalibrationSet)
    (noiseRadius : IdealSixAnalyzer.Measurement) (s : Stokes)
    (channel : Fin 6) : ℝ :=
  coefficientPerturbationBound calibration s channel +
    calibration.biasRadius channel + noiseRadius channel

theorem forward_error_bound {calibration : FullStokesCalibrationSet}
    {actual : FullStokesModulation (Fin 6)}
    {bias noise noiseRadius : IdealSixAnalyzer.Measurement} (s : Stokes)
    (hActual : calibration.AdmissibleModulation actual)
    (hBias : calibration.AdmissibleBias bias)
    (hNoise : Interval.ComponentwiseRadius 0 noiseRadius noise)
    (channel : Fin 6) :
    |synthesize actual bias noise s channel -
        nominalMeasurement calibration s channel| ≤
      forwardErrorBound calibration noiseRadius s channel := by
  have h0 := calibration.admissibleModulation_abs_sub_le hActual channel 0
  have h1 := calibration.admissibleModulation_abs_sub_le hActual channel 1
  have h2 := calibration.admissibleModulation_abs_sub_le hActual channel 2
  have h3 := calibration.admissibleModulation_abs_sub_le hActual channel 3
  have ht0 :
      |(actual channel 0 - calibration.nominal channel 0) * s.s0| ≤
        calibration.radius channel 0 * |s.s0| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
  have ht1 :
      |(actual channel 1 - calibration.nominal channel 1) * s.s1| ≤
        calibration.radius channel 1 * |s.s1| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have ht2 :
      |(actual channel 2 - calibration.nominal channel 2) * s.s2| ≤
        calibration.radius channel 2 * |s.s2| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have ht3 :
      |(actual channel 3 - calibration.nominal channel 3) * s.s3| ≤
        calibration.radius channel 3 * |s.s3| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  have hModulation :
      |FullStokesPolarimeter.measure actual s channel -
          FullStokesPolarimeter.measure calibration.nominal s channel| ≤
        coefficientPerturbationBound calibration s channel := by
    rw [measure_sub_measure_eq]
    calc
      |(actual channel 0 - calibration.nominal channel 0) * s.s0 +
          (actual channel 1 - calibration.nominal channel 1) * s.s1 +
          (actual channel 2 - calibration.nominal channel 2) * s.s2 +
          (actual channel 3 - calibration.nominal channel 3) * s.s3| ≤
          |(actual channel 0 - calibration.nominal channel 0) * s.s0 +
            (actual channel 1 - calibration.nominal channel 1) * s.s1 +
            (actual channel 2 - calibration.nominal channel 2) * s.s2| +
          |(actual channel 3 - calibration.nominal channel 3) * s.s3| :=
        abs_add_le _ _
      _ ≤
          (|(actual channel 0 - calibration.nominal channel 0) * s.s0 +
              (actual channel 1 - calibration.nominal channel 1) * s.s1| +
            |(actual channel 2 - calibration.nominal channel 2) * s.s2|) +
          |(actual channel 3 - calibration.nominal channel 3) * s.s3| :=
        add_le_add (abs_add_le _ _) (le_refl _)
      _ ≤
          ((|(actual channel 0 - calibration.nominal channel 0) * s.s0| +
              |(actual channel 1 - calibration.nominal channel 1) * s.s1|) +
            |(actual channel 2 - calibration.nominal channel 2) * s.s2|) +
          |(actual channel 3 - calibration.nominal channel 3) * s.s3| :=
        add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)
      _ ≤ coefficientPerturbationBound calibration s channel := by
        exact add_le_add (add_le_add (add_le_add ht0 ht1) ht2) ht3
  have hBiasBound := calibration.admissibleBias_abs_sub_le hBias channel
  have hNoiseBound : |noise channel| ≤ noiseRadius channel := by
    simpa [AdmissibleNoise] using hNoise.abs_sub_le channel
  have hAlgebra :
      synthesize actual bias noise s channel -
          nominalMeasurement calibration s channel =
        (FullStokesPolarimeter.measure actual s channel -
          FullStokesPolarimeter.measure calibration.nominal s channel) +
        (bias channel - calibration.nominalBias channel) + noise channel := by
    simp [synthesize, nominalMeasurement]
    ring
  rw [hAlgebra]
  calc
    |(FullStokesPolarimeter.measure actual s channel -
          FullStokesPolarimeter.measure calibration.nominal s channel) +
        (bias channel - calibration.nominalBias channel) + noise channel| ≤
        |(FullStokesPolarimeter.measure actual s channel -
            FullStokesPolarimeter.measure calibration.nominal s channel) +
          (bias channel - calibration.nominalBias channel)| + |noise channel| :=
      abs_add_le _ _
    _ ≤
        (|FullStokesPolarimeter.measure actual s channel -
            FullStokesPolarimeter.measure calibration.nominal s channel| +
          |bias channel - calibration.nominalBias channel|) + |noise channel| :=
      add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ forwardErrorBound calibration noiseRadius s channel := by
      exact add_le_add (add_le_add hModulation hBiasBound) hNoiseBound

theorem nominalMeasurement_robust (calibration : FullStokesCalibrationSet)
    (noiseRadius : IdealSixAnalyzer.Measurement) (s : Stokes)
    (hNoiseRadius : ∀ channel, 0 ≤ noiseRadius channel) :
    RobustMeasurementRelation calibration noiseRadius s
      (nominalMeasurement calibration s)
      (forwardErrorBound calibration noiseRadius s) := by
  constructor
  · exact hNoiseRadius
  intro modulation bias noise hModulation hBias hNoise channel
  rw [abs_sub_comm]
  exact forward_error_bound s hModulation hBias hNoise channel

end FullStokesRobustSpecification

end LeanPolar
