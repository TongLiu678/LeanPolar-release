module

public import LeanPolar.Instrument.IdealSixAnalyzer
public import LeanPolar.Instrument.Interval

/-!
# Coefficient-level uncertainty for a six-state full-Stokes polarimeter

All `6×4` modulation coefficients may vary independently.  This deliberately
models calibrated coefficient intervals rather than claiming an ideal
quarter-wave-plate parameterization.
-/

@[expose] public section

namespace LeanPolar

/-- Nominal and componentwise-radius bounds for an additive six-channel bias. -/
structure FullStokesBiasBounds where
  nominal : IdealSixAnalyzer.Measurement
  radius : IdealSixAnalyzer.Measurement
  radius_nonnegative : ∀ channel, 0 ≤ radius channel

namespace FullStokesBiasBounds

/-- A six-channel bias lies in the supplied centered intervals. -/
def Admissible (bounds : FullStokesBiasBounds)
    (value : IdealSixAnalyzer.Measurement) : Prop :=
  Interval.ComponentwiseRadius bounds.nominal bounds.radius value

end FullStokesBiasBounds

/-- Coefficient-level uncertainty set for a six-state full-Stokes instrument. -/
structure FullStokesCalibrationSet where
  nominal : FullStokesModulation (Fin 6)
  radius : FullStokesModulation (Fin 6)
  radius_nonnegative : ∀ channel coefficient, 0 ≤ radius channel coefficient
  bias : Option FullStokesBiasBounds := none

namespace FullStokesCalibrationSet

def AdmissibleModulation (calibration : FullStokesCalibrationSet)
    (actual : FullStokesModulation (Fin 6)) : Prop :=
  Interval.MatrixComponentwiseRadius calibration.nominal calibration.radius actual

def nominalBias (calibration : FullStokesCalibrationSet) :
    IdealSixAnalyzer.Measurement :=
  match calibration.bias with
  | none => 0
  | some bounds => bounds.nominal

def biasRadius (calibration : FullStokesCalibrationSet) :
    IdealSixAnalyzer.Measurement :=
  match calibration.bias with
  | none => 0
  | some bounds => bounds.radius

def AdmissibleBias (calibration : FullStokesCalibrationSet)
    (actual : IdealSixAnalyzer.Measurement) : Prop :=
  match calibration.bias with
  | none => actual = 0
  | some bounds => bounds.Admissible actual

theorem biasRadius_nonnegative (calibration : FullStokesCalibrationSet)
    (channel : Fin 6) : 0 ≤ calibration.biasRadius channel := by
  cases hBias : calibration.bias with
  | none => simp [biasRadius, hBias]
  | some bounds =>
      simpa [biasRadius, hBias] using bounds.radius_nonnegative channel

theorem admissibleModulation_abs_sub_le
    {calibration : FullStokesCalibrationSet}
    {actual : FullStokesModulation (Fin 6)}
    (hActual : calibration.AdmissibleModulation actual)
    (channel : Fin 6) (coefficient : Fin 4) :
    |actual channel coefficient - calibration.nominal channel coefficient| ≤
      calibration.radius channel coefficient :=
  hActual.abs_sub_le channel coefficient

theorem admissibleBias_abs_sub_le {calibration : FullStokesCalibrationSet}
    {actual : IdealSixAnalyzer.Measurement}
    (hActual : calibration.AdmissibleBias actual) (channel : Fin 6) :
    |actual channel - calibration.nominalBias channel| ≤
      calibration.biasRadius channel := by
  cases hBias : calibration.bias with
  | none =>
      simp [AdmissibleBias, nominalBias, biasRadius, hBias] at hActual ⊢
      exact congrFun hActual channel
  | some bounds =>
      have hCentered : bounds.Admissible actual := by
        simpa [AdmissibleBias, hBias] using hActual
      simpa [nominalBias, biasRadius, hBias] using hCentered.abs_sub_le channel

end FullStokesCalibrationSet

end LeanPolar
