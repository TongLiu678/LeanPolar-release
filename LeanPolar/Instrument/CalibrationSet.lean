module

public import LeanPolar.Instrument.Interval

/-!
# Coefficient-level calibration uncertainty

Each modulation coefficient is represented by a nominal value and a
nonnegative radius.  Additive bias bounds are optional: `none` means the model
assumes exactly zero bias, while `some bounds` supplies a nominal bias and
componentwise radii.
-/

@[expose] public section

namespace LeanPolar

/-- Nominal and componentwise-radius bounds for an additive four-channel bias. -/
structure CenteredMeasurementBounds where
  nominal : LinearMeasurement
  radius : LinearMeasurement
  radius_nonnegative : ∀ channel, 0 ≤ radius channel

namespace CenteredMeasurementBounds

/-- A four-channel value lies within the supplied centered bias intervals. -/
def Admissible (bounds : CenteredMeasurementBounds)
    (value : LinearMeasurement) : Prop :=
  Interval.ComponentwiseRadius bounds.nominal bounds.radius value

end CenteredMeasurementBounds

/-- Coefficient-level uncertainty set for one linear-Stokes polarimeter. -/
structure CalibrationSet where
  nominal : LinearModulation
  radius : LinearModulation
  radius_nonnegative : ∀ channel coefficient, 0 ≤ radius channel coefficient
  bias : Option CenteredMeasurementBounds := none

namespace CalibrationSet

/-- A modulation matrix lies in every nominal-plus/minus-radius interval. -/
def AdmissibleModulation (calibration : CalibrationSet)
    (actual : LinearModulation) : Prop :=
  Interval.MatrixComponentwiseRadius calibration.nominal calibration.radius actual

/-- Nominal additive bias; it is zero when no bias model was supplied. -/
def nominalBias (calibration : CalibrationSet) : LinearMeasurement :=
  match calibration.bias with
  | none => 0
  | some bounds => bounds.nominal

/-- Additive-bias radius; it is zero when no bias model was supplied. -/
def biasRadius (calibration : CalibrationSet) : LinearMeasurement :=
  match calibration.bias with
  | none => 0
  | some bounds => bounds.radius

/-- A bias is exactly zero when no bias model is present, and otherwise lies
within the supplied centered componentwise intervals. -/
def AdmissibleBias (calibration : CalibrationSet)
    (actual : LinearMeasurement) : Prop :=
  match calibration.bias with
  | none => actual = 0
  | some bounds => bounds.Admissible actual

/-- Every exported bias radius is nonnegative, including the zero-radius
no-bias case. -/
theorem biasRadius_nonnegative (calibration : CalibrationSet) (channel : Fin 4) :
    0 ≤ calibration.biasRadius channel := by
  cases hBias : calibration.bias with
  | none => simp [biasRadius, hBias]
  | some bounds =>
      simpa [biasRadius, hBias] using bounds.radius_nonnegative channel

/-- Admissible modulation coefficients satisfy their absolute deviation
bounds. -/
theorem admissibleModulation_abs_sub_le {calibration : CalibrationSet}
    {actual : LinearModulation} (hActual : calibration.AdmissibleModulation actual)
    (channel : Fin 4) (coefficient : Fin 3) :
    |actual channel coefficient - calibration.nominal channel coefficient| ≤
      calibration.radius channel coefficient :=
  hActual.abs_sub_le channel coefficient

/-- Admissible additive biases satisfy their absolute deviation bounds from
the exported nominal bias. -/
theorem admissibleBias_abs_sub_le {calibration : CalibrationSet}
    {actual : LinearMeasurement} (hActual : calibration.AdmissibleBias actual)
    (channel : Fin 4) :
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

end CalibrationSet

end LeanPolar
