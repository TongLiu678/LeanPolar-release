module

public import LeanPolar.Reconstruction.CalibrationCertificateBridge
public import LeanPolar.Examples.FullStokesRobustCertificateChecks
public meta import LeanPolar.Examples.FullStokesRobustCertificateChecks

@[expose] public section

namespace LeanPolar

open Verification

namespace CalibrationCertificateBridgeChecks

noncomputable def calibration : FullStokesCalibrationSet := {
  nominal := IdealSixAnalyzer.modulation
  radius := fun _ _ => (1 / (10000 : ℝ))
  radius_nonnegative := by
    intro channel coefficient
    positivity
  bias := none
}

noncomputable def actual : FullStokesModulation (Fin 6) :=
  IdealSixAnalyzer.modulation

def noise : IdealSixAnalyzer.Measurement := fun _ => 0

example :
    FullStokesCalibrationSet.UniformRadiusBound calibration
      (1 / (10000 : ℝ)) := by
  constructor
  · positivity
  · intro channel coefficient
    exact le_rfl

example :
    FullStokesCalibrationSet.AdmissibleModulation calibration actual := by
  intro channel coefficient
  simp [calibration, actual, Interval.mem_Icc_sub_add_iff_abs_sub_le]

example :
    circularInteriorRobustCertificate.ExactRealGuarantee
      (circularInteriorRobustCertificate.actualMeasurement actual noise) := by
  apply FullStokesCalibrationSet.exactRealGuarantee_of_certificateRadius
    (certificate := circularInteriorRobustCertificate)
    (calibration := calibration)
    (actual := actual)
    (noise := noise)
  · native_decide
  · rfl
  · intro channel coefficient
    norm_num [circularInteriorRobustCertificate, circularCalibrationRadius, calibration]
  · rfl
  · intro channel coefficient
    simp [calibration, actual, Interval.mem_Icc_sub_add_iff_abs_sub_le]
  · intro channel
    norm_num [noise, circularInteriorRobustCertificate, circularNoiseRadius] <;> positivity

end CalibrationCertificateBridgeChecks

end LeanPolar
