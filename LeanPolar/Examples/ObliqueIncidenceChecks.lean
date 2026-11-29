module

public import LeanPolar.Maxwell.ObliqueIncidence
import Mathlib.Tactic.NormNum

/-! Exact checks for the generic oblique-interface and TE/TM Fresnel algebra. -/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge
namespace ObliqueInterface

def sampleData : ObliqueSnellData where
  n₁ := 1
  n₂ := 2
  sin₁ := 0
  sin₂ := 0
  cos₁ := 1
  cos₂ := 1
  n₁_pos := by norm_num
  n₂_pos := by norm_num
  cos₁_pos := by norm_num
  cos₂_pos := by norm_num
  snell := by norm_num

example : teAdmittance sampleData 0 = 1 := by
  norm_num [teAdmittance, sampleData]

example : teAdmittance sampleData 1 = 2 := by
  norm_num [teAdmittance, sampleData]

example : tmAdmittance sampleData 0 = 1 := by
  norm_num [tmAdmittance, sampleData]

example : tmAdmittance sampleData 1 = 2 := by
  norm_num [tmAdmittance, sampleData]

example : reflectionCoefficient (teAdmittance sampleData 0)
      (teAdmittance sampleData 1) = (-1 / 3 : ℝ) := by
  norm_num [reflectionCoefficient, teAdmittance, sampleData]

example : reflectionCoefficient (tmAdmittance sampleData 0)
      (tmAdmittance sampleData 1) = (-1 / 3 : ℝ) := by
  norm_num [reflectionCoefficient, tmAdmittance, sampleData]

example :
    reflectionCoefficient (teAdmittance sampleData 0) (teAdmittance sampleData 1) ^ 2 +
        (teAdmittance sampleData 1 / teAdmittance sampleData 0) *
          transmissionCoefficient (teAdmittance sampleData 0) (teAdmittance sampleData 1) ^ 2 = 1 := by
  simpa using te_power_conservation sampleData

example :
    reflectionCoefficient (tmAdmittance sampleData 0) (tmAdmittance sampleData 1) ^ 2 +
        (tmAdmittance sampleData 1 / tmAdmittance sampleData 0) *
          transmissionCoefficient (tmAdmittance sampleData 0) (tmAdmittance sampleData 1) ^ 2 = 1 := by
  simpa using tm_power_conservation sampleData

end ObliqueInterface
end MaxwellBridge
end LeanPolar
