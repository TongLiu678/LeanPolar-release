module

public import LeanPolar.Maxwell.NormalIncidence
import Mathlib.Tactic.NormNum

/-! Small exact checks for the normal-incidence interface bridge. -/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

example : normalReflectionCoefficient 1 2 = (1 / 3 : ℝ) := by
  norm_num [normalReflectionCoefficient]

example : normalTransmissionCoefficient 1 2 = (4 / 3 : ℝ) := by
  norm_num [normalTransmissionCoefficient]

example :
    normalReflectionCoefficient 1 2 ^ 2 +
        ((1 : ℝ) / 2) * normalTransmissionCoefficient 1 2 ^ 2 = 1 := by
  norm_num [normalReflectionCoefficient, normalTransmissionCoefficient]

example :
    let fields := normalIncidenceFields 1 2 (1 : ℂ)
    fields.incidentE + fields.reflectedE = fields.transmittedE := by
  simpa using
    (normalIncidenceFields_electric_continuity
      (z₁ := 1) (z₂ := 2) (incident := (1 : ℂ)) (by norm_num) (by norm_num))

example :
    let fields := normalIncidenceFields 1 2 (1 : ℂ)
    fields.incidentH + fields.reflectedH = fields.transmittedH := by
  simpa using
    (normalIncidenceFields_magnetic_continuity
      (z₁ := 1) (z₂ := 2) (incident := (1 : ℂ)) (by norm_num) (by norm_num))

end MaxwellBridge
end LeanPolar
