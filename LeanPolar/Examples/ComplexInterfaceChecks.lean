module

public import LeanPolar.Maxwell.ComplexInterface
import Mathlib.Tactic.NormNum

/-! Exact checks for the complex-admittance absorptive-interface layer. -/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge
namespace ComplexAdmittanceInterface

def absorbingAdmittance : ℂ := 2 + Complex.I

example : (absorbingAdmittance : ℂ).re = 2 := by
  norm_num [absorbingAdmittance]

example : reflectionCoefficient 1 absorbingAdmittance =
    (-1 - Complex.I) / (3 + Complex.I) := by
  norm_num [reflectionCoefficient, absorbingAdmittance] <;> ring

example :
    Complex.normSq (reflectionCoefficient 1 absorbingAdmittance) +
        (absorbingAdmittance.re / 1) *
          Complex.normSq (transmissionCoefficient 1 absorbingAdmittance) = 1 := by
  simpa [absorbingAdmittance] using
    (complex_power_balance (y₁ := 1) (y₂ := absorbingAdmittance)
      (by norm_num) (by norm_num [absorbingAdmittance]))

example :
    let f := fields 1 absorbingAdmittance (1 : ℂ)
    f.incidentE + f.reflectedE = f.transmittedE := by
  simpa using
    (fields_electric_continuity (y₁ := 1) (y₂ := absorbingAdmittance)
      (incident := (1 : ℂ)) (by norm_num) (by norm_num [absorbingAdmittance]))

example :
    let f := fields 1 absorbingAdmittance (1 : ℂ)
    f.incidentH + f.reflectedH = f.transmittedH := by
  simpa using
    (fields_magnetic_continuity (y₁ := 1) (y₂ := absorbingAdmittance)
      (incident := (1 : ℂ)) (by norm_num) (by norm_num [absorbingAdmittance]))

example :
    0 ≤ powerFlux absorbingAdmittance (1 : ℂ) := by
  exact passive_powerFlux_nonnegative (by norm_num [absorbingAdmittance])

end ComplexAdmittanceInterface
end MaxwellBridge
end LeanPolar
