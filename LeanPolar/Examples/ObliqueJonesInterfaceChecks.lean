module

public import LeanPolar.Maxwell.ObliqueJonesInterface
public import LeanPolar.Examples.ObliqueIncidenceChecks

/-! Regression examples for the TE/TM Jones lift of the oblique interface. -/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge
namespace ObliqueInterface

example (psi : JonesVec) :
    Matrix.mulVec (jonesReflection sampleData) psi =
      ![((-1 / 3 : ℝ) : ℂ) * psi 0, ((-1 / 3 : ℝ) : ℂ) * psi 1] := by
  convert jonesReflection_mulVec sampleData psi using 1 <;>
    norm_num [sampleData, teAdmittance, tmAdmittance, reflectionCoefficient]

example (psi : JonesVec) :
    Matrix.mulVec (jonesTransmission sampleData) psi =
      ![((2 : ℝ) : ℂ) / 3 * psi 0, ((2 : ℝ) : ℂ) / 3 * psi 1] := by
  convert jonesTransmission_mulVec sampleData psi using 1 <;>
    norm_num [sampleData, teAdmittance, tmAdmittance, transmissionCoefficient]

example (psi : JonesVec) :
    reflectedPower sampleData psi + transmittedPower sampleData psi =
      incidentPower sampleData psi := by
  exact jones_interface_power_conservation sampleData psi

end ObliqueInterface
end MaxwellBridge
end LeanPolar
