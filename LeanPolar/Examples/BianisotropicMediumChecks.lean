module

public import LeanPolar.Maxwell.BianisotropicMedium

/-!
# Regression checks for the homogeneous bianisotropic Maxwell layer
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

example (medium : GeneralBianisotropicMedium) (omega : ℝ)
    (k : ComplexSpatialVector)
    (wave : GeneralBianisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    complexBilinearDot k
        (electricDisplacement medium wave.electric wave.magnetic) = 0 := by
  exact GeneralBianisotropicPlaneWave.electric_displacement_divergence wave homega

example (medium : GeneralBianisotropicMedium) (omega : ℝ)
    (k : ComplexSpatialVector)
    (wave : GeneralBianisotropicPlaneWave medium omega k) :
    crossProduct k (crossProduct k wave.magnetic) =
      (-((omega : ℂ))) • crossProduct k
        (electricDisplacement medium wave.electric wave.magnetic) := by
  exact GeneralBianisotropicPlaneWave.doubleCurl_magnetic wave

end MaxwellBridge
end LeanPolar
