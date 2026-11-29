module

public import LeanPolar.Maxwell.GeneralMedium
import Mathlib.Tactic.NormNum

/-!
# Regression checks for the fully tensor-valued Maxwell layer

The examples are deliberately parametric: the important result is that the
divergence equations follow from the two curl equations for any constitutive
tensors, rather than only for the identity or isotropic tensors.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Matrix

example (medium : GeneralAnisotropicMedium) (omega : ℝ)
    (k : ComplexSpatialVector)
    (wave : GeneralAnisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    complexBilinearDot k (medium.epsilon.mulVec wave.electric) = 0 := by
  exact GeneralAnisotropicPlaneWave.electric_displacement_divergence wave homega

example (medium : GeneralAnisotropicMedium) (omega : ℝ)
    (k : ComplexSpatialVector)
    (wave : GeneralAnisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    complexBilinearDot k (medium.mu.mulVec wave.magnetic) = 0 := by
  exact GeneralAnisotropicPlaneWave.magnetic_induction_divergence wave homega

example (medium : GeneralAnisotropicMedium) (omega : ℝ)
    (k : ComplexSpatialVector)
    (wave : GeneralAnisotropicPlaneWave medium omega k) :
    crossProduct k (crossProduct k wave.electric) =
      (omega : ℂ) • crossProduct k (medium.mu.mulVec wave.magnetic) := by
  exact GeneralAnisotropicPlaneWave.doubleCurl_electric wave

end MaxwellBridge
end LeanPolar
