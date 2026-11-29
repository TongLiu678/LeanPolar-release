module

public import LeanPolar.Maxwell.AnisotropicMedium
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Regression examples for the tensor-valued Maxwell layer

The concrete example is the unit-permittivity, unit-permeability medium with
`k = e₁`, `E = e₂`. It exercises the full tensor `mulVec` path rather than
only the abstract constructor.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Matrix

noncomputable section

def unitAnisotropicMedium : AnisotropicMedium where
  epsilon := (1 : ConstitutiveTensor)
  mu := 1
  mu_ne_zero := by norm_num

def unitWaveVector : ComplexSpatialVector :=
  waveVector 1 positiveXPropagation

def unitTransverseElectric : ComplexSpatialVector := ![0, (1 : ℂ), 0]

theorem unitTransverseEigenmode :
    AnisotropicEigenEquation unitAnisotropicMedium 1
      unitWaveVector unitTransverseElectric := by
  unfold AnisotropicEigenEquation unitWaveVector
  have htrans : MaxwellTransverse positiveXPropagation
      unitTransverseElectric := by
    simp [MaxwellTransverse, complexBilinearDot, complexify,
      positiveXPropagation, positiveXAxis, unitTransverseElectric,
      Fin.sum_univ_three]
  rw [waveVector_cross_waveVector_cross 1 positiveXPropagation
    unitTransverseElectric htrans]
  norm_num [unitAnisotropicMedium, unitTransverseElectric,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem unitTransverseWave_has_Maxwell_equations :
    let wave := anisotropicPlaneWave_of_eigenmode
      unitAnisotropicMedium 1 unitWaveVector unitTransverseElectric
      (by norm_num) unitTransverseEigenmode
    wave.electric = unitTransverseElectric := by
  simp [anisotropicPlaneWave_of_eigenmode]

theorem unitTransverseWave_eigenEquation_roundtrip :
    let wave := anisotropicPlaneWave_of_eigenmode
      unitAnisotropicMedium 1 unitWaveVector unitTransverseElectric
      (by norm_num) unitTransverseEigenmode
    AnisotropicEigenEquation unitAnisotropicMedium 1
      unitWaveVector wave.electric := by
  dsimp
  exact unitTransverseEigenmode

noncomputable def unitTransverseWave :
    AnisotropicPlaneWave unitAnisotropicMedium 1 unitWaveVector :=
  anisotropicPlaneWave_of_eigenmode
    unitAnisotropicMedium 1 unitWaveVector unitTransverseElectric
    (by norm_num) unitTransverseEigenmode

theorem unitTransverseWave_electric :
    unitTransverseWave.electric = unitTransverseElectric := by
  rfl

theorem unitTransverseWave_transverse :
    MaxwellTransverse positiveXPropagation unitTransverseWave.electric := by
  rw [unitTransverseWave_electric]
  simp [MaxwellTransverse, complexBilinearDot, complexify,
    positiveXPropagation, positiveXAxis, unitTransverseElectric,
    Fin.sum_univ_three]

theorem unitTransverseWave_jones_roundtrip :
    positiveXFrame.ofJones
        (unitTransverseWave.toJones positiveXFrame
          unitTransverseWave_transverse) =
      unitTransverseWave.toTransversePhasor positiveXFrame
        unitTransverseWave_transverse := by
  exact AnisotropicPlaneWave.ofJones_toJones
    unitTransverseWave positiveXFrame unitTransverseWave_transverse

theorem unitTransverseWave_jones_intensity :
    (unitTransverseWave.toJones positiveXFrame
      unitTransverseWave_transverse).intensity =
      phasorIntensity unitTransverseWave.electric := by
  exact AnisotropicPlaneWave.toJones_intensity
    unitTransverseWave positiveXFrame unitTransverseWave_transverse

end
end MaxwellBridge
end LeanPolar
