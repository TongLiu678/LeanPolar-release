module

public import LeanPolar.Maxwell.IsotropicMedium
import Mathlib.Tactic.NormNum

/-!
# Regression checks for the arbitrary-direction isotropic Maxwell/Jones bridge

The fixture uses the unit medium and the positive-x frame only to make the
dispersion witness concrete.  The theorems in `Maxwell.IsotropicMedium` are
parameterized by an arbitrary unit direction and an arbitrary oriented
transverse frame.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

def unitIsotropicMedium : IsotropicMedium where
  epsilon := 1
  mu := 1
  epsilon_pos := by norm_num
  mu_pos := by norm_num

def unitJones : JonesVec := ![(1 : ℂ), Complex.I]

theorem unitDispersion : Dispersion unitIsotropicMedium 1 1 := by
  norm_num [Dispersion, unitIsotropicMedium]

noncomputable def unitIsotropicWave :
    IsotropicPlaneWave unitIsotropicMedium 1 1 positiveXPropagation :=
  isotropicPlaneWave_of_jones unitIsotropicMedium 1 1 positiveXPropagation
    positiveXFrame unitJones (by norm_num) unitDispersion

theorem unitIsotropicWave_jones_roundtrip :
    isotropicPlaneWaveJones positiveXFrame unitIsotropicWave = unitJones := by
  simpa [unitIsotropicWave] using
    (isotropicPlaneWaveJones_of_jones unitIsotropicMedium 1 1
      positiveXPropagation positiveXFrame unitJones (by norm_num)
      unitDispersion)

theorem unitIsotropicWave_electric_divergence :
    complexBilinearDot (waveVector 1 positiveXPropagation)
      unitIsotropicWave.electric = 0 :=
  isotropicPlaneWave_electric_divergence unitIsotropicWave

theorem unitIsotropicWave_magnetic_divergence :
    complexBilinearDot (waveVector 1 positiveXPropagation)
      unitIsotropicWave.magnetic = 0 :=
  isotropicPlaneWave_magnetic_divergence unitIsotropicWave

theorem unitIsotropicWave_electric_reconstruction :
    (isotropicPlaneWave_of_jones unitIsotropicMedium 1 1
      positiveXPropagation positiveXFrame
      (isotropicPlaneWaveJones positiveXFrame unitIsotropicWave)
      (by norm_num) unitDispersion).electric = unitIsotropicWave.electric :=
  isotropicPlaneWave_of_jones_reconstructs_electric
    unitIsotropicMedium 1 1 positiveXPropagation positiveXFrame
    unitIsotropicWave (by norm_num) unitDispersion

end
end MaxwellBridge
end LeanPolar
