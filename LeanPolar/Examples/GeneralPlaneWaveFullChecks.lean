module

import LeanPolar.Maxwell.GeneralPlaneWaveFull

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

example {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    ∃ full : GeneralAnisotropicPlaneWaveFull medium omega k,
      full.toPlaneWave = wave :=
  ⟨GeneralAnisotropicPlaneWaveFull.ofPlaneWave wave homega,
    GeneralAnisotropicPlaneWaveFull.ofPlaneWave_toPlaneWave wave homega⟩

end MaxwellBridge
end LeanPolar
