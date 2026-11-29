module

public import LeanPolar.Maxwell.BianisotropicBlockPlaneWave

/-!
# Compile-time checks for block-form homogeneous Maxwell waves
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

example (block : ConstitutiveBlock)
    (electric magnetic : ComplexSpatialVector) :
    blockElectricDisplacement block electric magnetic =
      electricDisplacement (mediumFromConstitutiveBlock block)
        electric magnetic :=
  blockElectricDisplacement_eq_medium block electric magnetic

example (block : ConstitutiveBlock)
    (electric magnetic : ComplexSpatialVector) :
    blockMagneticInduction block electric magnetic =
      magneticInduction (mediumFromConstitutiveBlock block)
        electric magnetic :=
  blockMagneticInduction_eq_medium block electric magnetic

example (wave : ConstitutiveBlockPlaneWave block omega k) :
    (wave.toBianisotropicPlaneWave.electric = wave.electric) ∧
      (wave.toBianisotropicPlaneWave.magnetic = wave.magnetic) :=
  ⟨rfl, rfl⟩

example {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave :
      GeneralBianisotropicPlaneWave
        (mediumFromConstitutiveBlock block) omega k) :
    (ConstitutiveBlockPlaneWave.ofBianisotropicPlaneWave wave).electric =
        wave.electric ∧
      (ConstitutiveBlockPlaneWave.ofBianisotropicPlaneWave wave).magnetic =
        wave.magnetic :=
  ⟨rfl, rfl⟩

end
end Examples
end LeanPolar

