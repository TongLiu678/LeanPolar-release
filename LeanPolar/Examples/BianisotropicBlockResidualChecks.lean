module

public import LeanPolar.Maxwell.BianisotropicBlockResidual

/-!
# Compile-time checks for the block Maxwell residual and mode interface
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

example (block : ConstitutiveBlock) (omega : ℝ)
    (k : ComplexSpatialVector)
    (electric magnetic : ComplexSpatialVector)
    (hFaraday :
      crossProduct k electric =
        (omega : ℂ) • blockMagneticInduction block electric magnetic)
    (hAmpere :
      crossProduct k magnetic =
        (-((omega : ℂ))) •
          blockElectricDisplacement block electric magnetic) :
    blockMaxwellResidual block omega k electric magnetic = (0, 0) :=
  (blockMaxwellResidual_eq_zero_iff block omega k electric magnetic).2
    ⟨hFaraday, hAmpere⟩

example {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : ConstitutiveBlockPlaneWave block omega k) :
    blockMaxwellResidual block omega k wave.electric wave.magnetic = (0, 0) :=
  wave.residual_eq_zero

example {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : ConstitutiveBlockPlaneWave block omega k)
    (hnonzero : packSpatialPair wave.electric wave.magnetic ≠ 0) :
    (ConstitutiveBlockMode.ofPlaneWave wave hnonzero).toPlaneWave.electric =
        wave.electric ∧
      (ConstitutiveBlockMode.ofPlaneWave wave hnonzero).toPlaneWave.magnetic =
        wave.magnetic :=
  ⟨rfl, rfl⟩

end
end Examples
end LeanPolar

