module

public import LeanPolar.Maxwell.PhyslibBlockSystem

/-!
# Compile-time checks for the constructive Physlib block system bridge
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

example
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (charge : PhyslibSpace → ℂ)
    (current : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (hresidual :
      ∀ x,
        physlibBlockSpatialMaxwellResidual block omega electric magnetic
          charge current x = ((0, 0), (0, 0))) :
    PhyslibSmoothBianisotropicSystem :=
  PhyslibSmoothBianisotropicSystem.ofBlockResidual
    omega block electric magnetic charge current hblock electric_regular
    magnetic_regular magnetic_curl_regular hresidual

example
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (charge : PhyslibSpace → ℂ)
    (current : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x)
    (hampere :
      ∀ x, complexCurl magnetic x =
        current x - (-Complex.I * (omega : ℂ)) •
          blockDisplacementAt block electric magnetic x)
    (hgaussElectric :
      ∀ x, complexDiv
        (blockDisplacementFieldAtPoint block electric magnetic) x =
          charge x) :
    ∀ x,
      physlibBlockSpatialMaxwellResidual block omega electric magnetic
        charge current x = ((0, 0), (0, 0)) :=
  physlibBlockSpatialMaxwellResidual_eq_zero_of_nonzero_frequency
    block omega electric magnetic charge current hblock electric_regular
    magnetic_regular homega hfaraday hampere hgaussElectric

example
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (charge : PhyslibSpace → ℂ)
    (current : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x)
    (hampere :
      ∀ x, complexCurl magnetic x =
        current x - (-Complex.I * (omega : ℂ)) •
          blockDisplacementAt block electric magnetic x)
    (hgaussElectric :
      ∀ x, complexDiv
        (blockDisplacementFieldAtPoint block electric magnetic) x =
          charge x) :
    PhyslibSmoothBianisotropicSystem :=
  PhyslibSmoothBianisotropicSystem.ofBlockCore_of_nonzero_frequency
    block omega electric magnetic charge current hblock electric_regular
    magnetic_regular magnetic_curl_regular homega hfaraday hampere
    hgaussElectric

end
end Examples
end LeanPolar
