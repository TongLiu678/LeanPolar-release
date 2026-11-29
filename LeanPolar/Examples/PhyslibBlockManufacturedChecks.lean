module

public import LeanPolar.Maxwell.PhyslibBlockManufactured

/-!
# Compile-time checks for the manufactured-source Physlib bridge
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
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionField block electric magnetic x) :
    ∀ x,
      physlibBlockSpatialMaxwellResidual block omega electric magnetic
        (blockManufacturedCharge block electric magnetic)
        (blockManufacturedCurrent omega block electric magnetic) x =
        ((0, 0), (0, 0)) := by
  exact blockManufacturedSources_residual_eq_zero block omega electric magnetic
    hblock electric_regular magnetic_regular homega hfaraday

example
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionField block electric magnetic x) :
    PhyslibSmoothBianisotropicSystem :=
  PhyslibSmoothBianisotropicSystem.ofBlockManufacturedSources
    block omega electric magnetic hblock electric_regular magnetic_regular
    magnetic_curl_regular homega hfaraday

example
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionField block electric magnetic x) :
    ∀ x,
      physlibBlockSpatialMaxwellResidual block omega electric magnetic
        (PhyslibSmoothBianisotropicSystem.ofBlockManufacturedSources
          block omega electric magnetic hblock electric_regular magnetic_regular
          magnetic_curl_regular homega hfaraday).charge
        (PhyslibSmoothBianisotropicSystem.ofBlockManufacturedSources
          block omega electric magnetic hblock electric_regular magnetic_regular
          magnetic_curl_regular homega hfaraday).current x =
        ((0, 0), (0, 0)) := by
  exact PhyslibSmoothBianisotropicSystem.ofBlockManufacturedSources_residual_eq_zero
    block omega electric magnetic hblock electric_regular magnetic_regular
    magnetic_curl_regular homega hfaraday

example
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionField block electric magnetic x) :
    (PhyslibSmoothBianisotropicSystem.ofBlockManufacturedSources
      block omega electric magnetic hblock electric_regular magnetic_regular
      magnetic_curl_regular homega hfaraday).charge =
      blockManufacturedCharge block electric magnetic := by
  exact PhyslibSmoothBianisotropicSystem.ofBlockManufacturedSources_charge
    block omega electric magnetic hblock electric_regular magnetic_regular
    magnetic_curl_regular homega hfaraday

end
end Examples
end LeanPolar
