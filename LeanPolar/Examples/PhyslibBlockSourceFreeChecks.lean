module

public import LeanPolar.Maxwell.PhyslibBlockSourceFree

/-!
# Compile-time checks for source-free arbitrary-medium constructors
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
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionField block electric magnetic x)
    (hampere :
      ∀ x, complexCurl magnetic x =
        (0 : ComplexSpatialVector) -
          (-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x)
    (hgaussElectric :
      ∀ x, complexDiv
        (blockDisplacementFieldAtPoint block electric magnetic) x = 0) :
    PhyslibSmoothBianisotropicSystem :=
  PhyslibSmoothBianisotropicSystem.ofBlockSourceFree_of_nonzero_frequency
    block omega electric magnetic hblock electric_regular magnetic_regular
    magnetic_curl_regular homega hfaraday hampere hgaussElectric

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
        (-Complex.I * (omega : ℂ)) • blockInductionField block electric magnetic x)
    (hampere :
      ∀ x, complexCurl magnetic x =
        (0 : ComplexSpatialVector) -
          (-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x)
    (hgaussElectric :
      ∀ x, complexDiv
        (blockDisplacementFieldAtPoint block electric magnetic) x = 0) :
    (PhyslibSmoothBianisotropicSystem.ofBlockSourceFree_of_nonzero_frequency
      block omega electric magnetic hblock electric_regular magnetic_regular
      magnetic_curl_regular homega hfaraday hampere hgaussElectric).SourceFree :=
  PhyslibSmoothBianisotropicSystem.ofBlockSourceFree_of_nonzero_frequency_sourceFree
    block omega electric magnetic hblock electric_regular magnetic_regular
    magnetic_curl_regular homega hfaraday hampere hgaussElectric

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
        (-Complex.I * (omega : ℂ)) • blockInductionField block electric magnetic x)
    (hampere :
      ∀ x, complexCurl magnetic x =
        (0 : ComplexSpatialVector) -
          (-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x)
    (hgaussElectric :
      ∀ x, complexDiv
        (blockDisplacementFieldAtPoint block electric magnetic) x = 0) :
    ∀ x,
      physlibBlockSpatialMaxwellResidual block omega electric magnetic
        (PhyslibSmoothBianisotropicSystem.ofBlockSourceFree_of_nonzero_frequency
          block omega electric magnetic hblock electric_regular magnetic_regular
          magnetic_curl_regular homega hfaraday hampere hgaussElectric).charge
        (PhyslibSmoothBianisotropicSystem.ofBlockSourceFree_of_nonzero_frequency
          block omega electric magnetic hblock electric_regular magnetic_regular
          magnetic_curl_regular homega hfaraday hampere hgaussElectric).current x =
        ((0, 0), (0, 0)) :=
  PhyslibSmoothBianisotropicSystem.ofBlockSourceFree_of_nonzero_frequency_residual_eq_zero
    block omega electric magnetic hblock electric_regular magnetic_regular
    magnetic_curl_regular homega hfaraday hampere hgaussElectric

end
end Examples
end LeanPolar
