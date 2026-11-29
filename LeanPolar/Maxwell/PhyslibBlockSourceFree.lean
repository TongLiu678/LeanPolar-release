module

public import LeanPolar.Maxwell.PhyslibBlockManufacturedRoundTrip

/-!
# Source-free arbitrary-medium Physlib constructors

At nonzero frequency, a regular arbitrary constitutive block needs only the
Faraday equation, Ampere equation, and electric Gauss law.  The magnetic Gauss
law follows from the concrete Physlib div-curl identity.  This module packages
the source-free specialization with an explicit source-free projection.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib

noncomputable section

/-- Construct a source-free smooth Physlib Maxwell system for an arbitrary
spatially varying six-dimensional constitutive block.  The source-free
Ampere equation is written with an explicit zero current; magnetic Gauss is
derived from Faraday at nonzero frequency by the underlying block constructor.
-/
def PhyslibSmoothBianisotropicSystem.ofBlockSourceFree_of_nonzero_frequency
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
  PhyslibSmoothBianisotropicSystem.ofBlockCore_of_nonzero_frequency
    block omega electric magnetic (fun _ => 0) (fun _ => 0)
    hblock electric_regular magnetic_regular magnetic_curl_regular homega
    hfaraday hampere hgaussElectric

@[simp]
theorem PhyslibSmoothBianisotropicSystem.ofBlockSourceFree_of_nonzero_frequency_omega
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
      magnetic_curl_regular homega hfaraday hampere hgaussElectric).omega =
      omega :=
  rfl

/-- The source-free constructor has identically zero electric charge and
impressed current. -/
theorem PhyslibSmoothBianisotropicSystem.ofBlockSourceFree_of_nonzero_frequency_sourceFree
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
      magnetic_curl_regular homega hfaraday hampere hgaussElectric).SourceFree := by
  refine ⟨?_, ?_⟩
  · intro x
    rfl
  · intro x
    rfl

/-- The source-free constructor also satisfies all four concrete Maxwell
residual equations, with the magnetic Gauss law supplied by the derived
nonzero-frequency identity. -/
theorem PhyslibSmoothBianisotropicSystem.ofBlockSourceFree_of_nonzero_frequency_residual_eq_zero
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
        ((0, 0), (0, 0)) := by
  intro x
  exact PhyslibSmoothBianisotropicSystem.physlibBlockSpatialMaxwellResidual_eq_zero
    (PhyslibSmoothBianisotropicSystem.ofBlockSourceFree_of_nonzero_frequency
      block omega electric magnetic hblock electric_regular magnetic_regular
      magnetic_curl_regular homega hfaraday hampere hgaussElectric) x

end
end MaxwellBridge
end LeanPolar
