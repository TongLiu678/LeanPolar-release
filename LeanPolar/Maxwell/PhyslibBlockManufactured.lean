module

public import LeanPolar.Maxwell.PhyslibBlockSystem

/-!
# Manufactured sources for arbitrary Physlib constitutive blocks

This module closes the constructive direction of the arbitrary-medium bridge.
Given any spatially varying six-dimensional constitutive block, regular complex
fields, and a Faraday-compatible field, the charge and current are defined by
the concrete Physlib divergence/curl backend.  The resulting four-component
residual is machine-checked to be zero, and the fields are packaged as a
`PhyslibSmoothBianisotropicSystem`.

The construction is a manufactured-source semantic bridge.  It does not claim
that a PDE with prescribed sources has a solution, that a boundary-value
problem is well posed, or that a complex constitutive block models a particular
laboratory medium.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib

noncomputable section

/-! ## Explicit source fields -/

/-- The charge manufactured from the block-defined displacement field. -/
def blockManufacturedCharge
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) : PhyslibSpace → ℂ :=
  complexDiv (blockDisplacementField block electric magnetic)

/-- The current manufactured from Ampere's law for a prescribed field pair. -/
def blockManufacturedCurrent
    (omega : ℝ)
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) : ComplexSpatialField :=
  complexCurl magnetic +
    (-Complex.I * (omega : ℂ)) • blockDisplacementField block electric magnetic

@[simp]
theorem blockManufacturedCharge_eq_pointwise
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) (x : PhyslibSpace) :
    blockManufacturedCharge block electric magnetic x =
      complexDiv (blockDisplacementField block electric magnetic) x :=
  rfl

@[simp]
theorem blockManufacturedCurrent_apply
    (omega : ℝ)
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) (x : PhyslibSpace) :
    blockManufacturedCurrent omega block electric magnetic x =
      complexCurl magnetic x +
        (-Complex.I * (omega : ℂ)) • blockDisplacementField block electric magnetic x :=
  rfl

/-! ## Residual closure -/

/-- The explicit manufactured sources make the concrete Physlib residual zero
for every regular arbitrary block whose fields satisfy Faraday. -/
theorem blockManufacturedSources_residual_eq_zero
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
  have hinduction_regular :
      ComplexSpatialRegularity
        (blockInductionFieldAtPoint block electric magnetic) := by
    rw [blockInductionFieldAtPoint_eq_blockInductionField]
    exact blockInductionField_regular block electric magnetic hblock
      electric_regular magnetic_regular
  have hfaraday' :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionFieldAtPoint block electric magnetic x := by
    intro x
    simpa only [blockInductionFieldAtPoint_eq_blockInductionField] using
      hfaraday x
  have hgaussMagnetic := gauss_magnetic_of_faraday omega electric
    (blockInductionFieldAtPoint block electric magnetic)
    electric_regular hinduction_regular homega hfaraday'
  intro x
  apply
    (physlibBlockSpatialMaxwellResidual_eq_zero_iff
      block omega electric magnetic
      (blockManufacturedCharge block electric magnetic)
      (blockManufacturedCurrent omega block electric magnetic) x).2
  refine ⟨hfaraday' x, ?_, ?_, hgaussMagnetic x⟩
  · rw [blockDisplacementAt_eq_blockDisplacementField_apply]
    dsimp [blockManufacturedCurrent]
    abel
  · rw [blockDisplacementFieldAtPoint_eq_blockDisplacementField]
    rfl

/-! ## System constructor -/

/-- Construct a complete smooth Physlib Maxwell system from an arbitrary
spatially varying constitutive block and a Faraday-compatible field.  Charge
and current are the explicit manufactured sources above. -/
def PhyslibSmoothBianisotropicSystem.ofBlockManufacturedSources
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
  PhyslibSmoothBianisotropicSystem.ofBlockResidual
    omega block electric magnetic
    (blockManufacturedCharge block electric magnetic)
    (blockManufacturedCurrent omega block electric magnetic)
    hblock electric_regular magnetic_regular magnetic_curl_regular
    (blockManufacturedSources_residual_eq_zero block omega electric magnetic
      hblock electric_regular magnetic_regular homega hfaraday)

@[simp]
theorem PhyslibSmoothBianisotropicSystem.ofBlockManufacturedSources_omega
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
      magnetic_curl_regular homega hfaraday).omega = omega :=
  rfl

@[simp]
theorem PhyslibSmoothBianisotropicSystem.ofBlockManufacturedSources_charge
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
      blockManufacturedCharge block electric magnetic :=
  rfl

@[simp]
theorem PhyslibSmoothBianisotropicSystem.ofBlockManufacturedSources_current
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
      magnetic_curl_regular homega hfaraday).current =
      blockManufacturedCurrent omega block electric magnetic :=
  rfl

/-- The system constructor really produces the zero concrete residual using
its own generated sources. -/
theorem PhyslibSmoothBianisotropicSystem.ofBlockManufacturedSources_residual_eq_zero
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
  intro x
  rw [PhyslibSmoothBianisotropicSystem.ofBlockManufacturedSources_charge,
    PhyslibSmoothBianisotropicSystem.ofBlockManufacturedSources_current]
  exact blockManufacturedSources_residual_eq_zero block omega electric magnetic
    hblock electric_regular magnetic_regular homega hfaraday x

end
end MaxwellBridge
end LeanPolar
