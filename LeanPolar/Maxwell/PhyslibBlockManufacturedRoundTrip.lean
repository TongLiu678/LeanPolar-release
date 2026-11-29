module

public import LeanPolar.Maxwell.PhyslibBlockManufactured

/-!
# Round-trip and uniqueness for arbitrary-medium manufactured sources

The manufactured-source construction is canonical: once the constitutive block
and fields are fixed, any zero concrete Maxwell residual forces exactly the
same charge and current.  This module also projects every existing smooth
Physlib witness back to those canonical sources.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib

noncomputable section

/-- The constitutive block field extracted from a smooth Physlib witness. -/
def physlibConstitutiveBlockField
    (system : PhyslibSmoothBianisotropicSystem) : ConstitutiveBlockField :=
  fun y =>
    bianisotropicConstitutiveBlock
      (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y)

@[simp]
theorem physlibConstitutiveBlockField_apply
    (system : PhyslibSmoothBianisotropicSystem) (x : PhyslibSpace) :
    physlibConstitutiveBlockField system x =
      bianisotropicConstitutiveBlock
        (system.epsilon x) (system.mu x) (system.xi x) (system.zeta x) :=
  rfl

/-- A zero residual uniquely determines the charge and current associated with
the fixed block and fields.  No regularity or nonzero-frequency assumption is
needed for this pointwise source-uniqueness statement. -/
theorem blockManufacturedSources_eq_of_zero_residual
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (charge : PhyslibSpace → ℂ)
    (current : ComplexSpatialField)
    (hresidual :
      ∀ x,
        physlibBlockSpatialMaxwellResidual block omega electric magnetic
          charge current x = ((0, 0), (0, 0))) :
    charge = blockManufacturedCharge block electric magnetic ∧
      current = blockManufacturedCurrent omega block electric magnetic := by
  constructor
  · funext x
    have hproj :=
      congrArg
        (fun r :
          (ComplexSpatialVector × ComplexSpatialVector) × (ℂ × ℂ) =>
            r.2.1) (hresidual x)
    have hgauss :
        complexDiv (blockDisplacementFieldAtPoint block electric magnetic) x -
            charge x = 0 := by
      simpa [physlibBlockSpatialMaxwellResidual] using hproj
    change charge x =
      complexDiv (blockDisplacementFieldAtPoint block electric magnetic) x
    exact (sub_eq_zero.mp hgauss).symm
  · funext x
    have hproj :=
      congrArg
        (fun r :
          (ComplexSpatialVector × ComplexSpatialVector) × (ℂ × ℂ) =>
            r.1.2) (hresidual x)
    have hampere :
        complexCurl magnetic x -
            (current x -
              (-Complex.I * (omega : ℂ)) •
                blockDisplacementAt block electric magnetic x) = 0 := by
      simpa [physlibBlockSpatialMaxwellResidual] using hproj
    have hampere' :
        complexCurl magnetic x =
          current x -
            (-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x :=
      sub_eq_zero.mp hampere
    change current x =
      complexCurl magnetic x +
        (-Complex.I * (omega : ℂ)) • blockDisplacementField block electric magnetic x
    calc
      current x =
          (current x -
              (-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x) +
            (-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x := by
              abel
      _ = complexCurl magnetic x +
            (-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x := by
            rw [← hampere']
      _ = complexCurl magnetic x +
            (-Complex.I * (omega : ℂ)) • blockDisplacementField block electric magnetic x := by
            rw [blockDisplacementAt_eq_blockDisplacementField_apply]

/-- Any two source pairs that make the same arbitrary-medium field pair solve
the concrete residual are equal. -/
theorem blockManufacturedSources_unique_of_zero_residual
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (charge₁ charge₂ : PhyslibSpace → ℂ)
    (current₁ current₂ : ComplexSpatialField)
    (h₁ :
      ∀ x,
        physlibBlockSpatialMaxwellResidual block omega electric magnetic
          charge₁ current₁ x = ((0, 0), (0, 0)))
    (h₂ :
      ∀ x,
        physlibBlockSpatialMaxwellResidual block omega electric magnetic
          charge₂ current₂ x = ((0, 0), (0, 0))) :
    charge₁ = charge₂ ∧ current₁ = current₂ := by
  obtain ⟨h₁charge, h₁current⟩ :=
    blockManufacturedSources_eq_of_zero_residual
      block omega electric magnetic charge₁ current₁ h₁
  obtain ⟨h₂charge, h₂current⟩ :=
    blockManufacturedSources_eq_of_zero_residual
      block omega electric magnetic charge₂ current₂ h₂
  exact ⟨h₁charge.trans h₂charge.symm, h₁current.trans h₂current.symm⟩

/-- Every smooth Physlib Maxwell witness uses exactly the canonical
manufactured source pair determined by its block and fields. -/
theorem PhyslibSmoothBianisotropicSystem.manufacturedSources_eq
    (system : PhyslibSmoothBianisotropicSystem) :
    blockManufacturedCharge
        (physlibConstitutiveBlockField system)
        system.electric system.magnetic =
        system.charge ∧
      blockManufacturedCurrent system.omega
        (physlibConstitutiveBlockField system)
        system.electric system.magnetic =
        system.current := by
  obtain ⟨hcharge, hcurrent⟩ :=
    blockManufacturedSources_eq_of_zero_residual
      (physlibConstitutiveBlockField system)
      system.omega system.electric system.magnetic
      system.charge system.current
      (fun x => system.physlibBlockSpatialMaxwellResidual_eq_zero x)
  exact ⟨hcharge.symm, hcurrent.symm⟩

end
end MaxwellBridge
end LeanPolar
