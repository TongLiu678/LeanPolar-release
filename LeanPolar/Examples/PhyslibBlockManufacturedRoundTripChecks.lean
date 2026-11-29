module

public import LeanPolar.Maxwell.PhyslibBlockManufacturedRoundTrip

/-!
# Compile-time checks for manufactured-source round trips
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
    (hresidual :
      ∀ x,
        physlibBlockSpatialMaxwellResidual block omega electric magnetic
          charge current x = ((0, 0), ((0, 0)))) :
    charge = blockManufacturedCharge block electric magnetic ∧
      current = blockManufacturedCurrent omega block electric magnetic :=
  blockManufacturedSources_eq_of_zero_residual block omega electric magnetic
    charge current hresidual

example
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (charge₁ charge₂ : PhyslibSpace → ℂ)
    (current₁ current₂ : ComplexSpatialField)
    (h₁ :
      ∀ x,
        physlibBlockSpatialMaxwellResidual block omega electric magnetic
          charge₁ current₁ x = ((0, 0), ((0, 0))))
    (h₂ :
      ∀ x,
        physlibBlockSpatialMaxwellResidual block omega electric magnetic
          charge₂ current₂ x = ((0, 0), ((0, 0)))) :
    charge₁ = charge₂ ∧ current₁ = current₂ :=
  blockManufacturedSources_unique_of_zero_residual
    block omega electric magnetic charge₁ charge₂ current₁ current₂ h₁ h₂

example (system : PhyslibSmoothBianisotropicSystem) :
    blockManufacturedCharge
        (physlibConstitutiveBlockField system)
        system.electric system.magnetic =
        system.charge ∧
      blockManufacturedCurrent system.omega
        (physlibConstitutiveBlockField system)
        system.electric system.magnetic =
        system.current :=
  system.manufacturedSources_eq

end
end Examples
end LeanPolar
