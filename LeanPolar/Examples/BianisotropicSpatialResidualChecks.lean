module

public import LeanPolar.Maxwell.BianisotropicSpatialResidual

/-!
# Compile-time checks for the spatial block Maxwell residual
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

example {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (electric magnetic : Point -> ComplexSpatialVector)
    (charge : Point -> ℂ)
    (current : Point -> ComplexSpatialVector)
    (x : Point)
    (hFaraday :
      operators.curl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x)
    (hAmpere :
      operators.curl magnetic x =
        current x - (-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x)
    (hGaussElectric :
      operators.div (blockDisplacementFieldAtPoint block electric magnetic) x =
        charge x)
    (hGaussMagnetic :
      operators.div (blockInductionFieldAtPoint block electric magnetic) x = 0) :
    blockSpatialMaxwellResidual block omega operators electric magnetic charge current x =
      ((0, 0), (0, 0)) :=
  (blockSpatialMaxwellResidual_eq_zero_iff
    block omega operators electric magnetic charge current x).2
    ⟨hFaraday, hAmpere, hGaussElectric, hGaussMagnetic⟩

example {Point : Type}
    (system : SpatialBianisotropicSystem Point) (x : Point) :
    blockSpatialMaxwellResidual
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.omega system.operators system.electric system.magnetic
        system.charge system.current x =
      ((0, 0), (0, 0)) :=
  system.blockSpatialMaxwellResidual_eq_zero x

example {Point : Type}
    (omega : ℝ)
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (charge : Point -> ℂ)
    (current : Point -> ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (hresidual :
      ∀ x,
        blockSpatialMaxwellResidual block omega operators electric magnetic
          charge current x = ((0, 0), (0, 0))) :
    let system :=
      SpatialBianisotropicSystem.ofBlockResidual omega block electric magnetic
        charge current operators hresidual
    system.omega = omega ∧
      system.electric = electric ∧
      system.magnetic = magnetic ∧
      system.charge = charge ∧
      system.current = current := by
  dsimp [SpatialBianisotropicSystem.ofBlockResidual]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

example {Point : Type}
    (omega : ℝ)
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (hfaraday :
      ∀ x, operators.curl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x)
    (hgaussMagnetic :
      ∀ x, operators.div
        (blockInductionFieldAtPoint block electric magnetic) x = 0) :
    (SpatialBianisotropicSystem.ofBlockManufacturedSources omega block
      electric magnetic operators hfaraday hgaussMagnetic).omega = omega :=
  SpatialBianisotropicSystem.ofBlockManufacturedSources_omega omega block
    electric magnetic operators hfaraday hgaussMagnetic

/-- R20 operator/source and continuity checks -/
example {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (electric magnetic : Point -> ComplexSpatialVector)
    (charge : Point -> ℂ)
    (current : Point -> ComplexSpatialVector)
    (x : Point) :
    blockSpatialMaxwellResidual block omega operators electric magnetic charge current x =
      blockSpatialMaxwellOperator block omega operators electric magnetic x -
        blockSpatialMaxwellSource charge current x :=
  blockSpatialMaxwellResidual_eq_operator_sub_source block omega operators
    electric magnetic charge current x

example {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (electric magnetic : Point -> ComplexSpatialVector)
    (charge : Point -> ℂ)
    (current : Point -> ComplexSpatialVector)
    (hresidual :
      ∀ x,
        blockSpatialMaxwellResidual block omega operators electric magnetic
          charge current x = ((0, 0), (0, 0)))
    (x : Point) :
    operators.div current x = (-Complex.I * (omega : ℂ)) * charge x :=
  blockSpatialMaxwellResidual_continuity block omega operators electric magnetic
    charge current hresidual x

/-- R21 source-free operator checks -/
example {Point : Type}
    (omega : ℝ)
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (hkernel :
      ∀ x,
        blockSpatialMaxwellOperator block omega operators electric magnetic x =
          ((0, 0), (0, 0))) :
    (SpatialBianisotropicSystem.ofBlockSourceFreeOperator omega block
      electric magnetic operators hkernel).SourceFree :=
  SpatialBianisotropicSystem.ofBlockSourceFreeOperator_sourceFree omega block
    electric magnetic operators hkernel

example {Point : Type}
    (system : SpatialBianisotropicSystem Point) (x : Point) :
    blockSpatialMaxwellOperator
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.omega system.operators system.electric system.magnetic x =
      blockSpatialMaxwellSource system.charge system.current x :=
  system.blockSpatialMaxwellOperator_eq_source x

example {Point : Type}
    (system : SpatialBianisotropicSystem Point)
    (hsource : system.SourceFree) (x : Point) :
    blockSpatialMaxwellOperator
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.omega system.operators system.electric system.magnetic x =
      ((0, 0), (0, 0)) :=
  system.blockSpatialMaxwellOperator_eq_zero_of_sourceFree hsource x

/-- R22 nonzero-frequency Gauss redundancy checks -/
example {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (electric magnetic : Point -> ComplexSpatialVector)
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, operators.curl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x) :
    ∀ x, operators.div
      (blockInductionFieldAtPoint block electric magnetic) x = 0 :=
  blockSpatialMaxwell_derived_gauss_magnetic block omega operators electric magnetic
    homega hfaraday

example {Point : Type}
    (omega : ℝ)
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, operators.curl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x)
    (hampere :
      ∀ x, operators.curl magnetic x =
        -((-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x))
    (hgaussElectric :
      ∀ x, operators.div
        (blockDisplacementFieldAtPoint block electric magnetic) x = 0) :
    (SpatialBianisotropicSystem.ofBlockSourceFreeOperator_of_nonzero_frequency
      omega block electric magnetic operators homega hfaraday hampere
      hgaussElectric).SourceFree :=
  SpatialBianisotropicSystem.ofBlockSourceFreeOperator_of_nonzero_frequency_sourceFree
    omega block electric magnetic operators homega hfaraday hampere hgaussElectric


/-- R26: linear superposition of fields and sources for a fixed arbitrary
spatial constitutive block and linear differential-operator contract. -/
example {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (a b : Complex)
    (electric1 electric2 magnetic1 magnetic2 : Point -> ComplexSpatialVector)
    (charge1 charge2 : Point -> Complex)
    (current1 current2 : Point -> ComplexSpatialVector)
    (x : Point) :
    blockSpatialMaxwellResidual block omega operators
        (a • electric1 + b • electric2)
        (a • magnetic1 + b • magnetic2)
        (a • charge1 + b • charge2)
        (a • current1 + b • current2) x =
      a • blockSpatialMaxwellResidual block omega operators
          electric1 magnetic1 charge1 current1 x +
        b • blockSpatialMaxwellResidual block omega operators
          electric2 magnetic2 charge2 current2 x :=
  blockSpatialMaxwellResidual_linear_combination block omega operators a b
    electric1 electric2 magnetic1 magnetic2 charge1 charge2 current1 current2 x
end
end Examples
end LeanPolar
