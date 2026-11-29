module

public import LeanPolar.Maxwell.PhyslibBlockResidual

/-!
# Compile-time checks for the concrete Physlib block residual bridge
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

example (system : PhyslibSmoothBianisotropicSystem) (x : PhyslibSpace) :
    blockDisplacementAt
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.electric system.magnetic x =
      system.displacement x :=
  system.physlibBlockDisplacementAt_eq x

example (system : PhyslibSmoothBianisotropicSystem) (x : PhyslibSpace) :
    blockInductionAt
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.electric system.magnetic x =
      system.induction x :=
  system.physlibBlockInductionAt_eq x

example (system : PhyslibSmoothBianisotropicSystem) :
    blockDisplacementFieldAtPoint
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.electric system.magnetic =
      system.displacement :=
  system.physlibBlockDisplacementField_eq

example (system : PhyslibSmoothBianisotropicSystem) (x : PhyslibSpace) :
    physlibBlockSpatialMaxwellResidual
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.omega system.electric system.magnetic
        system.charge system.current x =
      ((0, 0), (0, 0)) :=
  system.physlibBlockSpatialMaxwellResidual_eq_zero x

end
end Examples
end LeanPolar


/-! The concrete source-compatibility projection is also available for every
smooth Physlib bianisotropic witness. -/
namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

example (system : PhyslibSmoothBianisotropicSystem) :
    ∀ x, complexDiv system.current x =
      (-Complex.I * (system.omega : ℂ)) * system.charge x := by
  exact physlibBlockSpatialMaxwellResidual_continuity_of_zero
    (fun y =>
      bianisotropicConstitutiveBlock
        (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
    system.omega system.electric system.magnetic system.charge system.current
    system.magnetic_regular system.magnetic_curl_regular
    (by simpa only [system.physlibBlockDisplacementField_eq] using
      system.displacement_regular)
    (fun x => system.physlibBlockSpatialMaxwellResidual_eq_zero x)

example
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (charge : PhyslibSpace → ℂ)
    (current : ComplexSpatialField)
    (x : PhyslibSpace) :
    physlibBlockSpatialMaxwellResidual block omega electric magnetic
        charge current x = ((0, 0), (0, 0)) ↔
      complexCurl electric x =
          (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x ∧
      complexCurl magnetic x =
          current x - (-Complex.I * (omega : ℂ)) •
            blockDisplacementAt block electric magnetic x ∧
      complexDiv (blockDisplacementFieldAtPoint block electric magnetic) x =
          charge x ∧
      complexDiv (blockInductionFieldAtPoint block electric magnetic) x = 0 := by
  exact physlibBlockSpatialMaxwellResidual_eq_zero_iff
    block omega electric magnetic charge current x

end
end Examples
end LeanPolar
