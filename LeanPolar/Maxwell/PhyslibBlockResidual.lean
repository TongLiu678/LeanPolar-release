module

public import LeanPolar.Maxwell.BianisotropicSpatialResidual
public import LeanPolar.Maxwell.PhyslibSmoothMaxwell

/-!
# Concrete Physlib residual bridge for arbitrary bianisotropic media

This module connects the concrete Physlib complex curl/divergence backend to
 the six-dimensional block Maxwell residual.  It is a pointwise frequency-
domain bridge: the constitutive block may vary over space, and a smooth
Physlib Maxwell witness is proved to be a zero of the concrete residual.

The result does not manufacture a total `SpatialMaxwellOperators` instance,
because Physlib's div-curl identity requires regularity.  It therefore keeps
that regularity boundary explicit instead of claiming a PDE existence or
scattering theorem.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib

noncomputable section

/-! ## The concrete residual -/

/-- The four frequency-domain Maxwell residuals using Physlib's concrete
complex curl and divergence operators.  The constitutive law is represented by
a spatially varying six-dimensional block. -/
def physlibBlockSpatialMaxwellResidual
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (charge : PhyslibSpace → ℂ)
    (current : ComplexSpatialField)
    (x : PhyslibSpace) :
    (ComplexSpatialVector × ComplexSpatialVector) × (ℂ × ℂ) :=
  ((complexCurl electric x -
      (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x,
    complexCurl magnetic x -
      (current x - (-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x)),
   (complexDiv (blockDisplacementFieldAtPoint block electric magnetic) x -
      charge x,
    complexDiv (blockInductionFieldAtPoint block electric magnetic) x))

/-! ## Block expansion for a concrete Physlib system -/

/-- The assembled block recovers the concrete displacement field. -/
theorem PhyslibSmoothBianisotropicSystem.physlibBlockDisplacementAt_eq
    (system : PhyslibSmoothBianisotropicSystem) (x : PhyslibSpace) :
    blockDisplacementAt
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.electric system.magnetic x =
      system.displacement x := by
  change
    (unpackSpatialPair
      ((bianisotropicConstitutiveBlock
          (system.epsilon x) (system.mu x) (system.xi x) (system.zeta x)).mulVec
        (packSpatialPair (system.electric x) (system.magnetic x)))).1 =
      system.displacement x
  rw [bianisotropicConstitutiveBlock_mulVec_pack]
  rw [system.displacement_eq x]
  rfl

/-- The assembled block recovers the concrete induction field. -/
theorem PhyslibSmoothBianisotropicSystem.physlibBlockInductionAt_eq
    (system : PhyslibSmoothBianisotropicSystem) (x : PhyslibSpace) :
    blockInductionAt
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.electric system.magnetic x =
      system.induction x := by
  change
    (unpackSpatialPair
      ((bianisotropicConstitutiveBlock
          (system.epsilon x) (system.mu x) (system.xi x) (system.zeta x)).mulVec
        (packSpatialPair (system.electric x) (system.magnetic x)))).2 =
      system.induction x
  rw [bianisotropicConstitutiveBlock_mulVec_pack]
  rw [system.induction_eq x]
  rfl

/-- The block displacement field agrees with the system displacement as a
field, so the concrete divergence residual can be rewritten without
unfolding the block action at each use site. -/
theorem PhyslibSmoothBianisotropicSystem.physlibBlockDisplacementField_eq
    (system : PhyslibSmoothBianisotropicSystem) :
    blockDisplacementFieldAtPoint
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.electric system.magnetic =
      system.displacement := by
  funext x
  exact system.physlibBlockDisplacementAt_eq x

/-- The block induction field agrees with the system induction as a field. -/
theorem PhyslibSmoothBianisotropicSystem.physlibBlockInductionField_eq
    (system : PhyslibSmoothBianisotropicSystem) :
    blockInductionFieldAtPoint
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.electric system.magnetic =
      system.induction := by
  funext x
  exact system.physlibBlockInductionAt_eq x

/-! ## Zero-residual theorem -/

/-- Every smooth Physlib Maxwell witness is a zero of the concrete block
residual.  This is the concrete arbitrary-medium bridge used by downstream
proofs; all four Maxwell laws are retained. -/
theorem PhyslibSmoothBianisotropicSystem.physlibBlockSpatialMaxwellResidual_eq_zero
    (system : PhyslibSmoothBianisotropicSystem) (x : PhyslibSpace) :
    physlibBlockSpatialMaxwellResidual
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.omega system.electric system.magnetic
        system.charge system.current x =
      ((0, 0), (0, 0)) := by
  apply Prod.ext
  · apply Prod.ext
    · dsimp [physlibBlockSpatialMaxwellResidual]
      rw [system.physlibBlockInductionAt_eq x]
      exact sub_eq_zero.mpr (system.faraday x)
    · dsimp [physlibBlockSpatialMaxwellResidual]
      rw [system.physlibBlockDisplacementAt_eq x]
      exact sub_eq_zero.mpr (system.ampere x)
  · apply Prod.ext
    · dsimp [physlibBlockSpatialMaxwellResidual]
      rw [system.physlibBlockDisplacementField_eq]
      exact sub_eq_zero.mpr (system.gauss_electric x)
    · dsimp [physlibBlockSpatialMaxwellResidual]
      rw [system.physlibBlockInductionField_eq]
      exact system.gauss_magnetic x

end
end MaxwellBridge
end LeanPolar


@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib

noncomputable section

/-! ## Concrete source compatibility -/

/-- A zero concrete block residual cannot carry an incompatible source pair.
Under the explicit Physlib regularity hypotheses, the Ampere and electric-Gauss
components force the frequency-domain continuity equation.  This theorem is
stated directly for arbitrary spatially varying constitutive blocks, without
requiring a pre-packaged Maxwell structure; Faraday and magnetic-Gauss are
therefore not used by this compatibility projection. -/
theorem physlibBlockSpatialMaxwellResidual_continuity_of_zero
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (charge : PhyslibSpace → ℂ)
    (current : ComplexSpatialField)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (displacement_regular :
      ComplexSpatialRegularity
        (blockDisplacementFieldAtPoint block electric magnetic))
    (hres :
      ∀ x,
        physlibBlockSpatialMaxwellResidual block omega electric magnetic
          charge current x = ((0, 0), (0, 0))) :
    ∀ x, complexDiv current x = (-Complex.I * (omega : ℂ)) * charge x := by
  have hcurrent :
      current =
        complexCurl magnetic +
          (-Complex.I * (omega : ℂ)) •
            blockDisplacementFieldAtPoint block electric magnetic := by
    funext x
    have hamp_res :
        complexCurl magnetic x -
            (current x -
              (-Complex.I * (omega : ℂ)) •
                blockDisplacementFieldAtPoint block electric magnetic x) =
          0 := by
      have hproj := congrArg
        (fun r :
          (ComplexSpatialVector × ComplexSpatialVector) × (ℂ × ℂ) =>
            r.1.2) (hres x)
      simpa [physlibBlockSpatialMaxwellResidual, blockDisplacementFieldAtPoint] using hproj
    have hamp :
        complexCurl magnetic x =
          current x -
            (-Complex.I * (omega : ℂ)) •
              blockDisplacementFieldAtPoint block electric magnetic x :=
      sub_eq_zero.mp hamp_res
    calc
      current x =
          (current x -
              (-Complex.I * (omega : ℂ)) •
                blockDisplacementFieldAtPoint block electric magnetic x) +
            (-Complex.I * (omega : ℂ)) •
              blockDisplacementFieldAtPoint block electric magnetic x := by
                abel
      _ = complexCurl magnetic x +
            (-Complex.I * (omega : ℂ)) •
              blockDisplacementFieldAtPoint block electric magnetic x := by
        rw [← hamp]
  intro x
  have hgauss_res :
      complexDiv (blockDisplacementFieldAtPoint block electric magnetic) x -
          charge x = 0 := by
    have hproj := congrArg
      (fun r :
        (ComplexSpatialVector × ComplexSpatialVector) × (ℂ × ℂ) =>
          r.2.1) (hres x)
    simpa [physlibBlockSpatialMaxwellResidual, blockDisplacementFieldAtPoint] using hproj
  have hgauss :
      complexDiv (blockDisplacementFieldAtPoint block electric magnetic) x =
        charge x :=
    sub_eq_zero.mp hgauss_res
  rw [hcurrent,
    complexDiv_add_of_contDiff _ _
      magnetic_curl_regular
      (ComplexSpatialRegularity.complex_smul (-Complex.I * (omega : ℂ)) displacement_regular)]
  rw [complexCurl_divergence_free magnetic magnetic_regular,
    complexDiv_complex_smul_of_contDiff (-Complex.I * (omega : ℂ))
      (blockDisplacementFieldAtPoint block electric magnetic)
      displacement_regular]
  change (0 : ℂ) +
      (-Complex.I * (omega : ℂ)) *
        complexDiv (blockDisplacementFieldAtPoint block electric magnetic) x =
    (-Complex.I * (omega : ℂ)) * charge x
  rw [hgauss]
  simp


end
end MaxwellBridge
end LeanPolar


@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib

noncomputable section

/-! ## Pointwise residual semantics -/

/-- The concrete block residual is zero exactly when its four components are
the four frequency-domain Maxwell laws.  This is a semantic equivalence for
arbitrary spatially varying constitutive blocks; no PDE existence or boundary
condition is hidden in the statement. -/
theorem physlibBlockSpatialMaxwellResidual_eq_zero_iff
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
  constructor
  · intro h
    have h1 := congrArg
      (fun r :
        (ComplexSpatialVector × ComplexSpatialVector) × (ℂ × ℂ) =>
          r.1.1) h
    have h2 := congrArg
      (fun r :
        (ComplexSpatialVector × ComplexSpatialVector) × (ℂ × ℂ) =>
          r.1.2) h
    have h3 := congrArg
      (fun r :
        (ComplexSpatialVector × ComplexSpatialVector) × (ℂ × ℂ) =>
          r.2.1) h
    have h4 := congrArg
      (fun r :
        (ComplexSpatialVector × ComplexSpatialVector) × (ℂ × ℂ) =>
          r.2.2) h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact sub_eq_zero.mp
        (by simpa [physlibBlockSpatialMaxwellResidual] using h1)
    · exact sub_eq_zero.mp
        (by simpa [physlibBlockSpatialMaxwellResidual] using h2)
    · exact sub_eq_zero.mp
        (by simpa [physlibBlockSpatialMaxwellResidual] using h3)
    · exact (by simpa [physlibBlockSpatialMaxwellResidual] using h4)
  · rintro ⟨h1, h2, h3, h4⟩
    apply Prod.ext
    · apply Prod.ext
      · dsimp [physlibBlockSpatialMaxwellResidual]
        exact sub_eq_zero.mpr h1
      · dsimp [physlibBlockSpatialMaxwellResidual]
        exact sub_eq_zero.mpr h2
    · apply Prod.ext
      · dsimp [physlibBlockSpatialMaxwellResidual]
        exact sub_eq_zero.mpr h3
      · dsimp [physlibBlockSpatialMaxwellResidual]
        exact h4

end
end MaxwellBridge
end LeanPolar
