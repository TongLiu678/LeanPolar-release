module

public import LeanPolar.Maxwell.BianisotropicBlock

/-!
# Compile-time checks for the six-dimensional bianisotropic block bridge

These examples exercise the pointwise decomposition, packed action, spatial
field action, and coefficient-regularity projections.
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

example (block : ConstitutiveBlock) :
    bianisotropicConstitutiveBlock
        (blockEpsilon block) (blockMu block)
        (blockXi block) (blockZeta block) = block := by
  exact block_from_components block

example
    (epsilon mu xi zeta : ConstitutiveTensor)
    (electric magnetic : ComplexSpatialVector) :
    (bianisotropicConstitutiveBlock epsilon mu xi zeta).mulVec
        (packSpatialPair electric magnetic) =
      packSpatialPair
        (epsilon.mulVec electric + xi.mulVec magnetic)
        (zeta.mulVec electric + mu.mulVec magnetic) := by
  exact bianisotropicConstitutiveBlock_mulVec_pack
    epsilon mu xi zeta electric magnetic

example
    (block : ConstitutiveBlock)
    (electric magnetic : ComplexSpatialVector) :
    (bianisotropicConstitutiveBlock
        (blockEpsilon block) (blockMu block)
        (blockXi block) (blockZeta block)).mulVec
        (packSpatialPair electric magnetic) =
      block.mulVec (packSpatialPair electric magnetic) := by
  exact reconstructed_block_mulVec_pack block electric magnetic

example
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField) :
    ∀ x,
      (bianisotropicConstitutiveBlockField epsilon mu xi zeta x).mulVec
          (packSpatialPairField electric magnetic x) =
        packSpatialPair
          (constitutiveDisplacementField epsilon xi electric magnetic x)
          (constitutiveInductionField mu zeta electric magnetic x) := by
  intro x
  exact blockField_mulVec_pack epsilon mu xi zeta electric magnetic x

example
    (block : ConstitutiveBlockField)
    (hblock : ConstitutiveBlockRegularity block) :
    ConstitutiveTensorRegularity (blockEpsilonField block) :=
  blockEpsilonField_regular hblock

example
    (block : ConstitutiveBlockField)
    (hblock : ConstitutiveBlockRegularity block) :
    ConstitutiveTensorRegularity (blockXiField block) :=
  blockXiField_regular hblock

example
    (block : ConstitutiveBlockField)
    (hblock : ConstitutiveBlockRegularity block) :
    ConstitutiveTensorRegularity (blockZetaField block) :=
  blockZetaField_regular hblock

example
    (block : ConstitutiveBlockField)
    (hblock : ConstitutiveBlockRegularity block) :
    ConstitutiveTensorRegularity (blockMuField block) :=
  blockMuField_regular hblock

example
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (hepsilon : ConstitutiveTensorRegularity epsilon)
    (hmu : ConstitutiveTensorRegularity mu)
    (hxi : ConstitutiveTensorRegularity xi)
    (hzeta : ConstitutiveTensorRegularity zeta) :
    ConstitutiveBlockRegularity
      (bianisotropicConstitutiveBlockField epsilon mu xi zeta) :=
  blockRegularity_of_components epsilon mu xi zeta
    hepsilon hmu hxi hzeta


example {Point : Type}
    (system : SpatialBianisotropicSystem Point) :
    packPairField system.electric system.magnetic =
      (fun x => packSpatialPair
        (system.electric x) (system.magnetic x)) := by
  rfl

example {Point : Type}
    (system : SpatialBianisotropicSystem Point) (x : Point) :
    packSpatialPair (system.displacement x) (system.induction x) =
      (bianisotropicConstitutiveBlockFieldAt
          system.epsilon system.mu system.xi system.zeta x).mulVec
        (packSpatialPair (system.electric x) (system.magnetic x)) := by
  exact system.constitutiveBlock_action x


example
    (omega : ℝ)
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) •
        constitutiveInductionField (blockMuField block) (blockZetaField block)
          electric magnetic x) :
    ∃ system : PhyslibSmoothBianisotropicSystem,
      system.epsilon = blockEpsilonField block := by
  let system :=
    PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_block_regular
      omega block electric magnetic hblock electric_regular magnetic_regular
      magnetic_curl_regular homega hfaraday
  exact ⟨system, rfl⟩

example
    (omega : ℝ)
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) •
        constitutiveInductionField (blockMuField block) (blockZetaField block)
          electric magnetic x)
    (hampere : ∀ x, complexCurl magnetic x =
      (0 : ComplexSpatialVector) - (-Complex.I * (omega : ℂ)) •
        constitutiveDisplacementField (blockEpsilonField block) (blockXiField block)
          electric magnetic x)
    (hgaussElectric : ∀ x, complexDiv
      (constitutiveDisplacementField (blockEpsilonField block) (blockXiField block)
        electric magnetic) x = 0) :
    ∃ system : PhyslibSmoothBianisotropicSystem,
      system.epsilon = blockEpsilonField block := by
  let system :=
    PhyslibSmoothBianisotropicSystem.ofSourceFree_of_block_regular
      omega block electric magnetic hblock electric_regular magnetic_regular
      magnetic_curl_regular homega hfaraday hampere hgaussElectric
  exact ⟨system, rfl⟩


example
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) :
    blockDisplacementField block electric magnetic =
      constitutiveDisplacementField
        (blockEpsilonField block) (blockXiField block) electric magnetic :=
  blockDisplacementField_eq_constitutive block electric magnetic

example
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) :
    blockInductionField block electric magnetic =
      constitutiveInductionField
        (blockMuField block) (blockZetaField block) electric magnetic :=
  blockInductionField_eq_constitutive block electric magnetic

example
    (omega : ℝ)
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) • blockInductionField block electric magnetic x) :
    ∃ system : PhyslibSmoothBianisotropicSystem,
      system.epsilon = blockEpsilonField block := by
  let system :=
    PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_block_action_regular
      omega block electric magnetic hblock electric_regular magnetic_regular
      magnetic_curl_regular homega hfaraday
  exact ⟨system, rfl⟩

example
    (omega : ℝ)
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) • blockInductionField block electric magnetic x)
    (hampere : ∀ x, complexCurl magnetic x =
      (0 : ComplexSpatialVector) - (-Complex.I * (omega : ℂ)) •
        blockDisplacementField block electric magnetic x)
    (hgaussElectric : ∀ x, complexDiv
      (blockDisplacementField block electric magnetic) x = 0) :
    ∃ system : PhyslibSmoothBianisotropicSystem,
      system.epsilon = blockEpsilonField block := by
  let system :=
    PhyslibSmoothBianisotropicSystem.ofSourceFree_of_block_action_regular
      omega block electric magnetic hblock electric_regular magnetic_regular
      magnetic_curl_regular homega hfaraday hampere hgaussElectric
  exact ⟨system, rfl⟩

end
end Examples
end LeanPolar
