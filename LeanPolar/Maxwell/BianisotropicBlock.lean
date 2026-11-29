module

public import LeanPolar.Maxwell.PhyslibConstitutiveRegularity
import Mathlib.Tactic.FinCases

/-!
# Six-dimensional local constitutive blocks

This module gives a concrete block-matrix representation of an arbitrary
local linear bianisotropic constitutive law.  The electric and magnetic
three-vectors are packed into a six-component vector, and the four
three-by-three coefficient tensors are assembled as

[ epsilon  xi ; zeta  mu ].

Theorems in this file are exact finite-dimensional identities.  They show
that the block representation is equivalent to the componentwise
constitutive fields already used by the spatial Maxwell specification.
Regularity of the block coefficients is also inherited componentwise.

The scope is intentionally explicit: this is a local constitutive
representation and its regularity interface.  It is not a PDE existence or
uniqueness theorem, an interface-scattering theorem, a dispersion/causality
theorem, or a numerical refinement result.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib

noncomputable section

/-! ## Pointwise six-dimensional representation -/

/-- The direct sum of the electric and magnetic Cartesian components. -/
abbrev ConstitutiveBlockIndex := Fin 3 ⊕ Fin 3

/-- A complex six-by-six constitutive block. -/
abbrev ConstitutiveBlock :=
  Matrix ConstitutiveBlockIndex ConstitutiveBlockIndex ℂ

/-- A packed electric/magnetic six-vector at one spatial point. -/
def packSpatialPair
    (electric magnetic : ComplexSpatialVector) :
    ConstitutiveBlockIndex → ℂ
  | Sum.inl i => electric i
  | Sum.inr i => magnetic i

/-- The inverse unpacking operation for a packed electric/magnetic pair. -/
def unpackSpatialPair
    (packed : ConstitutiveBlockIndex → ℂ) :
    ComplexSpatialVector × ComplexSpatialVector :=
  (fun i => packed (Sum.inl i), fun i => packed (Sum.inr i))

/-- The four Cartesian blocks of a local bianisotropic constitutive law. -/
def bianisotropicConstitutiveBlock
    (epsilon mu xi zeta : ConstitutiveTensor) :
    ConstitutiveBlock :=
  Matrix.fromBlocks epsilon xi zeta mu

/-- Recover the permittivity block from a six-dimensional constitutive block. -/
def blockEpsilon (block : ConstitutiveBlock) : ConstitutiveTensor :=
  fun i j => block (Sum.inl i) (Sum.inl j)

/-- Recover the electric-to-magnetic coupling block. -/
def blockXi (block : ConstitutiveBlock) : ConstitutiveTensor :=
  fun i j => block (Sum.inl i) (Sum.inr j)

/-- Recover the magnetic-to-electric coupling block. -/
def blockZeta (block : ConstitutiveBlock) : ConstitutiveTensor :=
  fun i j => block (Sum.inr i) (Sum.inl j)

/-- Recover the permeability block from a six-dimensional constitutive block. -/
def blockMu (block : ConstitutiveBlock) : ConstitutiveTensor :=
  fun i j => block (Sum.inr i) (Sum.inr j)

/-- Assemble the block from the four blocks extracted from it. -/
theorem block_from_components (block : ConstitutiveBlock) :
    bianisotropicConstitutiveBlock
        (blockEpsilon block) (blockMu block) (blockXi block) (blockZeta block) =
      block := by
  ext row column
  cases row <;> cases column <;> rfl

/-- Multiplication by the block is exactly the packed constitutive action. -/
theorem bianisotropicConstitutiveBlock_mulVec_pack
    (epsilon mu xi zeta : ConstitutiveTensor)
    (electric magnetic : ComplexSpatialVector) :
    (bianisotropicConstitutiveBlock epsilon mu xi zeta).mulVec
        (packSpatialPair electric magnetic) =
      packSpatialPair
        (epsilon.mulVec electric + xi.mulVec magnetic)
        (zeta.mulVec electric + mu.mulVec magnetic) := by
  rw [bianisotropicConstitutiveBlock, Matrix.fromBlocks_mulVec]
  funext row
  cases row <;> rfl

/-- Unpacking a block action recovers displacement and induction. -/
theorem block_mulVec_unpack
    (block : ConstitutiveBlock)
    (electric magnetic : ComplexSpatialVector) :
    unpackSpatialPair
        (block.mulVec (packSpatialPair electric magnetic)) =
      ((blockEpsilon block).mulVec electric +
          (blockXi block).mulVec magnetic,
        (blockZeta block).mulVec electric +
          (blockMu block).mulVec magnetic) := by
  rw [← block_from_components block]
  rw [bianisotropicConstitutiveBlock_mulVec_pack]
  rfl

/-- The block action is invariant under replacing a block by its four
component reconstruction. -/
theorem reconstructed_block_mulVec_pack
    (block : ConstitutiveBlock)
    (electric magnetic : ComplexSpatialVector) :
    (bianisotropicConstitutiveBlock
        (blockEpsilon block) (blockMu block) (blockXi block) (blockZeta block)).mulVec
        (packSpatialPair electric magnetic) =
      block.mulVec (packSpatialPair electric magnetic) := by
  rw [block_from_components block]

/-! ## Spatially varying block fields -/

/-- A spatially varying six-dimensional constitutive block. -/
abbrev ConstitutiveBlockField :=
  PhyslibSpace → ConstitutiveBlock

/-- A spatially varying packed electric/magnetic field. -/
abbrev ComplexSpatialBlockField :=
  PhyslibSpace → ConstitutiveBlockIndex → ℂ

/-- Pack two Physlib spatial fields into a six-dimensional field. -/
def packSpatialPairField
    (electric magnetic : ComplexSpatialField) :
    ComplexSpatialBlockField :=
  fun x => packSpatialPair (electric x) (magnetic x)

/-- The spatially varying block assembled from four coefficient fields. -/
def bianisotropicConstitutiveBlockField
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor) :
    ConstitutiveBlockField :=
  fun x => bianisotropicConstitutiveBlock
    (epsilon x) (mu x) (xi x) (zeta x)

/-- Extract the four coefficient fields from a block field. -/
def blockEpsilonField (block : ConstitutiveBlockField) :
    PhyslibSpace → ConstitutiveTensor :=
  fun x => blockEpsilon (block x)

def blockXiField (block : ConstitutiveBlockField) :
    PhyslibSpace → ConstitutiveTensor :=
  fun x => blockXi (block x)

def blockZetaField (block : ConstitutiveBlockField) :
    PhyslibSpace → ConstitutiveTensor :=
  fun x => blockZeta (block x)

def blockMuField (block : ConstitutiveBlockField) :
    PhyslibSpace → ConstitutiveTensor :=
  fun x => blockMu (block x)

/-- Component reconstruction for spatial block fields. -/
theorem blockField_from_components (block : ConstitutiveBlockField) :
    bianisotropicConstitutiveBlockField
        (blockEpsilonField block) (blockMuField block)
        (blockXiField block) (blockZetaField block) =
      block := by
  funext x
  exact block_from_components (block x)

/-- Pointwise six-dimensional action for spatial coefficient fields. -/
theorem blockField_mulVec_pack
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField) (x : PhyslibSpace) :
    (bianisotropicConstitutiveBlockField epsilon mu xi zeta x).mulVec
        (packSpatialPairField electric magnetic x) =
      packSpatialPair
        (constitutiveDisplacementField epsilon xi electric magnetic x)
        (constitutiveInductionField mu zeta electric magnetic x) := by
  exact bianisotropicConstitutiveBlock_mulVec_pack
    (epsilon x) (mu x) (xi x) (zeta x)
    (electric x) (magnetic x)

/-- The packed block action and the existing constitutive-field pair agree as
fields, not only pointwise. -/
theorem blockField_mulVec_pack_eq_constitutiveFields
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField) :
    (fun x =>
      (bianisotropicConstitutiveBlockField epsilon mu xi zeta x).mulVec
        (packSpatialPairField electric magnetic x)) =
      (fun x =>
        packSpatialPair
          (constitutiveDisplacementField epsilon xi electric magnetic x)
          (constitutiveInductionField mu zeta electric magnetic x)) := by
  funext x
  exact blockField_mulVec_pack epsilon mu xi zeta electric magnetic x

/-! ## Generic spatial Maxwell block view -/

/-- A packed electric/magnetic field over an arbitrary point type. -/
abbrev PackedConstitutiveField (Point : Type) :=
  Point → ConstitutiveBlockIndex → ℂ

/-- Pack two vector fields over an arbitrary point type. -/
def packPairField {Point : Type}
    (electric magnetic : Point → ComplexSpatialVector) :
    PackedConstitutiveField Point :=
  fun x => packSpatialPair (electric x) (magnetic x)

/-- The constitutive block field associated with four coefficient fields over
an arbitrary point type. -/
def bianisotropicConstitutiveBlockFieldAt {Point : Type}
    (epsilon mu xi zeta : Point → ConstitutiveTensor) :
    Point → ConstitutiveBlock :=
  fun x => bianisotropicConstitutiveBlock
    (epsilon x) (mu x) (xi x) (zeta x)

/-- The four Maxwell constitutive fields are exactly one six-dimensional block
action when the electric and magnetic fields are packed. -/
theorem SpatialBianisotropicSystem.constitutiveBlock_action
    {Point : Type} (system : SpatialBianisotropicSystem Point) (x : Point) :
    packSpatialPair (system.displacement x) (system.induction x) =
      (bianisotropicConstitutiveBlockFieldAt
          system.epsilon system.mu system.xi system.zeta x).mulVec
        (packSpatialPair (system.electric x) (system.magnetic x)) := by
  rw [system.displacement_eq x, system.induction_eq x]
  exact (bianisotropicConstitutiveBlock_mulVec_pack
    (system.epsilon x) (system.mu x) (system.xi x) (system.zeta x)
    (system.electric x) (system.magnetic x)).symm

/-- The same block identity holds as an equality of fields over the point
type, so it can be used without unfolding the Maxwell record. -/
theorem SpatialBianisotropicSystem.constitutiveBlock_field
    {Point : Type} (system : SpatialBianisotropicSystem Point) :
    (fun x => packSpatialPair (system.displacement x) (system.induction x)) =
      (fun x =>
        (bianisotropicConstitutiveBlockFieldAt
            system.epsilon system.mu system.xi system.zeta x).mulVec
          (packSpatialPair (system.electric x) (system.magnetic x))) := by
  funext x
  exact system.constitutiveBlock_action x

/-! ## Componentwise regularity -/

/-- Coefficient regularity for a spatial six-dimensional constitutive block. -/
structure ConstitutiveBlockRegularity
    (blockField : ConstitutiveBlockField) : Prop where
  real_contDiff :
    ∀ row column, ContDiff ℝ 2 (fun x => (blockField x row column).re)
  imag_contDiff :
    ∀ row column, ContDiff ℝ 2 (fun x => (blockField x row column).im)

theorem blockEpsilonField_regular
    {block : ConstitutiveBlockField}
    (hblock : ConstitutiveBlockRegularity block) :
    ConstitutiveTensorRegularity (blockEpsilonField block) := by
  constructor <;> intro i j
  · exact hblock.real_contDiff (Sum.inl i) (Sum.inl j)
  · exact hblock.imag_contDiff (Sum.inl i) (Sum.inl j)

theorem blockXiField_regular
    {block : ConstitutiveBlockField}
    (hblock : ConstitutiveBlockRegularity block) :
    ConstitutiveTensorRegularity (blockXiField block) := by
  constructor <;> intro i j
  · exact hblock.real_contDiff (Sum.inl i) (Sum.inr j)
  · exact hblock.imag_contDiff (Sum.inl i) (Sum.inr j)

theorem blockZetaField_regular
    {block : ConstitutiveBlockField}
    (hblock : ConstitutiveBlockRegularity block) :
    ConstitutiveTensorRegularity (blockZetaField block) := by
  constructor <;> intro i j
  · exact hblock.real_contDiff (Sum.inr i) (Sum.inl j)
  · exact hblock.imag_contDiff (Sum.inr i) (Sum.inl j)

theorem blockMuField_regular
    {block : ConstitutiveBlockField}
    (hblock : ConstitutiveBlockRegularity block) :
    ConstitutiveTensorRegularity (blockMuField block) := by
  constructor <;> intro i j
  · exact hblock.real_contDiff (Sum.inr i) (Sum.inr j)
  · exact hblock.imag_contDiff (Sum.inr i) (Sum.inr j)

/-- Four regular three-dimensional coefficient fields induce a regular
six-dimensional constitutive block field. -/
theorem blockRegularity_of_components
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (hepsilon : ConstitutiveTensorRegularity epsilon)
    (hmu : ConstitutiveTensorRegularity mu)
    (hxi : ConstitutiveTensorRegularity xi)
    (hzeta : ConstitutiveTensorRegularity zeta) :
    ConstitutiveBlockRegularity
      (bianisotropicConstitutiveBlockField epsilon mu xi zeta) := by
  constructor <;> intro row column <;> cases row <;> cases column
  · exact hepsilon.real_contDiff _ _
  · exact hxi.real_contDiff _ _
  · exact hzeta.real_contDiff _ _
  · exact hmu.real_contDiff _ _
  · exact hepsilon.imag_contDiff _ _
  · exact hxi.imag_contDiff _ _
  · exact hzeta.imag_contDiff _ _
  · exact hmu.imag_contDiff _ _



/-! ## Block-defined displacement and induction fields -/

/-- Displacement obtained by applying a spatial constitutive block to packed
electric and magnetic fields and unpacking the electric component. -/
def blockDisplacementField
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) : ComplexSpatialField :=
  fun x =>
    (unpackSpatialPair
      ((block x).mulVec (packSpatialPair (electric x) (magnetic x)))).1

/-- Induction obtained by applying a spatial constitutive block to packed
electric and magnetic fields and unpacking the magnetic component. -/
def blockInductionField
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) : ComplexSpatialField :=
  fun x =>
    (unpackSpatialPair
      ((block x).mulVec (packSpatialPair (electric x) (magnetic x)))).2

/-- The block-defined displacement is exactly the displacement obtained from
the extracted epsilon and xi coefficient fields. -/
theorem blockDisplacementField_eq_constitutive
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) :
    blockDisplacementField block electric magnetic =
      constitutiveDisplacementField
        (blockEpsilonField block) (blockXiField block) electric magnetic := by
  funext x
  exact congrArg Prod.fst
    (block_mulVec_unpack (block x) (electric x) (magnetic x))

/-- The block-defined induction is exactly the induction obtained from the
extracted zeta and mu coefficient fields. -/
theorem blockInductionField_eq_constitutive
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) :
    blockInductionField block electric magnetic =
      constitutiveInductionField
        (blockMuField block) (blockZetaField block) electric magnetic := by
  funext x
  exact congrArg Prod.snd
    (block_mulVec_unpack (block x) (electric x) (magnetic x))

theorem blockDisplacementField_regular
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (helectric : ComplexSpatialRegularity electric)
    (hmagnetic : ComplexSpatialRegularity magnetic) :
    ComplexSpatialRegularity (blockDisplacementField block electric magnetic) := by
  rw [blockDisplacementField_eq_constitutive]
  exact constitutiveDisplacementField_regular
    (blockEpsilonField block) (blockXiField block) electric magnetic
    (blockEpsilonField_regular hblock) (blockXiField_regular hblock)
    helectric hmagnetic

theorem blockInductionField_regular
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (helectric : ComplexSpatialRegularity electric)
    (hmagnetic : ComplexSpatialRegularity magnetic) :
    ComplexSpatialRegularity (blockInductionField block electric magnetic) := by
  rw [blockInductionField_eq_constitutive]
  exact constitutiveInductionField_regular
    (blockMuField block) (blockZetaField block) electric magnetic
    (blockMuField_regular hblock) (blockZetaField_regular hblock)
    helectric hmagnetic

/-! ## Block-based Physlib Maxwell constructors -/

/-- Build a regular manufactured-source Physlib system directly from one
six-dimensional constitutive block field. -/
def PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_block_regular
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
    PhyslibSmoothBianisotropicSystem :=
  PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_constitutive_regular
    omega (blockEpsilonField block) (blockMuField block)
      (blockXiField block) (blockZetaField block)
      electric magnetic
      (blockEpsilonField_regular hblock)
      (blockMuField_regular hblock)
      (blockXiField_regular hblock)
      (blockZetaField_regular hblock)
      electric_regular magnetic_regular magnetic_curl_regular homega hfaraday

/-- Build a source-free regular Physlib system directly from one six-dimensional
constitutive block field. -/
def PhyslibSmoothBianisotropicSystem.ofSourceFree_of_block_regular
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
    PhyslibSmoothBianisotropicSystem :=
  PhyslibSmoothBianisotropicSystem.ofSourceFree_of_constitutive_regular
    omega (blockEpsilonField block) (blockMuField block)
      (blockXiField block) (blockZetaField block)
      electric magnetic
      (blockEpsilonField_regular hblock)
      (blockMuField_regular hblock)
      (blockXiField_regular hblock)
      (blockZetaField_regular hblock)
      electric_regular magnetic_regular magnetic_curl_regular homega
      hfaraday hampere hgaussElectric

/-- C3 convenience constructor for a manufactured-source system specified by
one block field. -/
def PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_block_regularC3
    (omega : ℝ)
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularityN 3 magnetic)
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) •
        constitutiveInductionField (blockMuField block) (blockZetaField block)
          electric magnetic x) :
    PhyslibSmoothBianisotropicSystem :=
  PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_block_regular
    omega block electric magnetic hblock electric_regular
    magnetic_regular.to_order_two (complexCurl_regular_of_three magnetic_regular)
    homega hfaraday

/-- C3 convenience constructor for a source-free system specified by one block
field. -/
def PhyslibSmoothBianisotropicSystem.ofSourceFree_of_block_regularC3
    (omega : ℝ)
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularityN 3 magnetic)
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
    PhyslibSmoothBianisotropicSystem :=
  PhyslibSmoothBianisotropicSystem.ofSourceFree_of_block_regular
    omega block electric magnetic hblock electric_regular
    magnetic_regular.to_order_two (complexCurl_regular_of_three magnetic_regular)
    homega hfaraday hampere hgaussElectric


/-! ## Constructors with block-level Maxwell hypotheses -/

/-- Sourceful constructor whose Faraday hypothesis is stated directly using
the block-defined induction field. -/
def PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_block_action_regular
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
    PhyslibSmoothBianisotropicSystem := by
  apply PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_block_regular
    omega block electric magnetic hblock electric_regular magnetic_regular
      magnetic_curl_regular homega
  intro x
  rw [← blockInductionField_eq_constitutive]
  exact hfaraday x

/-- Source-free constructor whose Faraday, Ampere, and electric Gauss
hypotheses are all stated using the block-defined D and B fields. -/
def PhyslibSmoothBianisotropicSystem.ofSourceFree_of_block_action_regular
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
    PhyslibSmoothBianisotropicSystem := by
  apply PhyslibSmoothBianisotropicSystem.ofSourceFree_of_block_regular
    omega block electric magnetic hblock electric_regular magnetic_regular
      magnetic_curl_regular homega
  · intro x
    rw [← blockInductionField_eq_constitutive]
    exact hfaraday x
  · intro x
    rw [← blockDisplacementField_eq_constitutive]
    exact hampere x
  · intro x
    rw [← blockDisplacementField_eq_constitutive]
    exact hgaussElectric x

/-- C3 sourceful constructor with block-level Faraday hypothesis. -/
def PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_block_action_regularC3
    (omega : ℝ)
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularityN 3 magnetic)
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) • blockInductionField block electric magnetic x) :
    PhyslibSmoothBianisotropicSystem := by
  apply PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_block_action_regular
    omega block electric magnetic hblock electric_regular
      magnetic_regular.to_order_two
      (complexCurl_regular_of_three magnetic_regular) homega
  exact hfaraday

/-- C3 source-free constructor with block-level Maxwell hypotheses. -/
def PhyslibSmoothBianisotropicSystem.ofSourceFree_of_block_action_regularC3
    (omega : ℝ)
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularityN 3 magnetic)
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) • blockInductionField block electric magnetic x)
    (hampere : ∀ x, complexCurl magnetic x =
      (0 : ComplexSpatialVector) - (-Complex.I * (omega : ℂ)) •
        blockDisplacementField block electric magnetic x)
    (hgaussElectric : ∀ x, complexDiv
      (blockDisplacementField block electric magnetic) x = 0) :
    PhyslibSmoothBianisotropicSystem := by
  apply PhyslibSmoothBianisotropicSystem.ofSourceFree_of_block_action_regular
    omega block electric magnetic hblock electric_regular
      magnetic_regular.to_order_two
      (complexCurl_regular_of_three magnetic_regular) homega
  · exact hfaraday
  · exact hampere
  · exact hgaussElectric

end
end MaxwellBridge
end LeanPolar
