module

public import LeanPolar.Maxwell.BianisotropicBlock

/-!
# Homogeneous Maxwell waves driven directly by a constitutive block

The componentwise bianisotropic plane-wave equations and the packed
six-dimensional block equations describe the same object.  This module makes
that equivalence explicit, so a homogeneous wave can be specified by one
local constitutive block without unpacking it at every use site.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

/-! ## Pointwise block medium and its two constitutive actions -/

/-- The four component tensors represented by a six-dimensional block, viewed
as one homogeneous bianisotropic medium. -/
def mediumFromConstitutiveBlock (block : ConstitutiveBlock) :
    GeneralBianisotropicMedium where
  epsilon := blockEpsilon block
  mu := blockMu block
  xi := blockXi block
  zeta := blockZeta block

/-- Electric displacement obtained by applying and unpacking a block. -/
def blockElectricDisplacement
    (block : ConstitutiveBlock)
    (electric magnetic : ComplexSpatialVector) : ComplexSpatialVector :=
  (unpackSpatialPair
    (block.mulVec (packSpatialPair electric magnetic))).1

/-- Magnetic induction obtained by applying and unpacking a block. -/
def blockMagneticInduction
    (block : ConstitutiveBlock)
    (electric magnetic : ComplexSpatialVector) : ComplexSpatialVector :=
  (unpackSpatialPair
    (block.mulVec (packSpatialPair electric magnetic))).2

theorem blockElectricDisplacement_eq_medium
    (block : ConstitutiveBlock)
    (electric magnetic : ComplexSpatialVector) :
    blockElectricDisplacement block electric magnetic =
      electricDisplacement (mediumFromConstitutiveBlock block)
        electric magnetic := by
  rw [blockElectricDisplacement, block_mulVec_unpack]
  rfl

theorem blockMagneticInduction_eq_medium
    (block : ConstitutiveBlock)
    (electric magnetic : ComplexSpatialVector) :
    blockMagneticInduction block electric magnetic =
      magneticInduction (mediumFromConstitutiveBlock block)
        electric magnetic := by
  rw [blockMagneticInduction, block_mulVec_unpack]
  rfl

/-! ## Block-form plane waves -/

/-- A homogeneous frequency-domain bianisotropic wave stated directly using
the packed constitutive block. -/
structure ConstitutiveBlockPlaneWave
    (block : ConstitutiveBlock) (omega : ℝ)
    (k : ComplexSpatialVector) where
  electric : ComplexSpatialVector
  magnetic : ComplexSpatialVector
  faraday :
    crossProduct k electric =
      (omega : ℂ) • blockMagneticInduction block electric magnetic
  ampere :
    crossProduct k magnetic =
      (-((omega : ℂ))) • blockElectricDisplacement block electric magnetic

namespace ConstitutiveBlockPlaneWave

/-- Forget the packed presentation and recover the componentwise wave. -/
def toBianisotropicPlaneWave
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : ConstitutiveBlockPlaneWave block omega k) :
    GeneralBianisotropicPlaneWave
      (mediumFromConstitutiveBlock block) omega k :=
  { electric := wave.electric
    magnetic := wave.magnetic
    faraday := by
      rw [← blockMagneticInduction_eq_medium]
      exact wave.faraday
    ampere := by
      rw [← blockElectricDisplacement_eq_medium]
      exact wave.ampere }

@[simp]
theorem toBianisotropicPlaneWave_electric
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : ConstitutiveBlockPlaneWave block omega k) :
    wave.toBianisotropicPlaneWave.electric = wave.electric := rfl

@[simp]
theorem toBianisotropicPlaneWave_magnetic
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : ConstitutiveBlockPlaneWave block omega k) :
    wave.toBianisotropicPlaneWave.magnetic = wave.magnetic := rfl

/-- Repackage a componentwise wave whose medium comes from this block. -/
def ofBianisotropicPlaneWave
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave :
      GeneralBianisotropicPlaneWave
        (mediumFromConstitutiveBlock block) omega k) :
    ConstitutiveBlockPlaneWave block omega k :=
  { electric := wave.electric
    magnetic := wave.magnetic
    faraday := by
      rw [blockMagneticInduction_eq_medium]
      exact wave.faraday
    ampere := by
      rw [blockElectricDisplacement_eq_medium]
      exact wave.ampere }

@[simp]
theorem ofBianisotropicPlaneWave_electric
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave :
      GeneralBianisotropicPlaneWave
        (mediumFromConstitutiveBlock block) omega k) :
    (ofBianisotropicPlaneWave wave).electric = wave.electric := rfl

@[simp]
theorem ofBianisotropicPlaneWave_magnetic
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave :
      GeneralBianisotropicPlaneWave
        (mediumFromConstitutiveBlock block) omega k) :
    (ofBianisotropicPlaneWave wave).magnetic = wave.magnetic := rfl

/-- The two presentations are inverse up to their field data. -/
theorem of_to_fields
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : ConstitutiveBlockPlaneWave block omega k) :
    (ofBianisotropicPlaneWave wave.toBianisotropicPlaneWave).electric =
        wave.electric ∧
      (ofBianisotropicPlaneWave wave.toBianisotropicPlaneWave).magnetic =
        wave.magnetic := by
  constructor
  · calc
      (ofBianisotropicPlaneWave wave.toBianisotropicPlaneWave).electric =
          wave.toBianisotropicPlaneWave.electric :=
        ofBianisotropicPlaneWave_electric wave.toBianisotropicPlaneWave
      _ = wave.electric := toBianisotropicPlaneWave_electric wave
  · calc
      (ofBianisotropicPlaneWave wave.toBianisotropicPlaneWave).magnetic =
          wave.toBianisotropicPlaneWave.magnetic :=
        ofBianisotropicPlaneWave_magnetic wave.toBianisotropicPlaneWave
      _ = wave.magnetic := toBianisotropicPlaneWave_magnetic wave

theorem to_of_fields
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave :
      GeneralBianisotropicPlaneWave
        (mediumFromConstitutiveBlock block) omega k) :
    (ofBianisotropicPlaneWave wave).toBianisotropicPlaneWave.electric =
        wave.electric ∧
      (ofBianisotropicPlaneWave wave).toBianisotropicPlaneWave.magnetic =
        wave.magnetic := by
  constructor
  · calc
      (ofBianisotropicPlaneWave wave).toBianisotropicPlaneWave.electric =
          (ofBianisotropicPlaneWave wave).electric :=
        toBianisotropicPlaneWave_electric (ofBianisotropicPlaneWave wave)
      _ = wave.electric := ofBianisotropicPlaneWave_electric wave
  · calc
      (ofBianisotropicPlaneWave wave).toBianisotropicPlaneWave.magnetic =
          (ofBianisotropicPlaneWave wave).magnetic :=
        toBianisotropicPlaneWave_magnetic (ofBianisotropicPlaneWave wave)
      _ = wave.magnetic := ofBianisotropicPlaneWave_magnetic wave

end ConstitutiveBlockPlaneWave

end
end MaxwellBridge
end LeanPolar

