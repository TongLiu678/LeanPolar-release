module

public import LeanPolar.Maxwell.BianisotropicBlockPlaneWave

/-!
# Residual and modal interfaces for block-form Maxwell waves

The six-dimensional constitutive block gives a natural residual for the two
frequency-domain curl equations.  A zero residual is equivalent to the
existing block-form plane-wave record, and a nonzero zero-residual field is a
mode in the algebraic dispersion kernel.  No determinant nonvanishing or
PDE/eigenmode existence claim is made here.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

/-- The paired Faraday/Ampere residual for a homogeneous block medium. -/
def blockMaxwellResidual
    (block : ConstitutiveBlock) (omega : ℝ)
    (k : ComplexSpatialVector)
    (electric magnetic : ComplexSpatialVector) :
    ComplexSpatialVector × ComplexSpatialVector :=
  (crossProduct k electric -
      (omega : ℂ) • blockMagneticInduction block electric magnetic,
    crossProduct k magnetic +
      (omega : ℂ) • blockElectricDisplacement block electric magnetic)

/-- Vanishing of the packed residual is exactly the two block Maxwell
equations, with Ampere written in its equivalent negative-frequency form. -/
theorem blockMaxwellResidual_eq_zero_iff
    (block : ConstitutiveBlock) (omega : ℝ)
    (k : ComplexSpatialVector)
    (electric magnetic : ComplexSpatialVector) :
    blockMaxwellResidual block omega k electric magnetic = (0, 0) ↔
      crossProduct k electric =
        (omega : ℂ) • blockMagneticInduction block electric magnetic ∧
      crossProduct k magnetic =
        (-((omega : ℂ))) • blockElectricDisplacement block electric magnetic := by
  constructor
  · intro h
    have hFaraday := congrArg Prod.fst h
    have hAmpere := congrArg Prod.snd h
    dsimp [blockMaxwellResidual] at hFaraday hAmpere
    refine ⟨sub_eq_zero.mp hFaraday, ?_⟩
    calc
      crossProduct k magnetic =
          -((omega : ℂ) • blockElectricDisplacement block electric magnetic) :=
        eq_neg_of_add_eq_zero_left hAmpere
      _ = (-((omega : ℂ))) • blockElectricDisplacement block electric magnetic := by
        exact (neg_smul (omega : ℂ)
          (blockElectricDisplacement block electric magnetic)).symm
  · rintro ⟨hFaraday, hAmpere⟩
    apply Prod.ext
    · dsimp [blockMaxwellResidual]
      exact sub_eq_zero.mpr hFaraday
    · dsimp [blockMaxwellResidual]
      rw [hAmpere]
      simp

/-- Every block-form plane wave has zero packed Maxwell residual. -/
theorem ConstitutiveBlockPlaneWave.residual_eq_zero
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : ConstitutiveBlockPlaneWave block omega k) :
    blockMaxwellResidual block omega k wave.electric wave.magnetic = (0, 0) :=
  blockMaxwellResidual_eq_zero_iff block omega k wave.electric wave.magnetic |>.2
    ⟨wave.faraday, wave.ampere⟩

/-- Build a block-form plane wave from a zero residual. -/
def ConstitutiveBlockPlaneWave.ofResidual
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (electric magnetic : ComplexSpatialVector)
    (hresidual :
      blockMaxwellResidual block omega k electric magnetic = (0, 0)) :
    ConstitutiveBlockPlaneWave block omega k :=
  let heq :=
    (blockMaxwellResidual_eq_zero_iff block omega k electric magnetic).1 hresidual
  { electric := electric
    magnetic := magnetic
    faraday := heq.1
    ampere := heq.2 }

/-- A nonzero element of the zero-residual kernel is an algebraic Maxwell
mode.  The nonzero condition prevents the zero field from being called a
physical mode, while deliberately leaving spectral existence separate. -/
structure ConstitutiveBlockMode
    (block : ConstitutiveBlock) (omega : ℝ)
    (k : ComplexSpatialVector) where
  electric : ComplexSpatialVector
  magnetic : ComplexSpatialVector
  nonzero : packSpatialPair electric magnetic ≠ 0
  residual_eq_zero :
    blockMaxwellResidual block omega k electric magnetic = (0, 0)

namespace ConstitutiveBlockMode

/-- Every nonzero block plane wave determines a block Maxwell mode. -/
def ofPlaneWave
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : ConstitutiveBlockPlaneWave block omega k)
    (hnonzero : packSpatialPair wave.electric wave.magnetic ≠ 0) :
    ConstitutiveBlockMode block omega k :=
  { electric := wave.electric
    magnetic := wave.magnetic
    nonzero := hnonzero
    residual_eq_zero := wave.residual_eq_zero }

/-- A block Maxwell mode can be re-exposed as a plane-wave record. -/
def toPlaneWave
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (mode : ConstitutiveBlockMode block omega k) :
    ConstitutiveBlockPlaneWave block omega k :=
  ConstitutiveBlockPlaneWave.ofResidual mode.electric mode.magnetic
    mode.residual_eq_zero

@[simp]
theorem toPlaneWave_electric
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (mode : ConstitutiveBlockMode block omega k) :
    mode.toPlaneWave.electric = mode.electric := rfl

@[simp]
theorem toPlaneWave_magnetic
    {block : ConstitutiveBlock} {omega : ℝ}
    {k : ComplexSpatialVector}
    (mode : ConstitutiveBlockMode block omega k) :
    mode.toPlaneWave.magnetic = mode.magnetic := rfl

end ConstitutiveBlockMode

end
end MaxwellBridge
end LeanPolar

