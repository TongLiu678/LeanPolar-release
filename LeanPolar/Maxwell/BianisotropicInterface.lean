module

public import LeanPolar.Maxwell.BianisotropicBlock

/-!
# Interface traces for piecewise bianisotropic media

This module gives a typed two-sided interface specification for arbitrary
spatial bianisotropic Maxwell systems. Each side carries a six-dimensional
constitutive block, and the interface records the four frequency-domain jump
conditions, including optional electric and dual magnetic surface sources.

Setting all surface-source fields to zero yields the usual tangential E/H and
normal D/B continuity statements. The module is intentionally a trace and
jump specification: it does not claim weak-trace existence, boundary-value
solvability, PDE existence or uniqueness, or numerical convergence.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

/-! ## Side traces and their block action -/

/-- Electromagnetic fields presented on one side of an interface. -/
structure MaxwellInterfaceTrace (Surface : Type) where
  electric : Surface → ComplexSpatialVector
  magnetic : Surface → ComplexSpatialVector
  displacement : Surface → ComplexSpatialVector
  induction : Surface → ComplexSpatialVector
  block : Surface → ConstitutiveBlock
  constitutive_action :
    ∀ x,
      packSpatialPair (displacement x) (induction x) =
        (block x).mulVec (packSpatialPair (electric x) (magnetic x))

namespace MaxwellInterfaceTrace

/-- Restrict a spatial Maxwell system to a chosen interface embedding. The
block action is inherited from the six-dimensional system theorem. -/
def ofSystem {Point Surface : Type}
    (system : SpatialBianisotropicSystem Point)
    (embedding : Surface → Point) : MaxwellInterfaceTrace Surface where
  electric := fun x => system.electric (embedding x)
  magnetic := fun x => system.magnetic (embedding x)
  displacement := fun x => system.displacement (embedding x)
  induction := fun x => system.induction (embedding x)
  block := fun x =>
    bianisotropicConstitutiveBlockFieldAt
      system.epsilon system.mu system.xi system.zeta (embedding x)
  constitutive_action := by
    intro x
    exact system.constitutiveBlock_action (embedding x)

@[simp]
theorem ofSystem_electric {Point Surface : Type}
    (system : SpatialBianisotropicSystem Point)
    (embedding : Surface → Point) (x : Surface) :
    (ofSystem system embedding).electric x = system.electric (embedding x) := rfl

@[simp]
theorem ofSystem_magnetic {Point Surface : Type}
    (system : SpatialBianisotropicSystem Point)
    (embedding : Surface → Point) (x : Surface) :
    (ofSystem system embedding).magnetic x = system.magnetic (embedding x) := rfl

@[simp]
theorem ofSystem_displacement {Point Surface : Type}
    (system : SpatialBianisotropicSystem Point)
    (embedding : Surface → Point) (x : Surface) :
    (ofSystem system embedding).displacement x =
      system.displacement (embedding x) := rfl

@[simp]
theorem ofSystem_induction {Point Surface : Type}
    (system : SpatialBianisotropicSystem Point)
    (embedding : Surface → Point) (x : Surface) :
    (ofSystem system embedding).induction x =
      system.induction (embedding x) := rfl

theorem ofSystem_action {Point Surface : Type}
    (system : SpatialBianisotropicSystem Point)
    (embedding : Surface → Point) (x : Surface) :
    packSpatialPair ((ofSystem system embedding).displacement x)
        ((ofSystem system embedding).induction x) =
      ((ofSystem system embedding).block x).mulVec
        (packSpatialPair ((ofSystem system embedding).electric x)
          ((ofSystem system embedding).magnetic x)) := by
  exact system.constitutiveBlock_action (embedding x)

end MaxwellInterfaceTrace

/-! ## Generic interface jump data -/

/-- A two-sided Maxwell interface. surfaceCurrent is the ordinary electric
surface current and surfaceMagneticCurrent is the dual magnetic current.
The two charge fields are the corresponding normal-flux jumps. -/
structure MaxwellInterfaceData (Surface : Type) where
  normal : Surface → ComplexSpatialVector
  normal_ne_zero : ∀ x, normal x ≠ 0
  minus : MaxwellInterfaceTrace Surface
  plus : MaxwellInterfaceTrace Surface
  surfaceCharge : Surface → ℂ
  surfaceCurrent : Surface → ComplexSpatialVector
  surfaceMagneticCharge : Surface → ℂ
  surfaceMagneticCurrent : Surface → ComplexSpatialVector
  electric_tangential_jump :
    ∀ x,
      crossProduct (normal x)
          (plus.electric x - minus.electric x) =
        surfaceMagneticCurrent x
  magnetic_tangential_jump :
    ∀ x,
      crossProduct (normal x)
          (plus.magnetic x - minus.magnetic x) =
        surfaceCurrent x
  displacement_normal_jump :
    ∀ x,
      complexBilinearDot (normal x)
          (plus.displacement x - minus.displacement x) =
        surfaceCharge x
  induction_normal_jump :
    ∀ x,
      complexBilinearDot (normal x)
          (plus.induction x - minus.induction x) =
        surfaceMagneticCharge x

namespace MaxwellInterfaceData

/-- With all surface sources zero, the interface conditions reduce to the four
usual tangential/normal continuities. -/
theorem no_surface_sources
    {Surface : Type} (data : MaxwellInterfaceData Surface)
    (hcharge : ∀ x, data.surfaceCharge x = 0)
    (hcurrent : ∀ x, data.surfaceCurrent x = 0)
    (hmagneticCharge : ∀ x, data.surfaceMagneticCharge x = 0)
    (hmagneticCurrent : ∀ x, data.surfaceMagneticCurrent x = 0) :
    ∀ x,
      crossProduct (data.normal x)
          (data.plus.electric x - data.minus.electric x) = 0 ∧
      crossProduct (data.normal x)
          (data.plus.magnetic x - data.minus.magnetic x) = 0 ∧
      complexBilinearDot (data.normal x)
          (data.plus.displacement x - data.minus.displacement x) = 0 ∧
      complexBilinearDot (data.normal x)
          (data.plus.induction x - data.minus.induction x) = 0 := by
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [data.electric_tangential_jump x, hmagneticCurrent x]
  · rw [data.magnetic_tangential_jump x, hcurrent x]
  · rw [data.displacement_normal_jump x, hcharge x]
  · rw [data.induction_normal_jump x, hmagneticCharge x]

theorem electric_tangential_continuous_of_no_magnetic_surface_current
    {Surface : Type} (data : MaxwellInterfaceData Surface)
    (hmagneticCurrent : ∀ x, data.surfaceMagneticCurrent x = 0) (x : Surface) :
    crossProduct (data.normal x)
        (data.plus.electric x - data.minus.electric x) = 0 := by
  rw [data.electric_tangential_jump x, hmagneticCurrent x]

theorem magnetic_tangential_continuous_of_no_surface_current
    {Surface : Type} (data : MaxwellInterfaceData Surface)
    (hcurrent : ∀ x, data.surfaceCurrent x = 0) (x : Surface) :
    crossProduct (data.normal x)
        (data.plus.magnetic x - data.minus.magnetic x) = 0 := by
  rw [data.magnetic_tangential_jump x, hcurrent x]

theorem displacement_normal_continuous_of_no_surface_charge
    {Surface : Type} (data : MaxwellInterfaceData Surface)
    (hcharge : ∀ x, data.surfaceCharge x = 0) (x : Surface) :
    complexBilinearDot (data.normal x)
        (data.plus.displacement x - data.minus.displacement x) = 0 := by
  rw [data.displacement_normal_jump x, hcharge x]

theorem induction_normal_continuous_of_no_magnetic_surface_charge
    {Surface : Type} (data : MaxwellInterfaceData Surface)
    (hcharge : ∀ x, data.surfaceMagneticCharge x = 0) (x : Surface) :
    complexBilinearDot (data.normal x)
        (data.plus.induction x - data.minus.induction x) = 0 := by
  rw [data.induction_normal_jump x, hcharge x]

end MaxwellInterfaceData

/-! ## Piecewise spatial systems -/

/-- Two arbitrary spatial bianisotropic Maxwell systems joined along a typed
interface. The systems may have different coefficient fields; only their
declared traces and jump conditions are shared. -/
structure PiecewiseSpatialBianisotropicInterface
    (Point Surface : Type) where
  minus : SpatialBianisotropicSystem Point
  plus : SpatialBianisotropicSystem Point
  minusEmbedding : Surface → Point
  plusEmbedding : Surface → Point
  frequency_match : minus.omega = plus.omega
  normal : Surface → ComplexSpatialVector
  normal_ne_zero : ∀ x, normal x ≠ 0
  surfaceCharge : Surface → ℂ
  surfaceCurrent : Surface → ComplexSpatialVector
  surfaceMagneticCharge : Surface → ℂ
  surfaceMagneticCurrent : Surface → ComplexSpatialVector
  electric_tangential_jump :
    ∀ x,
      crossProduct (normal x)
          (plus.electric (plusEmbedding x) - minus.electric (minusEmbedding x)) =
        surfaceMagneticCurrent x
  magnetic_tangential_jump :
    ∀ x,
      crossProduct (normal x)
          (plus.magnetic (plusEmbedding x) - minus.magnetic (minusEmbedding x)) =
        surfaceCurrent x
  displacement_normal_jump :
    ∀ x,
      complexBilinearDot (normal x)
          (plus.displacement (plusEmbedding x) -
            minus.displacement (minusEmbedding x)) =
        surfaceCharge x
  induction_normal_jump :
    ∀ x,
      complexBilinearDot (normal x)
          (plus.induction (plusEmbedding x) -
            minus.induction (minusEmbedding x)) =
        surfaceMagneticCharge x

namespace PiecewiseSpatialBianisotropicInterface

/-- Construct a piecewise arbitrary-medium interface from four homogeneous
(no-surface-source) jump conditions.  The constructor is a gluing operation
for the declared pointwise systems; it does not assert existence of a weak
trace or a boundary-value solution. -/
def ofNoSurfaceSources
    {Point Surface : Type}
    (minus plus : SpatialBianisotropicSystem Point)
    (minusEmbedding plusEmbedding : Surface → Point)
    (frequency_match : minus.omega = plus.omega)
    (normal : Surface → ComplexSpatialVector)
    (normal_ne_zero : forall x, Not (normal x = 0))
    (electric_continuity :
      forall x,
        crossProduct (normal x)
            (plus.electric (plusEmbedding x) -
              minus.electric (minusEmbedding x)) = 0)
    (magnetic_continuity :
      forall x,
        crossProduct (normal x)
            (plus.magnetic (plusEmbedding x) -
              minus.magnetic (minusEmbedding x)) = 0)
    (displacement_continuity :
      forall x,
        complexBilinearDot (normal x)
            (plus.displacement (plusEmbedding x) -
              minus.displacement (minusEmbedding x)) = 0)
    (induction_continuity :
      forall x,
        complexBilinearDot (normal x)
            (plus.induction (plusEmbedding x) -
              minus.induction (minusEmbedding x)) = 0) :
    PiecewiseSpatialBianisotropicInterface Point Surface where
  minus := minus
  plus := plus
  minusEmbedding := minusEmbedding
  plusEmbedding := plusEmbedding
  frequency_match := frequency_match
  normal := normal
  normal_ne_zero := normal_ne_zero
  surfaceCharge := fun _ => 0
  surfaceCurrent := fun _ => 0
  surfaceMagneticCharge := fun _ => 0
  surfaceMagneticCurrent := fun _ => 0
  electric_tangential_jump := by
    intro x
    simpa using electric_continuity x
  magnetic_tangential_jump := by
    intro x
    simpa using magnetic_continuity x
  displacement_normal_jump := by
    intro x
    simpa using displacement_continuity x
  induction_normal_jump := by
    intro x
    simpa using induction_continuity x

/-- The source-free gluing constructor exposes the four continuity conditions
through its reusable trace-level interface. -/
theorem ofNoSurfaceSources_no_surface_sources
    {Point Surface : Type}
    (minus plus : SpatialBianisotropicSystem Point)
    (minusEmbedding plusEmbedding : Surface → Point)
    (frequency_match : minus.omega = plus.omega)
    (normal : Surface → ComplexSpatialVector)
    (normal_ne_zero : forall x, Not (normal x = 0))
    (electric_continuity :
      forall x,
        crossProduct (normal x)
            (plus.electric (plusEmbedding x) -
              minus.electric (minusEmbedding x)) = 0)
    (magnetic_continuity :
      forall x,
        crossProduct (normal x)
            (plus.magnetic (plusEmbedding x) -
              minus.magnetic (minusEmbedding x)) = 0)
    (displacement_continuity :
      forall x,
        complexBilinearDot (normal x)
            (plus.displacement (plusEmbedding x) -
              minus.displacement (minusEmbedding x)) = 0)
    (induction_continuity :
      forall x,
        complexBilinearDot (normal x)
            (plus.induction (plusEmbedding x) -
              minus.induction (minusEmbedding x)) = 0) :
    forall x,
      crossProduct (normal x)
          (plus.electric (plusEmbedding x) -
            minus.electric (minusEmbedding x)) = 0 ∧
      crossProduct (normal x)
          (plus.magnetic (plusEmbedding x) -
            minus.magnetic (minusEmbedding x)) = 0 ∧
      complexBilinearDot (normal x)
          (plus.displacement (plusEmbedding x) -
            minus.displacement (minusEmbedding x)) = 0 ∧
      complexBilinearDot (normal x)
          (plus.induction (plusEmbedding x) -
            minus.induction (minusEmbedding x)) = 0 := by
  intro x
  exact And.intro (electric_continuity x)
    (And.intro (magnetic_continuity x)
      (And.intro (displacement_continuity x) (induction_continuity x)))

/-- Construct a piecewise arbitrary-medium interface with explicitly supplied
surface sources and jump equations.  This is the sourceful counterpart of
ofNoSurfaceSources; it remains a pointwise interface specification. -/
def ofSurfaceSources
    {Point Surface : Type}
    (minus plus : SpatialBianisotropicSystem Point)
    (minusEmbedding plusEmbedding : Surface → Point)
    (frequency_match : minus.omega = plus.omega)
    (normal : Surface → ComplexSpatialVector)
    (normal_ne_zero : forall x, Not (normal x = 0))
    (surfaceCharge : Surface → ℂ)
    (surfaceCurrent : Surface → ComplexSpatialVector)
    (surfaceMagneticCharge : Surface → ℂ)
    (surfaceMagneticCurrent : Surface → ComplexSpatialVector)
    (electric_tangential_jump :
      forall x,
        crossProduct (normal x)
            (plus.electric (plusEmbedding x) -
              minus.electric (minusEmbedding x)) =
          surfaceMagneticCurrent x)
    (magnetic_tangential_jump :
      forall x,
        crossProduct (normal x)
            (plus.magnetic (plusEmbedding x) -
              minus.magnetic (minusEmbedding x)) =
          surfaceCurrent x)
    (displacement_normal_jump :
      forall x,
        complexBilinearDot (normal x)
            (plus.displacement (plusEmbedding x) -
              minus.displacement (minusEmbedding x)) =
          surfaceCharge x)
    (induction_normal_jump :
      forall x,
        complexBilinearDot (normal x)
            (plus.induction (plusEmbedding x) -
              minus.induction (minusEmbedding x)) =
          surfaceMagneticCharge x) :
    PiecewiseSpatialBianisotropicInterface Point Surface where
  minus := minus
  plus := plus
  minusEmbedding := minusEmbedding
  plusEmbedding := plusEmbedding
  frequency_match := frequency_match
  normal := normal
  normal_ne_zero := normal_ne_zero
  surfaceCharge := surfaceCharge
  surfaceCurrent := surfaceCurrent
  surfaceMagneticCharge := surfaceMagneticCharge
  surfaceMagneticCurrent := surfaceMagneticCurrent
  electric_tangential_jump := by
    intro x
    exact electric_tangential_jump x
  magnetic_tangential_jump := by
    intro x
    exact magnetic_tangential_jump x
  displacement_normal_jump := by
    intro x
    exact displacement_normal_jump x
  induction_normal_jump := by
    intro x
    exact induction_normal_jump x

/-- Convert the system-level interface to the reusable trace-level object. -/
def toInterfaceData
    {Point Surface : Type}
    (piece : PiecewiseSpatialBianisotropicInterface Point Surface) :
    MaxwellInterfaceData Surface where
  normal := piece.normal
  normal_ne_zero := piece.normal_ne_zero
  minus := MaxwellInterfaceTrace.ofSystem piece.minus piece.minusEmbedding
  plus := MaxwellInterfaceTrace.ofSystem piece.plus piece.plusEmbedding
  surfaceCharge := piece.surfaceCharge
  surfaceCurrent := piece.surfaceCurrent
  surfaceMagneticCharge := piece.surfaceMagneticCharge
  surfaceMagneticCurrent := piece.surfaceMagneticCurrent
  electric_tangential_jump := by
    intro x
    exact piece.electric_tangential_jump x
  magnetic_tangential_jump := by
    intro x
    exact piece.magnetic_tangential_jump x
  displacement_normal_jump := by
    intro x
    exact piece.displacement_normal_jump x
  induction_normal_jump := by
    intro x
    exact piece.induction_normal_jump x

@[simp]
theorem toInterfaceData_normal
    {Point Surface : Type}
    (piece : PiecewiseSpatialBianisotropicInterface Point Surface)
    (x : Surface) :
    piece.toInterfaceData.normal x = piece.normal x := rfl

theorem toInterfaceData_minus_action
    {Point Surface : Type}
    (piece : PiecewiseSpatialBianisotropicInterface Point Surface)
    (x : Surface) :
    packSpatialPair ((piece.toInterfaceData).minus.displacement x)
        ((piece.toInterfaceData).minus.induction x) =
      ((piece.toInterfaceData).minus.block x).mulVec
        (packSpatialPair ((piece.toInterfaceData).minus.electric x)
          ((piece.toInterfaceData).minus.magnetic x)) := by
  exact piece.minus.constitutiveBlock_action (piece.minusEmbedding x)

theorem toInterfaceData_plus_action
    {Point Surface : Type}
    (piece : PiecewiseSpatialBianisotropicInterface Point Surface)
    (x : Surface) :
    packSpatialPair ((piece.toInterfaceData).plus.displacement x)
        ((piece.toInterfaceData).plus.induction x) =
      ((piece.toInterfaceData).plus.block x).mulVec
        (packSpatialPair ((piece.toInterfaceData).plus.electric x)
          ((piece.toInterfaceData).plus.magnetic x)) := by
  exact piece.plus.constitutiveBlock_action (piece.plusEmbedding x)

theorem no_surface_sources
    {Point Surface : Type}
    (piece : PiecewiseSpatialBianisotropicInterface Point Surface)
    (hcharge : ∀ x, piece.surfaceCharge x = 0)
    (hcurrent : ∀ x, piece.surfaceCurrent x = 0)
    (hmagneticCharge : ∀ x, piece.surfaceMagneticCharge x = 0)
    (hmagneticCurrent : ∀ x, piece.surfaceMagneticCurrent x = 0) :
    ∀ x,
      crossProduct (piece.normal x)
          (piece.plus.electric (piece.plusEmbedding x) -
            piece.minus.electric (piece.minusEmbedding x)) = 0 ∧
      crossProduct (piece.normal x)
          (piece.plus.magnetic (piece.plusEmbedding x) -
            piece.minus.magnetic (piece.minusEmbedding x)) = 0 ∧
      complexBilinearDot (piece.normal x)
          (piece.plus.displacement (piece.plusEmbedding x) -
            piece.minus.displacement (piece.minusEmbedding x)) = 0 ∧
      complexBilinearDot (piece.normal x)
          (piece.plus.induction (piece.plusEmbedding x) -
            piece.minus.induction (piece.minusEmbedding x)) = 0 := by
  intro x
  exact MaxwellInterfaceData.no_surface_sources piece.toInterfaceData
    hcharge hcurrent hmagneticCharge hmagneticCurrent x

end PiecewiseSpatialBianisotropicInterface

end
end MaxwellBridge
end LeanPolar

