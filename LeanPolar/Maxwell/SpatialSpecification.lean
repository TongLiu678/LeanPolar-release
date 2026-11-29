module

public import LeanPolar.Maxwell.BianisotropicMedium

/-!
# A spatial, source-aware Maxwell specification layer

The earlier Maxwell files describe homogeneous plane waves by algebraic curl
equations.  This file adds the next semantic layer: spatial fields, material
coefficient fields, sources, and the four frequency-domain Maxwell equations.

The differential operators are supplied by a `SpatialMaxwellOperators` record.
This keeps the specification independent of a particular calculus backend and
also makes the assumptions explicit.  A concrete backend (for example
Physlib's `Space.curl` and `Space.div`) can instantiate the record once its
regularity and scalar-field conventions have been chosen.

This is intentionally a typed PDE specification, not an existence theorem,
boundary-value solver, or numerical refinement result.  In particular, no
claim is made that arbitrary coefficient fields have a solution.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

/-! ## Differential-operator contract -/

/-- The minimal calculus interface needed by the source-aware frequency-domain
Maxwell specification.  `div_curl` is the regularity-dependent identity that
will later be discharged by a concrete differential-calculus library. -/
structure SpatialMaxwellOperators (Point : Type) where
  curl : (Point → ComplexSpatialVector) → Point → ComplexSpatialVector
  div : (Point → ComplexSpatialVector) → Point → ℂ
  curl_add : forall (field1 field2 : Point → ComplexSpatialVector) (x : Point),
    curl (field1 + field2) x =
      curl field1 x + curl field2 x
  curl_smul : forall (a : ℂ) (field : Point → ComplexSpatialVector) (x : Point),
    curl (a • field) x = a • curl field x
  div_curl :
    ∀ (field : Point → ComplexSpatialVector) (x : Point),
      div (curl field) x = 0
  div_add :
    ∀ (field₁ field₂ : Point → ComplexSpatialVector) (x : Point),
      div (field₁ + field₂) x = div field₁ x + div field₂ x
  div_smul :
    ∀ (a : ℂ) (field : Point → ComplexSpatialVector) (x : Point),
      div (a • field) x = a * div field x

/-! ## Spatial constitutive and field data -/

/-- A source-aware, frequency-domain bianisotropic Maxwell system.

For the fixed time convention `exp(+i omega t)`, `curl` is the ordinary
complexified spatial derivative:

`curl E = -i omega B` and `curl H = J + i omega D`.
Ampere is stored equivalently as `J - (-i omega) D`, so the same explicit
coefficient appears in Faraday, manufactured sources, and continuity.
For a travelling phasor `exp(-i k dot x)`, cancelling `-i` recovers the
separate algebraic plane-wave equations; those are not spatial curl equations.

The constitutive equations are stored separately from Maxwell's differential
equations so that a future variable-coefficient or dispersive extension can
replace them without changing the source/field interface. -/
structure SpatialBianisotropicSystem (Point : Type) where
  omega : ℝ
  epsilon : Point → ConstitutiveTensor
  mu : Point → ConstitutiveTensor
  xi : Point → ConstitutiveTensor
  zeta : Point → ConstitutiveTensor
  electric : Point → ComplexSpatialVector
  magnetic : Point → ComplexSpatialVector
  displacement : Point → ComplexSpatialVector
  induction : Point → ComplexSpatialVector
  charge : Point → ℂ
  current : Point → ComplexSpatialVector
  operators : SpatialMaxwellOperators Point
  displacement_eq :
    ∀ x,
      displacement x =
        (epsilon x).mulVec (electric x) + (xi x).mulVec (magnetic x)
  induction_eq :
    ∀ x,
      induction x =
        (zeta x).mulVec (electric x) + (mu x).mulVec (magnetic x)
  faraday :
    ∀ x, operators.curl electric x = (-Complex.I * (omega : ℂ)) • induction x
  ampere :
    ∀ x,
      operators.curl magnetic x =
        current x - (-Complex.I * (omega : ℂ)) • displacement x
  gauss_electric :
    ∀ x, operators.div displacement x = charge x
  gauss_magnetic :
    ∀ x, operators.div induction x = 0

namespace SpatialBianisotropicSystem

/-- Source-free means both the charge and impressed current vanish pointwise.
This is a predicate rather than a separate structure so sourceful systems can
be specialized without duplicating the constitutive data. -/
def SourceFree {Point : Type} (system : SpatialBianisotropicSystem Point) : Prop :=
  (∀ x, system.charge x = 0) ∧
  (∀ x, system.current x = 0)

@[simp]
theorem sourceFree_gauss_electric
    {Point : Type} {system : SpatialBianisotropicSystem Point}
    (hsource : system.SourceFree) (x : Point) :
    system.operators.div system.displacement x = 0 := by
  rw [system.gauss_electric x, hsource.1 x]

@[simp]
theorem sourceFree_gauss_magnetic
    {Point : Type} {system : SpatialBianisotropicSystem Point}
    (_hsource : system.SourceFree) (x : Point) :
    system.operators.div system.induction x = 0 := by
  exact system.gauss_magnetic x

@[simp]
theorem sourceFree_ampere
    {Point : Type} {system : SpatialBianisotropicSystem Point}
    (hsource : system.SourceFree) (x : Point) :
    system.operators.curl system.magnetic x =
      -((-Complex.I * (system.omega : ℂ)) • system.displacement x) := by
  rw [system.ampere x, hsource.2 x]
  simp

theorem constitutive_displacement
    {Point : Type} (system : SpatialBianisotropicSystem Point) (x : Point) :
    system.displacement x =
      (system.epsilon x).mulVec (system.electric x) +
        (system.xi x).mulVec (system.magnetic x) :=
  system.displacement_eq x

theorem constitutive_induction
    {Point : Type} (system : SpatialBianisotropicSystem Point) (x : Point) :
    system.induction x =
      (system.zeta x).mulVec (system.electric x) +
        (system.mu x).mulVec (system.magnetic x) :=
  system.induction_eq x

/-! These named projections give later differential-calculus bridges a stable
API without unfolding the structure representation. -/

theorem curl_electric_eq_frequency_induction
    {Point : Type} (system : SpatialBianisotropicSystem Point) (x : Point) :
    system.operators.curl system.electric x =
      (-Complex.I * (system.omega : ℂ)) • system.induction x :=
  system.faraday x

theorem curl_magnetic_eq_source_minus_frequency_displacement
    {Point : Type} (system : SpatialBianisotropicSystem Point) (x : Point) :
    system.operators.curl system.magnetic x =
      system.current x - (-Complex.I * (system.omega : ℂ)) • system.displacement x :=
  system.ampere x

/-- Ampere in the usual plus-`i omega` form for `exp(+i omega t)`. -/
theorem curl_magnetic_eq_source_plus_imaginary_frequency_displacement
    {Point : Type} (system : SpatialBianisotropicSystem Point) (x : Point) :
    system.operators.curl system.magnetic x =
      system.current x + (Complex.I * (system.omega : ℂ)) •
        system.displacement x := by
  simpa only [neg_mul, neg_smul, sub_neg_eq_add] using system.ampere x

/-! ## Differential conservation -/

theorem div_sub
    {Point : Type} (operators : SpatialMaxwellOperators Point)
    (field₁ field₂ : Point → ComplexSpatialVector) (x : Point) :
    operators.div (field₁ - field₂) x =
      operators.div field₁ x - operators.div field₂ x := by
  rw [sub_eq_add_neg, operators.div_add,
    ← neg_one_smul ℂ field₂, operators.div_smul]
  ring

/-- The frequency-domain continuity equation forced by Ampère and Gauss.

This is a compatibility theorem for the typed specification: impressed current
divergence equals `-i omega` times charge density.  It is not a time-domain
continuity theorem and does not assert existence of fields. -/
theorem continuity_equation
    {Point : Type} (system : SpatialBianisotropicSystem Point) (x : Point) :
    system.operators.div system.current x =
      (-Complex.I * (system.omega : ℂ)) * system.charge x := by
  have h := system.operators.div_curl system.magnetic x
  have hcurl :
      system.operators.curl system.magnetic =
        system.current - (-Complex.I * (system.omega : ℂ)) • system.displacement := by
    funext y
    exact system.ampere y
  rw [hcurl, SpatialBianisotropicSystem.div_sub system.operators,
    system.operators.div_smul, system.gauss_electric x] at h
  exact sub_eq_zero.mp h

/- The magnetic Gauss law is also forced by Faraday and the differential
compatibility identity when the frequency is nonzero.  The structure keeps
`gauss_magnetic` as an explicit Maxwell projection, while this theorem records
the independent derivation so the redundancy is machine-checked. -/
theorem derived_gauss_magnetic
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    (homega : system.omega ≠ 0) (x : Point) :
    system.operators.div system.induction x = 0 := by
  have h := system.operators.div_curl system.electric x
  have hcurl :
      system.operators.curl system.electric =
        (-Complex.I * (system.omega : ℂ)) • system.induction := by
    funext y
    exact system.faraday y
  rw [hcurl, system.operators.div_smul] at h
  have hω : (-Complex.I * (system.omega : ℂ)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr homega)
  exact (mul_eq_zero.mp h).resolve_left hω

theorem sourceFree_continuity
    {Point : Type} {system : SpatialBianisotropicSystem Point}
    (hsource : system.SourceFree) (x : Point) :
    system.operators.div system.current x = 0 := by
  rw [continuity_equation, hsource.1]
  simp

end SpatialBianisotropicSystem

end
end MaxwellBridge
end LeanPolar
