module

public import LeanPolar.Maxwell.SpatialSpecification
import Mathlib.Tactic.Ring

/-!
# Manufactured-source Maxwell systems for arbitrary spatial media

This module makes the arbitrary-coefficient scope of the spatial Maxwell
specification constructive.  Given any coefficient fields and electric and
magnetic fields, the displacement and induction are fixed by the
bianisotropic constitutive law.  If Faraday's law and the magnetic Gauss law
are supplied, the charge and current are defined by the remaining Maxwell
residuals, producing a full source-aware system.

This is a manufactured-solution construction, not a PDE existence theorem:
the coefficients and fields are inputs, and no claim is made that a chosen
field is a source-free solution or that a boundary-value problem is solvable.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

open SpatialBianisotropicSystem

/-! ## Constitutive fields and residual sources -/

def constitutiveDisplacementField
    {Point : Type} (epsilon xi : Point → ConstitutiveTensor)
    (electric magnetic : Point → ComplexSpatialVector) :
    Point → ComplexSpatialVector :=
  fun x => (epsilon x).mulVec (electric x) + (xi x).mulVec (magnetic x)

def constitutiveInductionField
    {Point : Type} (mu zeta : Point → ConstitutiveTensor)
    (electric magnetic : Point → ComplexSpatialVector) :
    Point → ComplexSpatialVector :=
  fun x => (zeta x).mulVec (electric x) + (mu x).mulVec (magnetic x)

def manufacturedCharge
    {Point : Type} (operators : SpatialMaxwellOperators Point)
    (displacement : Point → ComplexSpatialVector) : Point → ℂ :=
  fun x => operators.div displacement x

def manufacturedCurrent
    {Point : Type} (operators : SpatialMaxwellOperators Point)
    (omega : ℝ) (displacement magnetic : Point → ComplexSpatialVector) :
    Point → ComplexSpatialVector :=
  fun x => operators.curl magnetic x + (-Complex.I * (omega : ℂ)) • displacement x

/-! ## Full Maxwell construction -/

/-- Construct a full spatial bianisotropic Maxwell system with manufactured
sources.  The coefficient fields may vary arbitrarily over the point type.
Only Faraday and magnetic Gauss are assumptions; Ampere and electric Gauss
hold by the definitions of the manufactured current and charge. -/
def SpatialBianisotropicSystem.ofManufacturedSources
    {Point : Type} (omega : ℝ)
    (epsilon mu xi zeta : Point → ConstitutiveTensor)
    (electric magnetic : Point → ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (hfaraday :
      ∀ x, operators.curl electric x =
        (-Complex.I * (omega : ℂ)) •
          (constitutiveInductionField mu zeta electric magnetic x))
    (hgaussMagnetic :
      ∀ x, operators.div
        (constitutiveInductionField mu zeta electric magnetic) x = 0) :
    SpatialBianisotropicSystem Point where
  omega := omega
  epsilon := epsilon
  mu := mu
  xi := xi
  zeta := zeta
  electric := electric
  magnetic := magnetic
  displacement := constitutiveDisplacementField epsilon xi electric magnetic
  induction := constitutiveInductionField mu zeta electric magnetic
  charge := manufacturedCharge operators
    (constitutiveDisplacementField epsilon xi electric magnetic)
  current := manufacturedCurrent operators omega
    (constitutiveDisplacementField epsilon xi electric magnetic) magnetic
  operators := operators
  displacement_eq := by
    intro x
    rfl
  induction_eq := by
    intro x
    rfl
  faraday := by
    intro x
    exact hfaraday x
  ampere := by
    intro x
    dsimp [manufacturedCurrent]
    ring
  gauss_electric := by
    intro x
    rfl
  gauss_magnetic := by
    intro x
    exact hgaussMagnetic x

@[simp]
theorem ofManufacturedSources_omega
    {Point : Type} (omega : ℝ)
    (epsilon mu xi zeta : Point → ConstitutiveTensor)
    (electric magnetic : Point → ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (hfaraday :
      ∀ x, operators.curl electric x =
        (-Complex.I * (omega : ℂ)) •
          (constitutiveInductionField mu zeta electric magnetic x))
    (hgaussMagnetic :
      ∀ x, operators.div
        (constitutiveInductionField mu zeta electric magnetic) x = 0) :
    (SpatialBianisotropicSystem.ofManufacturedSources omega
      epsilon mu xi zeta electric magnetic operators hfaraday
      hgaussMagnetic).omega = omega :=
  rfl

/-! ## Source uniqueness for arbitrary spatial media -/

/-- In any source-aware spatial Maxwell system, the electric charge field is
uniquely fixed by the displacement field and the declared divergence
operator.  This is the converse direction of the manufactured-charge
definition; it does not assume a particular coefficient regularity class. -/
theorem charge_eq_manufacturedCharge
    {Point : Type} (system : SpatialBianisotropicSystem Point) :
    system.charge =
      manufacturedCharge system.operators system.displacement := by
  funext x
  simpa [manufacturedCharge] using (system.gauss_electric x).symm

/-- In any source-aware spatial Maxwell system, the impressed current field is
uniquely fixed by Ampere's law, the magnetic field, and the displacement
field.  Thus the manufactured-current constructor is not an extra modeling
choice once the fields and differential operator are fixed. -/
theorem current_eq_manufacturedCurrent
    {Point : Type} (system : SpatialBianisotropicSystem Point) :
    system.current =
      manufacturedCurrent system.operators system.omega
        system.displacement system.magnetic := by
  funext x
  dsimp [manufacturedCurrent]
  calc
    system.current x =
        (system.current x - (-Complex.I * (system.omega : ℂ)) • system.displacement x) +
          (-Complex.I * (system.omega : ℂ)) • system.displacement x := by
      ext i
      simp
    _ = system.operators.curl system.magnetic x +
          (-Complex.I * (system.omega : ℂ)) • system.displacement x := by
      rw [← system.ampere x]

/-- The two source equations are jointly canonical for every spatial system:
the manufactured-source construction recovers exactly the charge and current
already present in the system. -/
theorem sources_eq_manufacturedSources
    {Point : Type} (system : SpatialBianisotropicSystem Point) :
    system.charge =
        manufacturedCharge system.operators system.displacement ∧
      system.current =
        manufacturedCurrent system.operators system.omega
          system.displacement system.magnetic := by
  exact ⟨charge_eq_manufacturedCharge system,
    current_eq_manufacturedCurrent system⟩

end
end MaxwellBridge
end LeanPolar
