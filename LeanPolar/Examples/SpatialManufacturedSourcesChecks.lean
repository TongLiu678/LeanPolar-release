module

public import LeanPolar.Maxwell.SpatialManufacturedSources

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

private def zeroOperators : SpatialMaxwellOperators Unit where
  curl := fun _ _ => 0
  div := fun _ _ => 0
  curl_add := by simp
  curl_smul := by simp
  div_curl := by simp
  div_add := by simp
  div_smul := by simp

/-- Even with completely arbitrary coefficient and field data, the
source-reconstruction constructor supplies a full Maxwell record once the
two genuinely differential compatibility equations are provided. -/
example
    (epsilon mu xi zeta : Unit → ConstitutiveTensor)
    (electric magnetic : Unit → ComplexSpatialVector) :
    ∃ system : SpatialBianisotropicSystem Unit,
      system.epsilon = epsilon ∧ system.mu = mu ∧
      system.electric = electric ∧ system.magnetic = magnetic := by
  have hfaraday :
      ∀ x, zeroOperators.curl electric x =
        (-Complex.I * (0 : ℂ)) •
          (constitutiveInductionField mu zeta electric magnetic x) := by
    intro x
    simp [zeroOperators]
  have hgaussMagnetic :
      ∀ x, zeroOperators.div
        (constitutiveInductionField mu zeta electric magnetic) x = 0 := by
    intro x
    simp [zeroOperators]
  let system := SpatialBianisotropicSystem.ofManufacturedSources
    0 epsilon mu xi zeta electric magnetic zeroOperators hfaraday
    hgaussMagnetic
  exact ⟨system, rfl, rfl, rfl, rfl⟩

example
    (epsilon mu xi zeta : Unit → ConstitutiveTensor)
    (electric magnetic : Unit → ComplexSpatialVector) :
    let hfaraday :
        ∀ x, zeroOperators.curl electric x =
          (-Complex.I * (0 : ℂ)) •
            (constitutiveInductionField mu zeta electric magnetic x) :=
      by intro x; simp [zeroOperators]
    let hgaussMagnetic :
        ∀ x, zeroOperators.div
          (constitutiveInductionField mu zeta electric magnetic) x = 0 :=
      by intro x; simp [zeroOperators]
    let system := SpatialBianisotropicSystem.ofManufacturedSources
      0 epsilon mu xi zeta electric magnetic zeroOperators hfaraday
      hgaussMagnetic
    system.current = zeroOperators.curl magnetic := by
  dsimp
  funext x
  simp [SpatialBianisotropicSystem.ofManufacturedSources,
    manufacturedCurrent, zeroOperators]

/- The source fields are canonical for every spatial system, not only for the
zero-operator constructor used above. -/
example (system : SpatialBianisotropicSystem Unit) :
    system.charge =
        manufacturedCharge system.operators system.displacement ∧
      system.current =
        manufacturedCurrent system.operators system.omega
          system.displacement system.magnetic := by
  exact sources_eq_manufacturedSources system

end
end Examples
end LeanPolar
