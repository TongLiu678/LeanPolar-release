module

public import LeanPolar.Maxwell.PhyslibSmoothMaxwell
public import LeanPolar.Maxwell.PhyslibConstitutiveRegularity

/-!
# Compile-time checks for the regularity-indexed Physlib Maxwell layer
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

example (field₁ field₂ : ComplexSpatialField)
    (h₁ : ComplexSpatialRegularity field₁)
    (h₂ : ComplexSpatialRegularity field₂) :
    complexDiv (field₁ + field₂) =
      complexDiv field₁ + complexDiv field₂ := by
  exact complexDiv_add_of_contDiff field₁ field₂ h₁ h₂

example (a : ℝ) (field : ComplexSpatialField)
    (hfield : ComplexSpatialRegularity field) :
    complexDiv ((a : ℂ) • field) =
      (a : ℂ) • complexDiv field := by
  exact complexDiv_real_smul_of_contDiff a field hfield

example (field1 field2 : ComplexSpatialField)
    (h1 : ComplexSpatialRegularity field1)
    (h2 : ComplexSpatialRegularity field2) :
    complexCurl (field1 + field2) =
      complexCurl field1 + complexCurl field2 := by
  exact complexCurl_add_of_contDiff field1 field2 h1 h2

example (a : ℂ) (field : ComplexSpatialField)
    (hfield : ComplexSpatialRegularity field) :
    complexCurl (a • field) = a • complexCurl field := by
  exact complexCurl_complex_smul_of_contDiff a field hfield

example (a : ℂ) (field : ComplexSpatialField)
    (hfield : ComplexSpatialRegularity field) :
    complexDiv (a • field) = a • complexDiv field := by
  exact complexDiv_complex_smul_of_contDiff a field hfield

example (system : PhyslibSmoothBianisotropicSystem) :
    system.current =
      complexCurl system.magnetic +
        (-Complex.I * (system.omega : ℂ)) • system.displacement := by
  exact PhyslibSmoothBianisotropicSystem.current_eq_curl_plus_frequency_displacement
    system

example (system : PhyslibSmoothBianisotropicSystem) (x : PhyslibSpace) :
    complexDiv system.current x =
      (-Complex.I * (system.omega : ℂ)) * system.charge x := by
  exact PhyslibSmoothBianisotropicSystem.continuity_equation system x

example (system : PhyslibSmoothBianisotropicSystem)
    (homega : system.omega ≠ 0) :
    complexDiv system.induction = 0 := by
  exact PhyslibSmoothBianisotropicSystem.derived_gauss_magnetic system homega

example
    (omega : ℝ) (electric induction : ComplexSpatialField)
    (electric_regular : ComplexSpatialRegularity electric)
    (induction_regular : ComplexSpatialRegularity induction)
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) • induction x) :
    ∀ x, complexDiv induction x = 0 := by
  exact gauss_magnetic_of_faraday omega electric induction electric_regular
    induction_regular homega hfaraday

example
    (omega : ℝ)
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (displacement_regular : ComplexSpatialRegularity
      (constitutiveDisplacementField epsilon xi electric magnetic))
    (induction_regular : ComplexSpatialRegularity
      (constitutiveInductionField mu zeta electric magnetic))
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) •
        constitutiveInductionField mu zeta electric magnetic x) :
    ∃ system : PhyslibSmoothBianisotropicSystem,
      system.omega = omega ∧ system.charge =
        complexDiv system.displacement := by
  let system := PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_nonzero_frequency
    omega epsilon mu xi zeta electric magnetic electric_regular magnetic_regular
    magnetic_curl_regular displacement_regular induction_regular homega hfaraday
  refine ⟨system, ?_, ?_⟩
  · exact PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_nonzero_frequency_omega
      omega epsilon mu xi zeta electric magnetic electric_regular magnetic_regular
      magnetic_curl_regular displacement_regular induction_regular homega hfaraday
  · exact PhyslibSmoothBianisotropicSystem.charge_eq_manufacturedCharge system

example (system₁ system₂ : PhyslibSmoothBianisotropicSystem)
    (homega : system₁.omega = system₂.omega)
    (hmagnetic : system₁.magnetic = system₂.magnetic)
    (hdisplacement : system₁.displacement = system₂.displacement) :
    system₁.charge = system₂.charge ∧
      system₁.current = system₂.current := by
  exact PhyslibSmoothBianisotropicSystem.sources_unique_of_same_fields
    system₁ system₂ homega hmagnetic hdisplacement

example
    (omega : ℝ)
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (displacement_regular : ComplexSpatialRegularity
      (constitutiveDisplacementField epsilon xi electric magnetic))
    (induction_regular : ComplexSpatialRegularity
      (constitutiveInductionField mu zeta electric magnetic))
    (hfaraday :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) •
          constitutiveInductionField mu zeta electric magnetic x)
    (hgaussMagnetic :
      ∀ x, complexDiv
        (constitutiveInductionField mu zeta electric magnetic) x = 0) :
    ∃ system : PhyslibSmoothBianisotropicSystem,
      system.epsilon = epsilon ∧ system.mu = mu ∧
        system.electric = electric ∧ system.magnetic = magnetic := by
  let system := PhyslibSmoothBianisotropicSystem.ofManufacturedSources
    omega epsilon mu xi zeta electric magnetic electric_regular magnetic_regular
    magnetic_curl_regular displacement_regular induction_regular hfaraday
    hgaussMagnetic
  exact ⟨system, rfl, rfl, rfl, rfl⟩

example (system : PhyslibSmoothBianisotropicSystem) :
    system.SourceFree ↔
      (∀ x, complexDiv system.displacement x = 0) ∧
      (∀ x, complexCurl system.magnetic x =
        (0 : ComplexSpatialVector) -
          (-Complex.I * (system.omega : ℂ)) • system.displacement x) := by
  exact PhyslibSmoothBianisotropicSystem.sourceFree_iff_residuals system

end
example (tensor : ConstitutiveTensor) :
    ConstitutiveTensorRegularity
      (fun _ : PhyslibSpace => tensor) := by
  exact ConstitutiveTensorRegularity.const tensor

example
    (epsilon xi : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (hepsilon : ConstitutiveTensorRegularity epsilon)
    (hxi : ConstitutiveTensorRegularity xi)
    (helectric : ComplexSpatialRegularity electric)
    (hmagnetic : ComplexSpatialRegularity magnetic) :
    ComplexSpatialRegularity
      (constitutiveDisplacementField epsilon xi electric magnetic) := by
  exact constitutiveDisplacementField_regular epsilon xi electric magnetic
    hepsilon hxi helectric hmagnetic

example
    (mu zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (hmu : ConstitutiveTensorRegularity mu)
    (hzeta : ConstitutiveTensorRegularity zeta)
    (helectric : ComplexSpatialRegularity electric)
    (hmagnetic : ComplexSpatialRegularity magnetic) :
    ComplexSpatialRegularity
      (constitutiveInductionField mu zeta electric magnetic) := by
  exact constitutiveInductionField_regular mu zeta electric magnetic
    hmu hzeta helectric hmagnetic
example
    {field : ComplexSpatialField}
    (hfield : ComplexSpatialRegularityN 3 field) :
    ComplexSpatialRegularity field := by
  exact hfield.to_order_two

example
    {field : ComplexSpatialField}
    (hfield : ComplexSpatialRegularityN 3 field) :
    ComplexSpatialRegularity (complexCurl field) := by
  exact complexCurl_regular_of_three hfield

end Examples
end LeanPolar
