module

public import LeanPolar.Maxwell.PhyslibBlockResidual

/-!
# Constructive Physlib systems from arbitrary block residuals

This module turns the concrete Physlib block residual into a genuinely
constructive system interface.  A spatially varying six-dimensional
constitutive block, regular fields, sources, and a zero residual produce a
smooth Physlib Maxwell system; conversely, the existing system-to-residual
theorem recovers the same four laws.

At nonzero frequency, the concrete div-curl identity is used to derive the
magnetic Gauss equation from Faraday's law.  The coefficient block remains
arbitrary and may vary over space.  This is still a semantic and regularity
bridge, not a PDE existence, uniqueness, boundary-value, dispersion, or
numerical-refinement theorem.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib

noncomputable section

/-! ## Identifying the two concrete block-field presentations -/

/-- The residual presentation and the block API use the same displacement
field, but expose it under different names. -/
@[simp]
theorem blockDisplacementFieldAtPoint_eq_blockDisplacementField
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) :
    blockDisplacementFieldAtPoint block electric magnetic =
      blockDisplacementField block electric magnetic := by
  rfl

/-- Pointwise form of the displacement-field identification. -/
@[simp]
theorem blockDisplacementAt_eq_blockDisplacementField_apply
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) (x : PhyslibSpace) :
    blockDisplacementAt block electric magnetic x =
      blockDisplacementField block electric magnetic x := by
  rfl

/-- The residual presentation and the block API use the same induction field,
but expose it under different names. -/
@[simp]
theorem blockInductionFieldAtPoint_eq_blockInductionField
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) :
    blockInductionFieldAtPoint block electric magnetic =
      blockInductionField block electric magnetic := by
  rfl

/-- Pointwise form of the induction-field identification. -/
@[simp]
theorem blockInductionAt_eq_blockInductionField_apply
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField) (x : PhyslibSpace) :
    blockInductionAt block electric magnetic x =
      blockInductionField block electric magnetic x := by
  rfl

/-! ## Full residual to smooth Physlib system -/

/-- Construct a smooth Physlib Maxwell system from an arbitrary spatial
constitutive block and a pointwise zero concrete residual.

The block regularity is componentwise ContDiff regularity.  It is used to
derive regularity of displacement and induction rather than storing an
unrelated coefficient-independent assumption. -/
def PhyslibSmoothBianisotropicSystem.ofBlockResidual
    (omega : ℝ)
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField)
    (charge : PhyslibSpace → ℂ)
    (current : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (hresidual :
      ∀ x,
        physlibBlockSpatialMaxwellResidual block omega electric magnetic
          charge current x = ((0, 0), (0, 0))) :
    PhyslibSmoothBianisotropicSystem := by
  refine {
    omega := omega
    epsilon := blockEpsilonField block
    mu := blockMuField block
    xi := blockXiField block
    zeta := blockZetaField block
    electric := electric
    magnetic := magnetic
    displacement := blockDisplacementField block electric magnetic
    induction := blockInductionField block electric magnetic
    charge := charge
    current := current
    electric_regular := electric_regular
    magnetic_regular := magnetic_regular
    magnetic_curl_regular := magnetic_curl_regular
    displacement_regular :=
      blockDisplacementField_regular block electric magnetic hblock
        electric_regular magnetic_regular
    induction_regular :=
      blockInductionField_regular block electric magnetic hblock
        electric_regular magnetic_regular
    displacement_eq := by
      intro x
      exact congrFun
        (blockDisplacementField_eq_constitutive block electric magnetic) x
    induction_eq := by
      intro x
      exact congrFun
        (blockInductionField_eq_constitutive block electric magnetic) x
    faraday := by
      intro x
      have h :=
        (physlibBlockSpatialMaxwellResidual_eq_zero_iff
          block omega electric magnetic charge current x).1 (hresidual x)
      exact h.1
    ampere := by
      intro x
      have h :=
        (physlibBlockSpatialMaxwellResidual_eq_zero_iff
          block omega electric magnetic charge current x).1 (hresidual x)
      simpa only [blockDisplacementAt_eq_blockDisplacementField_apply] using h.2.1
    gauss_electric := by
      intro x
      have h :=
        (physlibBlockSpatialMaxwellResidual_eq_zero_iff
          block omega electric magnetic charge current x).1 (hresidual x)
      simpa only [blockDisplacementFieldAtPoint_eq_blockDisplacementField] using
        h.2.2.1
    gauss_magnetic := by
      intro x
      have h :=
        (physlibBlockSpatialMaxwellResidual_eq_zero_iff
          block omega electric magnetic charge current x).1 (hresidual x)
      simpa only [blockInductionFieldAtPoint_eq_blockInductionField] using
        h.2.2.2
  }

@[simp]
theorem PhyslibSmoothBianisotropicSystem.ofBlockResidual_omega
    (omega : ℝ)
    (block : ConstitutiveBlockField)
    (electric magnetic : ComplexSpatialField)
    (charge : PhyslibSpace → ℂ)
    (current : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (hresidual :
      ∀ x,
        physlibBlockSpatialMaxwellResidual block omega electric magnetic
          charge current x = ((0, 0), (0, 0))) :
    (PhyslibSmoothBianisotropicSystem.ofBlockResidual omega block electric
      magnetic charge current hblock electric_regular magnetic_regular
      magnetic_curl_regular hresidual).omega = omega :=
  rfl

/-! ## Nonzero-frequency three-equation constructor -/

/-- At nonzero frequency, the concrete Physlib block residual follows from
Faraday, Ampere, and electric Gauss alone, provided the block and fields are
regular.  The missing magnetic Gauss equation is derived from Faraday. -/
theorem physlibBlockSpatialMaxwellResidual_eq_zero_of_nonzero_frequency
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (charge : PhyslibSpace → ℂ)
    (current : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x)
    (hampere :
      ∀ x, complexCurl magnetic x =
        current x - (-Complex.I * (omega : ℂ)) •
          blockDisplacementAt block electric magnetic x)
    (hgaussElectric :
      ∀ x, complexDiv
        (blockDisplacementFieldAtPoint block electric magnetic) x =
          charge x) :
    ∀ x,
      physlibBlockSpatialMaxwellResidual block omega electric magnetic
        charge current x = ((0, 0), (0, 0)) := by
  have hinduction_regular :
      ComplexSpatialRegularity
        (blockInductionFieldAtPoint block electric magnetic) := by
    rw [blockInductionFieldAtPoint_eq_blockInductionField]
    exact blockInductionField_regular block electric magnetic hblock
      electric_regular magnetic_regular
  have hgaussMagnetic :=
    gauss_magnetic_of_faraday omega electric
      (blockInductionFieldAtPoint block electric magnetic)
      electric_regular hinduction_regular homega (by
        intro x
        exact hfaraday x)
  intro x
  apply
    (physlibBlockSpatialMaxwellResidual_eq_zero_iff
      block omega electric magnetic charge current x).2
  refine ⟨hfaraday x, hampere x, hgaussElectric x, ?_⟩
  exact hgaussMagnetic x

/-- Construct a smooth sourceful Physlib system from the three independent
nonzero-frequency equations. -/
def PhyslibSmoothBianisotropicSystem.ofBlockCore_of_nonzero_frequency
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (charge : PhyslibSpace → ℂ)
    (current : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x)
    (hampere :
      ∀ x, complexCurl magnetic x =
        current x - (-Complex.I * (omega : ℂ)) •
          blockDisplacementAt block electric magnetic x)
    (hgaussElectric :
      ∀ x, complexDiv
        (blockDisplacementFieldAtPoint block electric magnetic) x =
          charge x) :
    PhyslibSmoothBianisotropicSystem :=
  PhyslibSmoothBianisotropicSystem.ofBlockResidual
    omega block electric magnetic charge current hblock electric_regular
    magnetic_regular magnetic_curl_regular
    (physlibBlockSpatialMaxwellResidual_eq_zero_of_nonzero_frequency
      block omega electric magnetic charge current hblock electric_regular
      magnetic_regular homega hfaraday hampere hgaussElectric)

@[simp]
theorem PhyslibSmoothBianisotropicSystem.ofBlockCore_of_nonzero_frequency_omega
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (electric magnetic : ComplexSpatialField)
    (charge : PhyslibSpace → ℂ)
    (current : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x)
    (hampere :
      ∀ x, complexCurl magnetic x =
        current x - (-Complex.I * (omega : ℂ)) •
          blockDisplacementAt block electric magnetic x)
    (hgaussElectric :
      ∀ x, complexDiv
        (blockDisplacementFieldAtPoint block electric magnetic) x =
          charge x) :
    (PhyslibSmoothBianisotropicSystem.ofBlockCore_of_nonzero_frequency
      block omega electric magnetic charge current hblock electric_regular
      magnetic_regular magnetic_curl_regular homega hfaraday hampere
      hgaussElectric).omega = omega :=
  rfl

end
end MaxwellBridge
end LeanPolar
