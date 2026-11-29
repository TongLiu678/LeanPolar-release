module

public import LeanPolar.Jones.Energy
public import LeanPolar.Jones.ParameterizedDevices

/-!
# Jones energy-condition regression checks

These named theorems exercise both the structural device predicates and their
operational consequences for arbitrary Jones inputs.  The final gain example
is a canary that arbitrary Jones matrices need not be passive.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace JonesMat

theorem identity_isLossless : IsLossless (1 : JonesMat) :=
  isLossless_one

theorem identity_isPassive : IsPassive (1 : JonesMat) :=
  isPassive_one

theorem arbitrary_activeRotation_isLossless (theta : ℝ) :
    IsLossless (activeRotation theta) :=
  activeRotation_isLossless theta

theorem arbitrary_retarder_isLossless (axis retardance : ℝ) :
    IsLossless (linearRetarder axis retardance) :=
  linearRetarder_isLossless axis retardance

theorem arbitrary_linearProjector_isPassive (theta : ℝ) :
    IsPassive (linearProjector theta) :=
  linearProjector_isPassive theta

theorem lossless_device_preserves_every_input
    {J : JonesMat} (hJ : IsLossless J) (psi : JonesVec) :
    JonesVec.intensity (Matrix.mulVec J psi) = JonesVec.intensity psi :=
  hJ.intensity_eq psi

theorem structural_lossless_entails_operational_preservation
    {J : JonesMat} (hJ : IsLossless J) :
    IsIntensityPreserving J :=
  hJ.isIntensityPreserving

theorem passive_device_never_increases_any_input
    {J : JonesMat} (hJ : IsPassive J) (psi : JonesVec) :
    JonesVec.intensity (Matrix.mulVec J psi) ≤ JonesVec.intensity psi :=
  hJ.intensity_le psi

theorem structural_passivity_entails_operational_nonincrease
    {J : JonesMat} (hJ : IsPassive J) :
    IsIntensityNonincreasing J :=
  hJ.isIntensityNonincreasing

theorem lossless_devices_compose
    {J1 J2 : JonesMat} (hJ1 : IsLossless J1) (hJ2 : IsLossless J2) :
    IsLossless (J2 * J1) :=
  hJ1.mul hJ2

theorem passive_devices_compose
    {J1 J2 : JonesMat} (hJ1 : IsPassive J1) (hJ2 : IsPassive J2) :
    IsPassive (J2 * J1) :=
  hJ1.mul hJ2

/-- A deterministic gain element used to show that arbitrary Jones matrices
need not be intensity-nonincreasing. -/
def gainTwo : JonesMat :=
  !![(2 : ℂ), 0; 0, 2]

theorem gainTwo_amplifies_horizontal :
    JonesVec.intensity
        (Matrix.mulVec gainTwo (JonesVec.linearAxis 0)) = 4 := by
  norm_num [gainTwo, JonesVec.linearAxis, JonesVec.intensity,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply]

theorem gainTwo_is_not_passive :
    ¬ IsPassive gainTwo := by
  intro hpassive
  have h := hpassive.intensity_le (JonesVec.linearAxis 0)
  rw [gainTwo_amplifies_horizontal, JonesVec.linearAxis_intensity] at h
  norm_num at h

theorem arbitrary_jones_matrices_are_not_automatically_passive :
    ¬ ∀ J : JonesMat, IsPassive J := by
  intro hall
  exact gainTwo_is_not_passive (hall gainTwo)

theorem arbitrary_jones_matrices_are_not_automatically_nonincreasing :
    ¬ ∀ J : JonesMat, IsIntensityNonincreasing J := by
  intro hall
  have h := hall gainTwo (JonesVec.linearAxis 0)
  rw [gainTwo_amplifies_horizontal, JonesVec.linearAxis_intensity] at h
  norm_num at h

end JonesMat

end LeanPolar
