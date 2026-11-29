module

public import LeanPolar.Maxwell.IsotropicMedium
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normal-incidence interface bridge

This module is the first interface-level extension beyond the homogeneous
plane-wave result.  It formalizes the scalar tangential-field reduction for a
normally incident wave crossing two homogeneous isotropic media with positive
wave impedances.  The reduction exposes the standard reflection and
transmission coefficients and proves electric-field continuity, magnetic-field
continuity, and power conservation.

The result is intentionally narrower than a full Maxwell boundary theory: it
does not yet model oblique incidence, TE/TM mode decomposition, anisotropic or
absorbing media, or a space-time PDE.  Its purpose is to provide a checked
interface lemma that the later Fresnel layer can reuse.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

/-- Reflection coefficient for a normally incident electric-field amplitude. -/
def normalReflectionCoefficient (z₁ z₂ : ℝ) : ℝ :=
  (z₂ - z₁) / (z₂ + z₁)

/-- Transmission coefficient for a normally incident electric-field amplitude. -/
def normalTransmissionCoefficient (z₁ z₂ : ℝ) : ℝ :=
  2 * z₂ / (z₂ + z₁)

theorem normalImpedanceDenom_ne_zero {z₁ z₂ : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    z₂ + z₁ ≠ 0 := by
  exact ne_of_gt (add_pos hz₂ hz₁)

theorem normalReflectionCoefficient_add_one_eq_transmission
    {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    1 + normalReflectionCoefficient z₁ z₂ =
      normalTransmissionCoefficient z₁ z₂ := by
  unfold normalReflectionCoefficient normalTransmissionCoefficient
  field_simp [normalImpedanceDenom_ne_zero hz₁ hz₂]
  ring

/-- The magnetic-amplitude identity forced by the interface equations. -/
theorem normalOne_sub_reflection_div_eq_transmission_div
    {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    (1 - normalReflectionCoefficient z₁ z₂) / z₁ =
      normalTransmissionCoefficient z₁ z₂ / z₂ := by
  unfold normalReflectionCoefficient normalTransmissionCoefficient
  have hz₁0 : z₁ ≠ 0 := ne_of_gt hz₁
  have hz₂0 : z₂ ≠ 0 := ne_of_gt hz₂
  field_simp [normalImpedanceDenom_ne_zero hz₁ hz₂, hz₁0, hz₂0]
  ring

/-- Scalar tangential boundary data for the incident, reflected, and
transmitted normal-incidence waves.

The magnetic amplitudes use the sign change of the reflected wave and the
impedance law `H = E / Z`. -/
structure NormalIncidenceFields (z₁ z₂ : ℝ) (incident : ℂ) where
  incidentE : ℂ
  reflectedE : ℂ
  transmittedE : ℂ
  incidentH : ℂ
  reflectedH : ℂ
  transmittedH : ℂ

/-- Construct the coefficient-defined boundary fields. -/
def normalIncidenceFields (z₁ z₂ : ℝ) (incident : ℂ) :
    NormalIncidenceFields z₁ z₂ incident where
  incidentE := incident
  reflectedE :=
    (normalReflectionCoefficient z₁ z₂ : ℂ) * incident
  transmittedE :=
    (normalTransmissionCoefficient z₁ z₂ : ℂ) * incident
  incidentH := incident / (z₁ : ℂ)
  reflectedH :=
    -((normalReflectionCoefficient z₁ z₂ : ℂ) * incident) / (z₁ : ℂ)
  transmittedH :=
    ((normalTransmissionCoefficient z₁ z₂ : ℂ) * incident) / (z₂ : ℂ)

theorem normalIncidenceFields_electric_continuity
    {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (incident : ℂ) :
    let fields := normalIncidenceFields z₁ z₂ incident
    fields.incidentE + fields.reflectedE = fields.transmittedE := by
  dsimp [normalIncidenceFields]
  have h := normalReflectionCoefficient_add_one_eq_transmission hz₁ hz₂
  have hC :
      (1 : ℂ) + (normalReflectionCoefficient z₁ z₂ : ℂ) =
        (normalTransmissionCoefficient z₁ z₂ : ℂ) := by
    exact_mod_cast h
  calc
    incident + (normalReflectionCoefficient z₁ z₂ : ℂ) * incident =
        ((1 : ℂ) + (normalReflectionCoefficient z₁ z₂ : ℂ)) * incident := by
          ring
    _ = (normalTransmissionCoefficient z₁ z₂ : ℂ) * incident := by
          rw [hC]

theorem normalIncidenceFields_magnetic_continuity
    {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (incident : ℂ) :
    let fields := normalIncidenceFields z₁ z₂ incident
    fields.incidentH + fields.reflectedH = fields.transmittedH := by
  dsimp [normalIncidenceFields]
  have hz₁0 : (z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hz₁)
  have hz₂0 : (z₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hz₂)
  have h := normalOne_sub_reflection_div_eq_transmission_div hz₁ hz₂
  have hC' :
      ((1 : ℂ) - (normalReflectionCoefficient z₁ z₂ : ℂ)) / (z₁ : ℂ) =
        (normalTransmissionCoefficient z₁ z₂ : ℂ) / (z₂ : ℂ) := by
    exact_mod_cast h
  calc
    incident / (z₁ : ℂ) +
        -((normalReflectionCoefficient z₁ z₂ : ℂ) * incident) / (z₁ : ℂ) =
        (((1 : ℂ) - (normalReflectionCoefficient z₁ z₂ : ℂ)) /
          (z₁ : ℂ)) * incident := by
            field_simp [hz₁0]
            ring
    _ = ((normalTransmissionCoefficient z₁ z₂ : ℂ) / (z₂ : ℂ)) * incident := by
          rw [hC']
    _ = ((normalTransmissionCoefficient z₁ z₂ : ℂ) * incident) /
          (z₂ : ℂ) := by
          ring

theorem normalReflectionCoefficient_sq_add_impedance_scaled_transmission_sq
    {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    normalReflectionCoefficient z₁ z₂ ^ 2 +
        (z₁ / z₂) * normalTransmissionCoefficient z₁ z₂ ^ 2 = 1 := by
  unfold normalReflectionCoefficient normalTransmissionCoefficient
  have hz₂0 : z₂ ≠ 0 := ne_of_gt hz₂
  field_simp [normalImpedanceDenom_ne_zero hz₁ hz₂, hz₂0]
  ring

end
end MaxwellBridge
end LeanPolar
