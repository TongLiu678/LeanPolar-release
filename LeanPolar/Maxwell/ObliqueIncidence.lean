module

public import LeanPolar.Maxwell.NormalIncidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Oblique-interface Fresnel algebra

This module is the next interface layer after `NormalIncidence`.  It isolates
the part of an oblique isotropic-interface derivation that is independent of
the coordinate realization: a positive tangential admittance `Y` relates the
tangential magnetic and electric amplitudes, and the two boundary equations
determine reflection and transmission coefficients.

The normalized TE and TM admittances below use the usual non-magnetic,
lossless convention (`Y_TE = n cos θ` and `Y_TM = n / cos θ`).  A separate
`ObliqueSnellData` structure records the positive-angle and Snell-law
assumptions.  The generic interface theorems then give the corresponding
Fresnel identities, continuity, and power conservation.

This is still an algebraic interface model, not a complete arbitrary-medium
Maxwell development: it does not yet formalize vector-valued oblique plane
waves, boundary geometry, anisotropic tensors, complex absorption, or a
space-time PDE.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

namespace ObliqueInterface

/-! ## Generic positive-admittance interface -/

/-- Reflection coefficient for a tangential-admittance interface. -/
def reflectionCoefficient (y₁ y₂ : ℝ) : ℝ :=
  (y₁ - y₂) / (y₁ + y₂)

/-- Electric-field transmission coefficient for a tangential-admittance interface. -/
def transmissionCoefficient (y₁ y₂ : ℝ) : ℝ :=
  2 * y₁ / (y₁ + y₂)

theorem admittanceDenom_ne_zero {y₁ y₂ : ℝ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    y₂ + y₁ ≠ 0 := by
  exact ne_of_gt (add_pos hy₂ hy₁)

theorem reflectionCoefficient_add_one_eq_transmission
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    1 + reflectionCoefficient y₁ y₂ =
      transmissionCoefficient y₁ y₂ := by
  unfold reflectionCoefficient transmissionCoefficient
  field_simp [admittanceDenom_ne_zero hy₁ hy₂]
  ring

theorem admittance_mul_one_sub_reflection_eq_transmission
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    y₁ * (1 - reflectionCoefficient y₁ y₂) =
      y₂ * transmissionCoefficient y₁ y₂ := by
  unfold reflectionCoefficient transmissionCoefficient
  field_simp [admittanceDenom_ne_zero hy₁ hy₂]
  ring

theorem reflection_sq_add_admittance_scaled_transmission_sq
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    reflectionCoefficient y₁ y₂ ^ 2 +
        (y₂ / y₁) * transmissionCoefficient y₁ y₂ ^ 2 = 1 := by
  unfold reflectionCoefficient transmissionCoefficient
  have hy₁0 : y₁ ≠ 0 := ne_of_gt hy₁
  field_simp [admittanceDenom_ne_zero hy₁ hy₂, hy₁0]
  ring

/-! ## Boundary fields -/

/-- Scalar tangential boundary amplitudes for an oblique interface.

The magnetic amplitudes use `H_t = Y E_t`; the reflected wave contributes
with the opposite tangential magnetic orientation. -/
structure Fields (y₁ y₂ : ℝ) (incident : ℂ) where
  incidentE : ℂ
  reflectedE : ℂ
  transmittedE : ℂ
  incidentH : ℂ
  reflectedH : ℂ
  transmittedH : ℂ

def fields (y₁ y₂ : ℝ) (incident : ℂ) : Fields y₁ y₂ incident where
  incidentE := incident
  reflectedE := (reflectionCoefficient y₁ y₂ : ℂ) * incident
  transmittedE := (transmissionCoefficient y₁ y₂ : ℂ) * incident
  incidentH := (y₁ : ℂ) * incident
  reflectedH := -((y₁ : ℂ) * (reflectionCoefficient y₁ y₂ : ℂ) * incident)
  transmittedH := (y₂ : ℂ) * (transmissionCoefficient y₁ y₂ : ℂ) * incident

theorem fields_electric_continuity
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (incident : ℂ) :
    let f := fields y₁ y₂ incident
    f.incidentE + f.reflectedE = f.transmittedE := by
  dsimp [fields]
  have h := reflectionCoefficient_add_one_eq_transmission hy₁ hy₂
  have hC :
      (1 : ℂ) + (reflectionCoefficient y₁ y₂ : ℂ) =
        (transmissionCoefficient y₁ y₂ : ℂ) := by
    exact_mod_cast h
  calc
    incident + (reflectionCoefficient y₁ y₂ : ℂ) * incident =
        ((1 : ℂ) + (reflectionCoefficient y₁ y₂ : ℂ)) * incident := by
          ring
    _ = (transmissionCoefficient y₁ y₂ : ℂ) * incident := by
          rw [hC]

theorem fields_magnetic_continuity
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (incident : ℂ) :
    let f := fields y₁ y₂ incident
    f.incidentH + f.reflectedH = f.transmittedH := by
  dsimp [fields]
  have h := admittance_mul_one_sub_reflection_eq_transmission hy₁ hy₂
  have hC :
      (y₁ : ℂ) * (1 - (reflectionCoefficient y₁ y₂ : ℂ)) =
        (y₂ : ℂ) * (transmissionCoefficient y₁ y₂ : ℂ) := by
    exact_mod_cast h
  calc
    (y₁ : ℂ) * incident +
        -((y₁ : ℂ) * (reflectionCoefficient y₁ y₂ : ℂ) * incident) =
        ((y₁ : ℂ) * (1 - (reflectionCoefficient y₁ y₂ : ℂ))) * incident := by
          ring
    _ = ((y₂ : ℂ) * (transmissionCoefficient y₁ y₂ : ℂ)) * incident := by
          rw [hC]

/-! ## TE/TM specialization -/

/-- Positive data for a lossless isotropic oblique interface.

The sine/cosine values are kept as explicit real parameters so the algebraic
theorems do not hide a trigonometric branch choice. -/
structure ObliqueSnellData where
  n₁ : ℝ
  n₂ : ℝ
  sin₁ : ℝ
  sin₂ : ℝ
  cos₁ : ℝ
  cos₂ : ℝ
  n₁_pos : 0 < n₁
  n₂_pos : 0 < n₂
  cos₁_pos : 0 < cos₁
  cos₂_pos : 0 < cos₂
  snell : n₁ * sin₁ = n₂ * sin₂

/-- Normalized TE tangential admittance `n cos θ`. -/
def teAdmittance (data : ObliqueSnellData) (side : Fin 2) : ℝ :=
  if side = 0 then data.n₁ * data.cos₁ else data.n₂ * data.cos₂

/-- Normalized TM tangential admittance `n / cos θ`. -/
def tmAdmittance (data : ObliqueSnellData) (side : Fin 2) : ℝ :=
  if side = 0 then data.n₁ / data.cos₁ else data.n₂ / data.cos₂

theorem teAdmittance_sideOne_pos (data : ObliqueSnellData) :
    0 < teAdmittance data 0 := by
  simp [teAdmittance, data.n₁_pos, data.cos₁_pos]

theorem teAdmittance_sideTwo_pos (data : ObliqueSnellData) :
    0 < teAdmittance data 1 := by
  simp [teAdmittance, data.n₂_pos, data.cos₂_pos]

theorem tmAdmittance_sideOne_pos (data : ObliqueSnellData) :
    0 < tmAdmittance data 0 := by
  simp [tmAdmittance, data.n₁_pos, data.cos₁_pos]

theorem tmAdmittance_sideTwo_pos (data : ObliqueSnellData) :
    0 < tmAdmittance data 1 := by
  simp [tmAdmittance, data.n₂_pos, data.cos₂_pos]

theorem te_reflection_is_fresnel
    (data : ObliqueSnellData) :
    reflectionCoefficient (teAdmittance data 0) (teAdmittance data 1) =
      (data.n₁ * data.cos₁ - data.n₂ * data.cos₂) /
        (data.n₁ * data.cos₁ + data.n₂ * data.cos₂) := by
  simp [reflectionCoefficient, teAdmittance]

theorem te_transmission_is_fresnel
    (data : ObliqueSnellData) :
    transmissionCoefficient (teAdmittance data 0) (teAdmittance data 1) =
      (2 * data.n₁ * data.cos₁) /
        (data.n₁ * data.cos₁ + data.n₂ * data.cos₂) := by
  simp [transmissionCoefficient, teAdmittance]
  ring

theorem tm_reflection_is_fresnel
    (data : ObliqueSnellData) :
    reflectionCoefficient (tmAdmittance data 0) (tmAdmittance data 1) =
      (data.n₁ / data.cos₁ - data.n₂ / data.cos₂) /
        (data.n₁ / data.cos₁ + data.n₂ / data.cos₂) := by
  simp [reflectionCoefficient, tmAdmittance]

theorem tm_transmission_is_fresnel
    (data : ObliqueSnellData) :
    transmissionCoefficient (tmAdmittance data 0) (tmAdmittance data 1) =
      (2 * (data.n₁ / data.cos₁)) /
        (data.n₁ / data.cos₁ + data.n₂ / data.cos₂) := by
  simp [transmissionCoefficient, tmAdmittance]

theorem te_power_conservation (data : ObliqueSnellData) :
    reflectionCoefficient (teAdmittance data 0) (teAdmittance data 1) ^ 2 +
        (teAdmittance data 1 / teAdmittance data 0) *
          transmissionCoefficient (teAdmittance data 0) (teAdmittance data 1) ^ 2 = 1 := by
  exact reflection_sq_add_admittance_scaled_transmission_sq
    (teAdmittance_sideOne_pos data) (teAdmittance_sideTwo_pos data)

theorem tm_power_conservation (data : ObliqueSnellData) :
    reflectionCoefficient (tmAdmittance data 0) (tmAdmittance data 1) ^ 2 +
        (tmAdmittance data 1 / tmAdmittance data 0) *
          transmissionCoefficient (tmAdmittance data 0) (tmAdmittance data 1) ^ 2 = 1 := by
  exact reflection_sq_add_admittance_scaled_transmission_sq
    (tmAdmittance_sideOne_pos data) (tmAdmittance_sideTwo_pos data)

end ObliqueInterface

end
end MaxwellBridge
end LeanPolar
