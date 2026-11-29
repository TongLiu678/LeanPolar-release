module

public import LeanPolar.Maxwell.ObliqueIncidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex-admittance interface and absorbed power

This module is the first absorptive-medium layer.  The incident medium is
represented by a positive real tangential admittance `y₁`; the transmitted
medium may have a complex admittance `y₂`, with nonnegative real part as the
passivity assumption.  The interface coefficients are complex amplitudes, so
phase and attenuation are retained rather than silently reduced to real
coefficients.

The main algebraic identity is the local normal-power balance

`|r|² + (Re y₂ / y₁) |t|² = 1`.

It is a boundary-flux identity for a lossless interface with a lossless
incident half-space and an absorptive transmitted half-space.  It is not a
claim that a finite slab has no internal absorption.  A full Maxwell
development still needs complex wave vectors, Poynting-vector geometry,
anisotropic constitutive tensors, and a space-time or frequency-domain PDE
semantics.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

namespace ComplexAdmittanceInterface

/-- Complex reflection coefficient in admittance form. -/
def reflectionCoefficient (y₁ : ℝ) (y₂ : ℂ) : ℂ :=
  ((y₁ : ℂ) - y₂) / ((y₁ : ℂ) + y₂)

/-- Complex electric-field transmission coefficient in admittance form. -/
def transmissionCoefficient (y₁ : ℝ) (y₂ : ℂ) : ℂ :=
  (2 * (y₁ : ℂ)) / ((y₁ : ℂ) + y₂)

theorem admittanceDenom_ne_zero {y₁ : ℝ} {y₂ : ℂ}
    (hy₁ : 0 < y₁) (hy₂ : 0 ≤ y₂.re) :
    (y₁ : ℂ) + y₂ ≠ 0 := by
  intro h
  have hRe := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re] at hRe
  norm_num at hRe
  linarith

theorem reflectionCoefficient_add_one_eq_transmission
    {y₁ : ℝ} {y₂ : ℂ} (hy₁ : 0 < y₁) (hy₂ : 0 ≤ y₂.re) :
    1 + reflectionCoefficient y₁ y₂ =
      transmissionCoefficient y₁ y₂ := by
  unfold reflectionCoefficient transmissionCoefficient
  field_simp [admittanceDenom_ne_zero hy₁ hy₂]
  ring

theorem admittance_mul_one_sub_reflection_eq_transmission
    {y₁ : ℝ} {y₂ : ℂ} (hy₁ : 0 < y₁) (hy₂ : 0 ≤ y₂.re) :
    (y₁ : ℂ) * (1 - reflectionCoefficient y₁ y₂) =
      y₂ * transmissionCoefficient y₁ y₂ := by
  unfold reflectionCoefficient transmissionCoefficient
  field_simp [admittanceDenom_ne_zero hy₁ hy₂]
  ring

/-! ## Boundary flux -/

/-- Time-averaged scalar normal power flux for an admittance and electric
phasor, up to the conventional positive physical scale factor. -/
def powerFlux (y e : ℂ) : ℝ :=
  (1 / 2 : ℝ) * y.re * Complex.normSq e

theorem passive_powerFlux_nonnegative {y e : ℂ}
    (hy : 0 ≤ y.re) :
    0 ≤ powerFlux y e := by
  unfold powerFlux
  have he : 0 ≤ Complex.normSq e := Complex.normSq_nonneg e
  positivity

theorem complexNormSq_add_sub_real_left (y₁ : ℝ) (y₂ : ℂ) :
    Complex.normSq ((y₁ : ℂ) + y₂) =
      Complex.normSq ((y₁ : ℂ) - y₂) + 4 * y₁ * y₂.re := by
  rw [Complex.normSq_add, Complex.normSq_sub]
  simp [Complex.normSq_ofReal, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

theorem complex_power_balance
    {y₁ : ℝ} {y₂ : ℂ} (hy₁ : 0 < y₁) (hy₂ : 0 ≤ y₂.re) :
    Complex.normSq (reflectionCoefficient y₁ y₂) +
        (y₂.re / y₁) * Complex.normSq (transmissionCoefficient y₁ y₂) = 1 := by
  unfold reflectionCoefficient transmissionCoefficient
  have hy₁0 : y₁ ≠ 0 := ne_of_gt hy₁
  have hden := admittanceDenom_ne_zero hy₁ hy₂
  have hnorm := complexNormSq_add_sub_real_left y₁ y₂
  have hdenNorm : Complex.normSq ((y₁ : ℂ) + y₂) ≠ 0 := by
    intro h
    exact hden (Complex.normSq_eq_zero.mp h)
  have hdenNorm' :
      Complex.normSq ((y₁ : ℂ) - y₂) + 4 * y₁ * y₂.re ≠ 0 := by
    rw [← hnorm]
    exact hdenNorm
  rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_mul]
  simp only [Complex.normSq_ofReal]
  norm_num at *
  rw [hnorm]
  field_simp [hy₁0, hdenNorm']

/-! ## Complex boundary fields -/

structure Fields (y₁ : ℝ) (y₂ : ℂ) (incident : ℂ) where
  incidentE : ℂ
  reflectedE : ℂ
  transmittedE : ℂ
  incidentH : ℂ
  reflectedH : ℂ
  transmittedH : ℂ
def fields (y₁ : ℝ) (y₂ : ℂ) (incident : ℂ) : Fields y₁ y₂ incident where
  incidentE := incident
  reflectedE := reflectionCoefficient y₁ y₂ * incident
  transmittedE := transmissionCoefficient y₁ y₂ * incident
  incidentH := (y₁ : ℂ) * incident
  reflectedH := -((y₁ : ℂ) * reflectionCoefficient y₁ y₂ * incident)
  transmittedH := y₂ * transmissionCoefficient y₁ y₂ * incident

theorem fields_electric_continuity
    {y₁ : ℝ} {y₂ : ℂ} (hy₁ : 0 < y₁) (hy₂ : 0 ≤ y₂.re)
    (incident : ℂ) :
    let f := fields y₁ y₂ incident
    f.incidentE + f.reflectedE = f.transmittedE := by
  dsimp [fields]
  have h := reflectionCoefficient_add_one_eq_transmission hy₁ hy₂
  calc
    incident + reflectionCoefficient y₁ y₂ * incident =
        (1 + reflectionCoefficient y₁ y₂) * incident := by ring
    _ = transmissionCoefficient y₁ y₂ * incident := by rw [h]

theorem fields_magnetic_continuity
    {y₁ : ℝ} {y₂ : ℂ} (hy₁ : 0 < y₁) (hy₂ : 0 ≤ y₂.re)
    (incident : ℂ) :
    let f := fields y₁ y₂ incident
    f.incidentH + f.reflectedH = f.transmittedH := by
  dsimp [fields]
  have h := admittance_mul_one_sub_reflection_eq_transmission hy₁ hy₂
  calc
    (y₁ : ℂ) * incident +
        -((y₁ : ℂ) * reflectionCoefficient y₁ y₂ * incident) =
        ((y₁ : ℂ) * (1 - reflectionCoefficient y₁ y₂)) * incident := by
          ring
    _ = (y₂ * transmissionCoefficient y₁ y₂) * incident := by rw [h]
    _ = y₂ * transmissionCoefficient y₁ y₂ * incident := by ring

end ComplexAdmittanceInterface

end
end MaxwellBridge
end LeanPolar
