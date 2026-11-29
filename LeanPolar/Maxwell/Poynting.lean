module

public import LeanPolar.Maxwell.IsotropicMedium
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A bounded Poynting-flux bridge for isotropic plane waves

This file adds one physical observable to the Jones/Maxwell bridge.  It is
deliberately limited to a homogeneous, lossless, frequency-domain isotropic
medium.  The definition below is the longitudinal time-averaged Poynting
proxy `Re (E × conj H) / 2`; it is not a claim about a general time-domain
PDE, dispersive material, boundary-value problem, or calibrated instrument.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Matrix
open scoped Matrix

noncomputable section

/-- Entrywise complex conjugation of a spatial phasor. -/
def conjugateVector (u : ComplexSpatialVector) : ComplexSpatialVector :=
  fun i => (starRingEnd ℂ) (u i)

@[simp]
theorem conjugateVector_apply (u : ComplexSpatialVector) (i : Fin 3) :
    conjugateVector u i = star (u i) := rfl

@[simp]
theorem complexBilinearDot_conjugate_self (E : ComplexSpatialVector) :
    complexBilinearDot E (conjugateVector E) =
      (phasorIntensity E : ℂ) := by
  rw [phasorIntensity_eq_sum_normSq]
  simp only [complexBilinearDot, conjugateVector]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.normSq_eq_conj_mul_self]
  ring

@[simp]
theorem conjugateVector_complexify (u : RealSpatialVector) :
    conjugateVector (complexify u) = complexify u := by
  funext i
  simp [conjugateVector, complexify]

theorem conjugateVector_cross (u v : ComplexSpatialVector) :
    conjugateVector (crossProduct u v) =
      crossProduct (conjugateVector u) (conjugateVector v) := by
  funext i
  fin_cases i <;>
    simp [conjugateVector, cross_apply, map_sub, map_mul]

theorem conjugateVector_smul (a : ℂ) (u : ComplexSpatialVector) :
    conjugateVector (a • u) = star a • conjugateVector u := by
  funext i
  simp [conjugateVector]

theorem conjugateVector_waveVector (waveNumber : ℝ)
    (direction : PropagationDirection) :
    conjugateVector (waveVector waveNumber direction) =
      waveVector waveNumber direction := by
  funext i
  simp [conjugateVector, waveVector, complexify]

theorem conjugateVector_magneticFromElectric
    (medium : IsotropicMedium) (omega waveNumber : ℝ)
    (direction : PropagationDirection) (electric : ComplexSpatialVector)
    (homega : omega ≠ 0) :
    conjugateVector (magneticFromElectric medium omega waveNumber direction electric) =
      ((waveNumber / (omega * medium.mu) : ℝ) : ℂ) •
        crossProduct (complexify direction.unit) (conjugateVector electric) := by
  rw [magneticFromElectric, conjugateVector_smul,
    conjugateVector_cross, conjugateVector_waveVector]
  rw [waveVector, crossProduct_smul_left]
  have hω : (omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr homega
  have hscalar :
      star (1 / medium.omegaMu omega) * (waveNumber : ℂ) =
        ((waveNumber / (omega * medium.mu) : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [IsotropicMedium.omegaMu, div_eq_mul_inv] <;>
        ring
  rw [← hscalar]
  rw [smul_smul]

/- The longitudinal real time-averaged Poynting proxy. -/
def poyntingFluxAlong (direction : PropagationDirection)
    (electric magnetic : ComplexSpatialVector) : ℝ :=
  (complexBilinearDot (complexify direction.unit)
      (crossProduct electric (conjugateVector magnetic))).re / 2

theorem poyntingFluxAlong_magneticFromElectric
    (medium : IsotropicMedium) (omega waveNumber : ℝ)
    (direction : PropagationDirection) (electric : ComplexSpatialVector)
    (homega : 0 < omega)
    (helectric : MaxwellTransverse direction electric) :
    poyntingFluxAlong direction electric
        (magneticFromElectric medium omega waveNumber direction electric) =
      (waveNumber / (2 * omega * medium.mu)) * phasorIntensity electric := by
  have hn : complexBilinearDot (complexify direction.unit)
      (complexify direction.unit) = (1 : ℂ) := by
    simpa using (complexBilinearDot_complexify direction.unit direction.unit).trans
      (congrArg (fun r : ℝ => (r : ℂ)) direction.unit_dot_self)
  have htrans : complexBilinearDot (complexify direction.unit) electric = 0 := by
    exact helectric
  rw [poyntingFluxAlong,
    conjugateVector_magneticFromElectric medium omega waveNumber direction electric
      (ne_of_gt homega)]
  rw [crossProduct_smul_right, complexBilinearDot_smul_right]
  have htriple :
      complexBilinearDot (complexify direction.unit)
        (crossProduct electric
          (crossProduct (complexify direction.unit) (conjugateVector electric))) =
        (phasorIntensity electric : ℂ) := by
    have htrans' :
        (complexify direction.unit) ⬝ᵥ electric = 0 := by
      change complexBilinearDot (complexify direction.unit) electric = 0
      exact htrans
    have hn' :
        (complexify direction.unit) ⬝ᵥ (complexify direction.unit) = (1 : ℂ) := by
      change complexBilinearDot (complexify direction.unit)
        (complexify direction.unit) = (1 : ℂ)
      exact hn
    have hself' :
        electric ⬝ᵥ conjugateVector electric =
          (phasorIntensity electric : ℂ) := by
      change complexBilinearDot electric (conjugateVector electric) =
        (phasorIntensity electric : ℂ)
      exact complexBilinearDot_conjugate_self electric
    change (complexify direction.unit) ⬝ᵥ
      (crossProduct electric
        (crossProduct (complexify direction.unit) (conjugateVector electric))) =
      (phasorIntensity electric : ℂ)
    rw [cross_cross_eq_smul_sub_smul']
    rw [dotProduct_sub]
    simp only [dotProduct_smul, hself', htrans', hn', zero_smul, sub_zero,
      one_smul]
    simp
  rw [htriple]
  have hreal :
      ((waveNumber / (omega * medium.mu) : ℝ) : ℂ) *
          (phasorIntensity electric : ℂ) =
        ((waveNumber / (omega * medium.mu) * phasorIntensity electric : ℝ) : ℂ) := by
    norm_num
  rw [hreal]
  simp only [Complex.ofReal_re]
  ring

theorem poyntingFluxAlong_magneticFromElectric_nonneg
    (medium : IsotropicMedium) (omega waveNumber : ℝ)
    (direction : PropagationDirection) (electric : ComplexSpatialVector)
    (homega : 0 < omega) (hwave : 0 < waveNumber)
    (helectric : MaxwellTransverse direction electric) :
    0 ≤ poyntingFluxAlong direction electric
        (magneticFromElectric medium omega waveNumber direction electric) := by
  rw [poyntingFluxAlong_magneticFromElectric medium omega waveNumber direction
    electric homega helectric]
  apply mul_nonneg
  · apply div_nonneg
    · positivity
    · have hden : 0 < (2 : ℝ) * omega * medium.mu := by
        exact mul_pos (mul_pos (by norm_num) homega) medium.mu_pos
      exact le_of_lt hden
  · exact phasorIntensity_nonneg electric

end
end MaxwellBridge
end LeanPolar
