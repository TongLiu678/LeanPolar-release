module

public import LeanPolar.Maxwell.ObliqueIncidence
public import LeanPolar.Jones.InducedMueller
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jones lift of the oblique TE/TM interface

`ObliqueIncidence` proves the scalar Fresnel algebra for the two independent
TE and TM modes.  This file lifts that result to the two-component Jones
description in a fixed `(TE, TM)` interface frame.  It is deliberately a
small interface theorem: the frame geometry and the scalar admittance model
are explicit inputs, so this is not a claim of a complete arbitrary-medium
Maxwell boundary-value theory.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

namespace ObliqueInterface

open LeanPolar

/-! ## Two-mode Jones operators -/

/-- Reflection Jones operator in the fixed `(TE, TM)` mode frame. -/
def jonesReflection (data : ObliqueSnellData) : JonesMat :=
  !![((reflectionCoefficient (teAdmittance data 0) (teAdmittance data 1) : ℝ) : ℂ), 0;
      0, ((reflectionCoefficient (tmAdmittance data 0) (tmAdmittance data 1) : ℝ) : ℂ)]

/-- Transmission Jones operator in the fixed `(TE, TM)` mode frame. -/
def jonesTransmission (data : ObliqueSnellData) : JonesMat :=
  !![((transmissionCoefficient (teAdmittance data 0) (teAdmittance data 1) : ℝ) : ℂ), 0;
      0, ((transmissionCoefficient (tmAdmittance data 0) (tmAdmittance data 1) : ℝ) : ℂ)]

@[simp]
theorem jonesReflection_mulVec (data : ObliqueSnellData) (psi : JonesVec) :
    Matrix.mulVec (jonesReflection data) psi =
      ![((reflectionCoefficient (teAdmittance data 0) (teAdmittance data 1) : ℝ) : ℂ) * psi 0,
        ((reflectionCoefficient (tmAdmittance data 0) (tmAdmittance data 1) : ℝ) : ℂ) * psi 1] := by
  funext i
  fin_cases i <;>
    simp [jonesReflection, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem jonesTransmission_mulVec (data : ObliqueSnellData) (psi : JonesVec) :
    Matrix.mulVec (jonesTransmission data) psi =
      ![((transmissionCoefficient (teAdmittance data 0) (teAdmittance data 1) : ℝ) : ℂ) * psi 0,
        ((transmissionCoefficient (tmAdmittance data 0) (tmAdmittance data 1) : ℝ) : ℂ) * psi 1] := by
  funext i
  fin_cases i <;>
    simp [jonesTransmission, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The mode-weighted power proxy used by the TE/TM interface model. -/
def modePower (yTE yTM : ℝ) (psi : JonesVec) : ℝ :=
  yTE * Complex.normSq (psi 0) + yTM * Complex.normSq (psi 1)

def reflectedPower (data : ObliqueSnellData) (psi : JonesVec) : ℝ :=
  modePower (teAdmittance data 0) (tmAdmittance data 0)
    (Matrix.mulVec (jonesReflection data) psi)

def transmittedPower (data : ObliqueSnellData) (psi : JonesVec) : ℝ :=
  modePower (teAdmittance data 1) (tmAdmittance data 1)
    (Matrix.mulVec (jonesTransmission data) psi)

def incidentPower (data : ObliqueSnellData) (psi : JonesVec) : ℝ :=
  modePower (teAdmittance data 0) (tmAdmittance data 0) psi

theorem scalar_mode_power_balance
    {y₁ y₂ r t : ℝ} (hy₁ : 0 < y₁)
    (h : r ^ 2 + (y₂ / y₁) * t ^ 2 = 1) (a : ℂ) :
    y₁ * Complex.normSq ((r : ℂ) * a) +
        y₂ * Complex.normSq ((t : ℂ) * a) =
      y₁ * Complex.normSq a := by
  have hy₁0 : y₁ ≠ 0 := ne_of_gt hy₁
  rw [Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal]
  have hmul := congrArg (fun x : ℝ => y₁ * x) h
  field_simp [hy₁0] at hmul
  have hmul' : y₁ * (r * r) + y₂ * (t * t) = y₁ := by
    simpa [pow_two] using hmul
  calc
    y₁ * (r * r * Complex.normSq a) +
        y₂ * (t * t * Complex.normSq a) =
      (y₁ * (r * r) + y₂ * (t * t)) * Complex.normSq a := by ring
    _ = y₁ * Complex.normSq a := by rw [hmul']

theorem jones_interface_power_conservation
    (data : ObliqueSnellData) (psi : JonesVec) :
    reflectedPower data psi + transmittedPower data psi =
      incidentPower data psi := by
  unfold reflectedPower transmittedPower incidentPower modePower
  rw [jonesReflection_mulVec, jonesTransmission_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hte := scalar_mode_power_balance
    (teAdmittance_sideOne_pos data) (te_power_conservation data) (psi 0)
  have htm := scalar_mode_power_balance
    (tmAdmittance_sideOne_pos data) (tm_power_conservation data) (psi 1)
  simp only [Complex.normSq_mul, Complex.normSq_ofReal] at hte htm ⊢
  linarith

end ObliqueInterface

end
end MaxwellBridge
end LeanPolar
