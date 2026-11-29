module

public import LeanPolar.Maxwell.HarmonicWaveX
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signed orientation of Physlib's positive-x polarization ellipse

This module strengthens the existing Maxwell/Jones bridge with the sign that
Physlib's unsigned polarization-ellipse equation does not record.

The scope and conventions are deliberately explicit:

* the wave is Physlib's monochromatic **vacuum** `harmonicWaveX` family;
* the real electric field is
  `E_i = E₀_i cos (k c t - k x₀ + φ_i)`, equivalently the real part of the
  LeanPolar carrier `exp (i (k c t - k x₀))` times the Jones phasor;
* propagation is along positive `x`, and transverse coordinates are ordered
  as `(+y,+z)`, whose oriented normal is `+x`;
* signed rotation is `E_y (dE_z/dt) - E_z (dE_y/dt)`;
* LeanPolar fixes `S3 = 2 E₀_y E₀_z sin (φ_z - φ_y)`.

Thus the signed rotation equals `-(k c / 2) S3`.  When `k > 0`, a positive
LeanPolar `S3` gives negative rotation in the ordered `(+y,+z)` coordinate
plane.  If that plane is drawn with `+y` to the right and `+z` upward, this is
clockwise as time increases.  This is an explicit coordinate statement, not a
convention-free laboratory claim about the words "right" and "left".

No claim is made here about arbitrary Maxwell solutions, material media, or
an arbitrary propagation direction.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

/-- Signed area rate of the two transverse electric-field components of
Physlib's positive-x harmonic wave in the ordered `(+y,+z)` coordinates. -/
noncomputable def harmonicWaveXOrientedRotation
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ)
    (E₀ φ : Fin 2 → ℝ) (t : Time) (x : Space 3) : ℝ :=
  let A :=
    Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ
  Electromagnetism.ElectromagneticPotential.electricField 𝓕.c A t x
      (0 : Fin 2).succ *
    Time.deriv
      (fun τ =>
        Electromagnetism.ElectromagneticPotential.electricField 𝓕.c A τ x
          (1 : Fin 2).succ) t -
  Electromagnetism.ElectromagneticPotential.electricField 𝓕.c A t x
      (1 : Fin 2).succ *
    Time.deriv
      (fun τ =>
        Electromagnetism.ElectromagneticPotential.electricField 𝓕.c A τ x
          (0 : Fin 2).succ) t

/-- The oriented rotation of the actual Physlib electric field is the fixed
negative angular-frequency multiple of LeanPolar's algebraic `S3` coordinate.

The result holds at every time and position.  It uses Physlib's proved
electric-field and time-derivative formulas for the same `harmonicWaveX`; it is
not a statement merely about an independently defined Jones ellipse. -/
theorem harmonicWaveXOrientedRotation_eq_neg_half_s3
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (hk : k ≠ 0)
    (E₀ φ : Fin 2 → ℝ) (t : Time) (x : Space 3) :
    harmonicWaveXOrientedRotation 𝓕 k E₀ φ t x =
      -(k * (𝓕.c : ℝ)) / 2 *
        (JonesVec.toStokes (JonesVec.ofAmplitudePhase E₀ φ)).s3 := by
  simp only [harmonicWaveXOrientedRotation]
  rw [Electromagnetism.ElectromagneticPotential.harmonicWaveX_electricField_succ
    𝓕 k hk E₀ φ t x (0 : Fin 2)]
  rw [Electromagnetism.ElectromagneticPotential.harmonicWaveX_electricField_succ
    𝓕 k hk E₀ φ t x (1 : Fin 2)]
  rw [Electromagnetism.ElectromagneticPotential.harmonicWaveX_electricField_succ_time_deriv
    𝓕 k hk E₀ φ t x (0 : Fin 2)]
  rw [Electromagnetism.ElectromagneticPotential.harmonicWaveX_electricField_succ_time_deriv
    𝓕 k hk E₀ φ t x (1 : Fin 2)]
  rw [JonesVec.ofAmplitudePhase_toStokes_s3]
  let τ := k * (𝓕.c : ℝ) * t.val - k * x 0
  change
    E₀ 0 * Real.cos (τ + φ 0) *
          (-k * (𝓕.c : ℝ) * E₀ 1 * Real.sin (τ + φ 1)) -
        E₀ 1 * Real.cos (τ + φ 1) *
          (-k * (𝓕.c : ℝ) * E₀ 0 * Real.sin (τ + φ 0)) =
      -(k * (𝓕.c : ℝ)) / 2 *
        (2 * E₀ 0 * E₀ 1 * Real.sin (φ 1 - φ 0))
  have hphase : τ + φ 1 - (τ + φ 0) = φ 1 - φ 0 := by
    ring
  have hsine :
      Real.cos (τ + φ 0) * Real.sin (τ + φ 1) -
          Real.cos (τ + φ 1) * Real.sin (τ + φ 0) =
        Real.sin (φ 1 - φ 0) := by
    rw [← hphase, Real.sin_sub]
    ring
  rw [← hsine]
  ring

/-- At positive wave number, the sign of the oriented electric-field rotation
is opposite to the sign of LeanPolar's `S3` coordinate. -/
theorem harmonicWaveXOrientedRotation_neg_iff_s3_pos
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (hk : 0 < k)
    (E₀ φ : Fin 2 → ℝ) (t : Time) (x : Space 3) :
    harmonicWaveXOrientedRotation 𝓕 k E₀ φ t x < 0 ↔
      0 < (JonesVec.toStokes (JonesVec.ofAmplitudePhase E₀ φ)).s3 := by
  rw [harmonicWaveXOrientedRotation_eq_neg_half_s3 𝓕 k (ne_of_gt hk)]
  have hc : 0 < (𝓕.c : ℝ) := SpeedOfLight.val_pos 𝓕.c
  have hscale : 0 < k * (𝓕.c : ℝ) / 2 :=
    div_pos (mul_pos hk hc) (by norm_num)
  let s := (JonesVec.toStokes (JonesVec.ofAmplitudePhase E₀ φ)).s3
  have hrewrite : -(k * (𝓕.c : ℝ)) / 2 * s =
      -((k * (𝓕.c : ℝ) / 2) * s) := by
    ring
  change -(k * (𝓕.c : ℝ)) / 2 * s < 0 ↔ 0 < s
  rw [hrewrite, neg_lt_zero]
  exact mul_pos_iff_of_pos_left hscale

end MaxwellBridge
end LeanPolar
