module

public import LeanPolar.Maxwell.SignedEllipse
public import LeanPolar.Examples.MaxwellJonesBridgeChecks
import Mathlib.Tactic.Ring

/-!
# Signed polarization-ellipse regression checks

These checks pin the oriented-rotation convention for Physlib's positive-x,
monochromatic vacuum harmonic wave.  The ordered transverse coordinates are
`(+y, +z)`, and the physical electric field is the real part of the
`exp(i (k c t - k x))` carrier times the Jones phasor.

The names `rightCircular` and `leftCircular` remain LeanPolar's algebraic
labels (`S3 = +1` and `S3 = -1`).  These checks do not assert a convention-free
laboratory handedness label.
-/

@[expose] public section

namespace LeanPolar
namespace SignedEllipseChecks

/-- The signed ellipse bridge is a theorem about the actual Physlib electric
field and its actual `Time.deriv`, not only about an abstract Jones curve. -/
theorem generic_oriented_rotation
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (hk : k ≠ 0)
    (E₀ φ : Fin 2 → ℝ) (t : Time) (x : Space 3) :
    MaxwellBridge.harmonicWaveXOrientedRotation 𝓕 k E₀ φ t x =
      -(k * (𝓕.c : ℝ)) / 2 *
        (JonesVec.toStokes (JonesVec.ofAmplitudePhase E₀ φ)).s3 :=
  MaxwellBridge.harmonicWaveXOrientedRotation_eq_neg_half_s3
    𝓕 k hk E₀ φ t x

/-- For positive wave number, negative oriented rotation is exactly positive
LeanPolar `S3` in the fixed `(+y,+z)` transverse frame. -/
theorem positiveWaveNumber_rotation_neg_iff_s3_pos
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (hk : 0 < k)
    (E₀ φ : Fin 2 → ℝ) (t : Time) (x : Space 3) :
    MaxwellBridge.harmonicWaveXOrientedRotation 𝓕 k E₀ φ t x < 0 ↔
      0 < (JonesVec.toStokes (JonesVec.ofAmplitudePhase E₀ φ)).s3 :=
  MaxwellBridge.harmonicWaveXOrientedRotation_neg_iff_s3_pos
    𝓕 k hk E₀ φ t x

/-- Algebraic right-circular (`S3 = +1`) rotates with negative signed area
rate for positive angular frequency under the fixed convention. -/
theorem algebraicRightCircular_rotation
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (hk : k ≠ 0)
    (t : Time) (x : Space 3) :
    MaxwellBridge.harmonicWaveXOrientedRotation 𝓕 k
        MaxwellJonesBridgeChecks.balancedAmplitude
        MaxwellJonesBridgeChecks.plusQuarterPhase t x =
      -(k * (𝓕.c : ℝ)) / 2 := by
  rw [MaxwellBridge.harmonicWaveXOrientedRotation_eq_neg_half_s3
    𝓕 k hk]
  rw [MaxwellJonesBridgeChecks.plusQuarterPhase_s3]
  ring

/-- Algebraic left-circular (`S3 = -1`) gives the opposite signed area rate. -/
theorem algebraicLeftCircular_rotation
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (hk : k ≠ 0)
    (t : Time) (x : Space 3) :
    MaxwellBridge.harmonicWaveXOrientedRotation 𝓕 k
        MaxwellJonesBridgeChecks.balancedAmplitude
        MaxwellJonesBridgeChecks.minusQuarterPhase t x =
      k * (𝓕.c : ℝ) / 2 := by
  rw [MaxwellBridge.harmonicWaveXOrientedRotation_eq_neg_half_s3
    𝓕 k hk]
  rw [MaxwellJonesBridgeChecks.minusQuarterPhase_s3]
  ring

end SignedEllipseChecks
end LeanPolar
