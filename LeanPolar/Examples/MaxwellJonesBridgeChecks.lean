module

public import LeanPolar.Maxwell.HarmonicWaveX
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Maxwell/Jones bridge regression checks

These checks fix LeanPolar's algebraic phase and S3 convention for the
positive-x Physlib harmonic-wave adapter.  The circular labels remain algebraic;
no laboratory handedness convention is asserted.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellJonesBridgeChecks

def horizontalAmplitude : Fin 2 → ℝ := ![1, 0]
def equalPhase : Fin 2 → ℝ := ![0, 0]

noncomputable def balancedAmplitude : Fin 2 → ℝ :=
  ![Real.sqrt 2 / 2, Real.sqrt 2 / 2]

noncomputable def plusQuarterPhase : Fin 2 → ℝ :=
  ![0, Real.pi / 2]

noncomputable def minusQuarterPhase : Fin 2 → ℝ :=
  ![0, -(Real.pi / 2)]

/-- Unit horizontal amplitude at zero phase is the canonical horizontal phasor. -/
theorem horizontal_phasor :
    JonesVec.ofAmplitudePhase horizontalAmplitude equalPhase =
      ![(1 : ℂ), 0] := by
  funext i
  fin_cases i <;>
    simp [JonesVec.ofAmplitudePhase, horizontalAmplitude, equalPhase]

theorem horizontal_toStokes :
    JonesVec.toStokes
        (JonesVec.ofAmplitudePhase horizontalAmplitude equalPhase) =
      Stokes.horizontal := by
  rw [horizontal_phasor]
  ext <;>
    norm_num [JonesVec.toStokes, JonesVec.toCoherency, Coherency.toStokes,
      Stokes.horizontal]

/-- Equal balanced amplitudes and equal phase give the unit diagonal state. -/
theorem equalPhase_diagonal_toStokes :
    JonesVec.toStokes
        (JonesVec.ofAmplitudePhase balancedAmplitude equalPhase) =
      Stokes.diagonal := by
  have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num)
  ext <;>
    simp [JonesVec.toStokes, JonesVec.toCoherency, Coherency.toStokes,
      JonesVec.ofAmplitudePhase, balancedAmplitude, equalPhase,
      Stokes.diagonal, Matrix.vecMulVec_apply] <;>
    nlinarith

/-- Relative phase +pi/2 gives algebraic S3 = +1. -/
theorem plusQuarterPhase_s3 :
    (JonesVec.toStokes
      (JonesVec.ofAmplitudePhase balancedAmplitude plusQuarterPhase)).s3 = 1 := by
  rw [JonesVec.ofAmplitudePhase_toStokes_s3]
  simp [balancedAmplitude, plusQuarterPhase]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Relative phase +pi/2 fixes the complete algebraic right-circular state. -/
theorem plusQuarterPhase_toStokes :
    JonesVec.toStokes
        (JonesVec.ofAmplitudePhase balancedAmplitude plusQuarterPhase) =
      Stokes.rightCircular := by
  have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num)
  ext <;>
    simp [JonesVec.toStokes, JonesVec.toCoherency, Coherency.toStokes,
      JonesVec.ofAmplitudePhase_apply_eq_cos_add_sin_mul_I,
      balancedAmplitude, plusQuarterPhase, Stokes.rightCircular,
      Matrix.vecMulVec_apply] <;>
    nlinarith

/-- Relative phase -pi/2 gives algebraic S3 = -1. -/
theorem minusQuarterPhase_s3 :
    (JonesVec.toStokes
      (JonesVec.ofAmplitudePhase balancedAmplitude minusQuarterPhase)).s3 = -1 := by
  rw [JonesVec.ofAmplitudePhase_toStokes_s3]
  simp [balancedAmplitude, minusQuarterPhase]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Relative phase -pi/2 fixes the complete algebraic left-circular state. -/
theorem minusQuarterPhase_toStokes :
    JonesVec.toStokes
        (JonesVec.ofAmplitudePhase balancedAmplitude minusQuarterPhase) =
      Stokes.leftCircular := by
  have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num)
  ext <;>
    simp [JonesVec.toStokes, JonesVec.toCoherency, Coherency.toStokes,
      JonesVec.ofAmplitudePhase_apply_eq_cos_add_sin_mul_I,
      balancedAmplitude, minusQuarterPhase, Stokes.leftCircular,
      Matrix.vecMulVec_apply] <;>
    nlinarith

/-- Zero amplitude still maps to a physical Stokes state. -/
theorem zeroAmplitude_physical :
    (JonesVec.toStokes
      (JonesVec.ofAmplitudePhase (0 : Fin 2 → ℝ) equalPhase)).Physical :=
  JonesVec.toStokes_physical _

/-- Zero is excluded by LeanPolar's strict fully-polarized definition. -/
theorem zeroAmplitude_not_fullyPolarized :
    ¬ (JonesVec.toStokes
      (JonesVec.ofAmplitudePhase (0 : Fin 2 → ℝ) equalPhase)).FullyPolarized := by
  intro h
  have hs0 := h.1
  rw [JonesVec.toStokes_s0_eq_intensity] at hs0
  simp [JonesVec.intensity, JonesVec.ofAmplitudePhase] at hs0

/-- Zero amplitude fixes the complete dark Stokes state. -/
theorem zeroAmplitude_toStokes :
    JonesVec.toStokes
        (JonesVec.ofAmplitudePhase (0 : Fin 2 → ℝ) equalPhase) =
      Stokes.dark := by
  ext <;>
    simp [JonesVec.toStokes, JonesVec.toCoherency, Coherency.toStokes,
      JonesVec.ofAmplitudePhase, Stokes.dark, Matrix.vecMulVec_apply]

/-- Every Jones vector receives the canonical same-wave certificate. -/
theorem arbitraryJones_certificate
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (hk : k ≠ 0)
    (ψ : JonesVec) :
    MaxwellBridge.HarmonicWaveXJonesCertificate 𝓕 k
      ψ.canonicalAmplitude ψ.canonicalPhase :=
  MaxwellBridge.harmonicWaveXOfJonesCertificate 𝓕 k hk ψ

/-- The arbitrary-Jones field theorem is stated in terms of the original phasor. -/
theorem arbitraryJones_transverse_field
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (hk : k ≠ 0)
    (ψ : JonesVec) (t : Time) (x : Space 3) (i : Fin 2) :
    Electromagnetism.ElectromagneticPotential.electricField 𝓕.c
      (MaxwellBridge.harmonicWaveXOfJones 𝓕 k ψ) t x i.succ =
      Complex.re (MaxwellBridge.carrier 𝓕 k t x * ψ i) :=
  MaxwellBridge.harmonicWaveXOfJones_transverse_eq_re_carrier_mul
    𝓕 k hk ψ t x i

/-- Regression target: the common Maxwell carrier must not alter the Jones
Stokes state. -/
theorem arbitraryJones_carrier_toStokes
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ)
    (ψ : JonesVec) (t : Time) (x : Space 3) :
    JonesVec.toStokes (MaxwellBridge.carrier 𝓕 k t x • ψ) =
      JonesVec.toStokes ψ :=
  MaxwellBridge.carrier_smul_toStokes 𝓕 k ψ t x

end MaxwellJonesBridgeChecks
end LeanPolar
