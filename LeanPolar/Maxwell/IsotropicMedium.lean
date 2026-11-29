module

public import LeanPolar.Maxwell.TransverseJones
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Frequency-domain plane waves in a homogeneous isotropic medium

This module is the first non-vacuum step of the Maxwell bridge.  It does not
claim to formalize the full space-time Maxwell PDE, interfaces, dispersion in
anisotropic media, or boundary conditions.  Instead it makes the standard
frequency-domain plane-wave reduction explicit:

* `epsilon` and `mu` are positive real constitutive constants;
* `k` is a real wave number and `n` is a unit propagation direction;
* the electric phasor is transverse to `k`;
* the magnetic phasor is constructed from `k × E`;
* the two curl equations follow from the dispersion relation.

The important research-facing point is that the construction is frame-safe:
the electric phasor is still converted to a Jones vector through
`OrientedTransverseFrame.toJones`, so the non-vacuum Maxwell layer reuses the
same Jones/coherency/Stokes semantics instead of defining a second convention.
The sign convention is the time-harmonic convention encoded by
`k × E = omega * mu * H` and `k × H = - omega * epsilon * E`.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Matrix

open scoped Matrix

noncomputable section

/-- A homogeneous isotropic, lossless medium at the algebraic level. -/
structure IsotropicMedium where
  epsilon : ℝ
  mu : ℝ
  epsilon_pos : 0 < epsilon
  mu_pos : 0 < mu

namespace IsotropicMedium

/-- The frequency factor `omega * mu`, represented in the complex field. -/
def omegaMu (medium : IsotropicMedium) (omega : ℝ) : ℂ :=
  (omega : ℂ) * (medium.mu : ℂ)

/-- The frequency factor `omega * epsilon`, represented in the complex field. -/
def omegaEpsilon (medium : IsotropicMedium) (omega : ℝ) : ℂ :=
  (omega : ℂ) * (medium.epsilon : ℂ)

theorem omegaMu_ne_zero (medium : IsotropicMedium) (omega : ℝ)
    (homega : omega ≠ 0) :
    medium.omegaMu omega ≠ 0 := by
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr homega)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt medium.mu_pos))

theorem omegaEpsilon_ne_zero (medium : IsotropicMedium) (omega : ℝ)
    (homega : omega ≠ 0) :
    medium.omegaEpsilon omega ≠ 0 := by
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr homega)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt medium.epsilon_pos))

end IsotropicMedium

/-- A real wave number and direction, lifted to the complex spatial field. -/
def waveVector (waveNumber : ℝ) (direction : PropagationDirection) :
    ComplexSpatialVector :=
  (waveNumber : ℂ) • complexify direction.unit

/-- The scalar dispersion relation for the homogeneous isotropic medium. -/
def Dispersion (medium : IsotropicMedium) (omega waveNumber : ℝ) : Prop :=
  waveNumber ^ 2 = medium.epsilon * medium.mu * omega ^ 2

/-- Algebraic frequency-domain plane-wave Maxwell equations. -/
structure IsotropicPlaneWave (medium : IsotropicMedium)
    (omega waveNumber : ℝ) (direction : PropagationDirection) where
  electric : ComplexSpatialVector
  magnetic : ComplexSpatialVector
  electric_transverse : MaxwellTransverse direction electric
  magnetic_transverse :
    complexBilinearDot (complexify direction.unit) magnetic = 0
  faraday :
    crossProduct (waveVector waveNumber direction) electric =
      medium.omegaMu omega • magnetic
  ampere :
    crossProduct (waveVector waveNumber direction) magnetic =
      (-medium.omegaEpsilon omega) • electric

/-- The magnetic phasor forced by the first curl equation. -/
def magneticFromElectric (medium : IsotropicMedium) (omega waveNumber : ℝ)
    (direction : PropagationDirection) (electric : ComplexSpatialVector) :
    ComplexSpatialVector :=
  (1 / medium.omegaMu omega) •
    (crossProduct (waveVector waveNumber direction) electric)

theorem complexBilinearDot_smul_left (a : ℂ)
    (u v : ComplexSpatialVector) :
    complexBilinearDot (a • u) v = a * complexBilinearDot u v := by
  simp only [complexBilinearDot, Pi.smul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem complexBilinearDot_smul_right (a : ℂ)
    (u v : ComplexSpatialVector) :
    complexBilinearDot u (a • v) = a * complexBilinearDot u v := by
  simp only [complexBilinearDot, Pi.smul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem crossProduct_smul_left (a : ℂ)
    (u v : ComplexSpatialVector) :
    crossProduct (a • u) v = a • crossProduct u v := by
  change (crossProduct (a • u)) v = _
  rw [LinearMap.map_smul]
  rfl

theorem crossProduct_smul_right (a : ℂ)
    (u v : ComplexSpatialVector) :
    crossProduct u (a • v) = a • crossProduct u v := by
  change (crossProduct u) (a • v) = _
  rw [LinearMap.map_smul]

theorem waveVector_dot_electric (waveNumber : ℝ)
    (direction : PropagationDirection) (electric : ComplexSpatialVector) :
    complexBilinearDot (waveVector waveNumber direction) electric =
      (waveNumber : ℂ) *
        complexBilinearDot (complexify direction.unit) electric := by
  rw [waveVector, complexBilinearDot_smul_left]

theorem waveVector_dot_self (waveNumber : ℝ)
    (direction : PropagationDirection) :
    complexBilinearDot (waveVector waveNumber direction)
        (waveVector waveNumber direction) =
      (waveNumber ^ 2 : ℂ) := by
  rw [waveVector, complexBilinearDot_smul_left,
    complexBilinearDot_smul_right,
    complexBilinearDot_complexify, direction.unit_dot_self]
  norm_num
  ring

theorem waveVector_transverse (waveNumber : ℝ)
    (direction : PropagationDirection) (electric : ComplexSpatialVector)
    (helectric : MaxwellTransverse direction electric) :
    complexBilinearDot (waveVector waveNumber direction) electric = 0 := by
  rw [waveVector_dot_electric, helectric, mul_zero]

theorem waveVector_cross_waveVector_cross (waveNumber : ℝ)
    (direction : PropagationDirection) (electric : ComplexSpatialVector)
    (helectric : MaxwellTransverse direction electric) :
    crossProduct (waveVector waveNumber direction)
        (crossProduct (waveVector waveNumber direction) electric) =
      (-((waveNumber : ℂ) ^ 2)) • electric := by
  rw [cross_cross_eq_smul_sub_smul']
  have hdot :
      (waveVector waveNumber direction) ⬝ᵥ electric = 0 := by
    exact waveVector_transverse waveNumber direction electric helectric
  have hnorm :
      (waveVector waveNumber direction) ⬝ᵥ
          (waveVector waveNumber direction) = (waveNumber ^ 2 : ℂ) := by
    exact waveVector_dot_self waveNumber direction
  rw [hdot, hnorm]
  simp

theorem magneticFromElectric_transverse
    (medium : IsotropicMedium) (omega waveNumber : ℝ)
    (direction : PropagationDirection) (electric : ComplexSpatialVector)
    (helectric : MaxwellTransverse direction electric) :
    complexBilinearDot (complexify direction.unit)
        (magneticFromElectric medium omega waveNumber direction electric) = 0 := by
  unfold magneticFromElectric
  rw [complexBilinearDot_smul_right]
  have hcross :
      complexBilinearDot (complexify direction.unit)
          (crossProduct (waveVector waveNumber direction) electric) = 0 := by
    rw [waveVector, crossProduct_smul_left,
      complexBilinearDot_smul_right]
    change (waveNumber : ℂ) *
      ((complexify direction.unit) ⬝ᵥ
        (complexify direction.unit ⨯₃ electric)) = 0
    rw [dot_self_cross]
    simp
  rw [hcross, mul_zero]

theorem magneticFromElectric_faraday
    (medium : IsotropicMedium) (omega waveNumber : ℝ)
    (direction : PropagationDirection) (electric : ComplexSpatialVector)
    (homega : omega ≠ 0) (helectric : MaxwellTransverse direction electric) :
    crossProduct (waveVector waveNumber direction) electric =
      medium.omegaMu omega •
        magneticFromElectric medium omega waveNumber direction electric := by
  unfold magneticFromElectric
  rw [smul_smul]
  have hmu := medium.omegaMu_ne_zero omega homega
  simp [one_div, hmu]

theorem magneticFromElectric_ampere
    (medium : IsotropicMedium) (omega waveNumber : ℝ)
    (direction : PropagationDirection) (electric : ComplexSpatialVector)
    (homega : omega ≠ 0) (hdisp : Dispersion medium omega waveNumber)
    (helectric : MaxwellTransverse direction electric) :
    crossProduct (waveVector waveNumber direction)
        (magneticFromElectric medium omega waveNumber direction electric) =
      (-medium.omegaEpsilon omega) • electric := by
  unfold magneticFromElectric
  rw [crossProduct_smul_right]
  rw [waveVector_cross_waveVector_cross waveNumber direction electric helectric]
  have hmu := medium.omegaMu_ne_zero omega homega
  have hdispC :
      (waveNumber : ℂ) ^ 2 =
        (medium.epsilon * medium.mu * omega ^ 2 : ℝ) := by
    simpa using congrArg (fun r : ℝ => (r : ℂ)) (show
      waveNumber ^ 2 = medium.epsilon * medium.mu * omega ^ 2 from hdisp)
  rw [hdispC]
  rw [smul_smul]
  have hcoeff :
      (1 / medium.omegaMu omega) *
          (-((medium.epsilon * medium.mu * omega ^ 2 : ℝ) : ℂ)) =
        -medium.omegaEpsilon omega := by
    simp only [IsotropicMedium.omegaMu, IsotropicMedium.omegaEpsilon]
    have hω : (omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr homega
    have hμ : (medium.mu : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt medium.mu_pos)
    field_simp [hmu, hω, hμ]
    push_cast
    ring
  rw [hcoeff]

/- The two frequency-domain divergence constraints follow from the
    transversality fields carried by an isotropic plane wave.  They are stated
    with the wave vector so that they are the algebraic plane-wave form of
    `div (epsilon E) = 0` and `div (mu H) = 0` for constant nonzero scalar
    constitutive parameters. -/
theorem isotropicPlaneWave_electric_divergence
    (wave : IsotropicPlaneWave medium omega waveNumber direction) :
    complexBilinearDot (waveVector waveNumber direction) wave.electric = 0 := by
  exact waveVector_transverse waveNumber direction wave.electric
    wave.electric_transverse

theorem isotropicPlaneWave_magnetic_divergence
    (wave : IsotropicPlaneWave medium omega waveNumber direction) :
    complexBilinearDot (waveVector waveNumber direction) wave.magnetic = 0 := by
  rw [waveVector_dot_electric]
  simp [wave.magnetic_transverse]

/-- Construct the magnetic field and both curl equations from a transverse E. -/
noncomputable def isotropicPlaneWave_of_electric
    (medium : IsotropicMedium) (omega waveNumber : ℝ)
    (direction : PropagationDirection) (electric : ComplexSpatialVector)
    (homega : omega ≠ 0) (hdisp : Dispersion medium omega waveNumber)
    (helectric : MaxwellTransverse direction electric) :
    IsotropicPlaneWave medium omega waveNumber direction := by
  refine {
    electric := electric
    magnetic := magneticFromElectric medium omega waveNumber direction electric
    electric_transverse := helectric
    magnetic_transverse := magneticFromElectric_transverse medium omega waveNumber
      direction electric helectric
    faraday := magneticFromElectric_faraday medium omega waveNumber direction electric
      homega helectric
    ampere := magneticFromElectric_ampere medium omega waveNumber direction electric
      homega hdisp helectric }

/-- The Jones coordinates of a medium plane wave are the existing frame
coordinates of its electric phasor. -/
def isotropicPlaneWaveJones
    {medium : IsotropicMedium} {omega waveNumber : ℝ}
    {direction : PropagationDirection}
    (frame : OrientedTransverseFrame direction)
    (wave : IsotropicPlaneWave medium omega waveNumber direction) : JonesVec :=
  frame.toJones ⟨wave.electric, wave.electric_transverse⟩

/- Construct the full frequency-domain Maxwell plane wave represented by a
    Jones vector in a chosen oriented transverse frame. -/
noncomputable def isotropicPlaneWave_of_jones
    (medium : IsotropicMedium) (omega waveNumber : ℝ)
    (direction : PropagationDirection)
    (frame : OrientedTransverseFrame direction) (psi : JonesVec)
    (homega : omega ≠ 0) (hdisp : Dispersion medium omega waveNumber) :
    IsotropicPlaneWave medium omega waveNumber direction :=
  isotropicPlaneWave_of_electric medium omega waveNumber direction
    (frame.ofJones psi).field homega hdisp (frame.ofJones psi).transverse

/- The Jones-to-Maxwell construction is a right inverse of Jones extraction.
    This is the frame-safe bridge theorem missing from the earlier isotropic
    layer: arbitrary propagation direction is allowed, but the medium remains
    homogeneous, isotropic, source-free and frequency-domain. -/
@[simp]
theorem isotropicPlaneWaveJones_of_jones
    (medium : IsotropicMedium) (omega waveNumber : ℝ)
    (direction : PropagationDirection)
    (frame : OrientedTransverseFrame direction) (psi : JonesVec)
    (homega : omega ≠ 0) (hdisp : Dispersion medium omega waveNumber) :
    isotropicPlaneWaveJones frame
        (isotropicPlaneWave_of_jones medium omega waveNumber direction
          frame psi homega hdisp) = psi := by
  change frame.toJones (frame.ofJones psi) = psi
  exact frame.toJones_ofJones psi

/- Extracting Jones coordinates from an arbitrary isotropic plane wave and
    reconstructing its electric phasor returns the original field. -/
theorem isotropicPlaneWave_of_jones_reconstructs_electric
    (medium : IsotropicMedium) (omega waveNumber : ℝ)
    (direction : PropagationDirection)
    (frame : OrientedTransverseFrame direction)
    (wave : IsotropicPlaneWave medium omega waveNumber direction)
    (homega : omega ≠ 0) (hdisp : Dispersion medium omega waveNumber) :
    (isotropicPlaneWave_of_jones medium omega waveNumber direction frame
      (isotropicPlaneWaveJones frame wave) homega hdisp).electric =
      wave.electric := by
  change
    (frame.ofJones (isotropicPlaneWaveJones frame wave)).field = wave.electric
  exact congrArg TransversePhasor.field
    (frame.ofJones_toJones ⟨wave.electric, wave.electric_transverse⟩)

end
end MaxwellBridge
end LeanPolar
