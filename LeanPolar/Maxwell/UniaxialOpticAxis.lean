module

public import LeanPolar.Maxwell.AnisotropicMedium
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A uniaxial optic-axis plane-wave slice

This module adds one deliberately narrow anisotropic Maxwell milestone.  The
transverse reference axis is fixed to positive Cartesian x, which is also the
chosen optic axis of the uniaxial tensor

`diag (epsilonParallel, epsilonPerp, epsilonPerp)`.

The actual wave vector is `waveNumber • e_x`.  Since this algebraic API does
not assume `0 < waveNumber`, it covers positive, negative, and zero signed
x-axis wave vectors; it does not by itself assert physical positive-x
propagation.  For this signed x-axis wave vector the two transverse y/z
components see the same permittivity `epsilonPerp`; hence every transverse
Jones amplitude is an eigenmode once the explicitly named scalar dispersion
relation holds.  This is *not* a birefringence or retarder theorem:
birefringent phase splitting requires propagation away from the optic axis
and a two-mode construction.  The medium is homogeneous and frequency-domain,
as in `AnisotropicMedium`.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Matrix

noncomputable section

/-! ## Constitutive data -/

/-- The Cartesian permittivity tensor of a uniaxial medium whose optic axis
is the chosen Cartesian x axis.  No positivity, passivity, or reciprocity hypothesis
is silently bundled into this algebraic definition. -/
def opticAxisXPermittivity (epsilonParallel epsilonPerp : ℂ) :
    ConstitutiveTensor :=
  !![epsilonParallel, 0, 0;
    0, epsilonPerp, 0;
    0, 0, epsilonPerp]

/-- A homogeneous uniaxial medium with optic axis along the Cartesian x axis. -/
def opticAxisXMedium (epsilonParallel epsilonPerp mu : ℂ)
    (hmu : mu ≠ 0) : AnisotropicMedium where
  epsilon := opticAxisXPermittivity epsilonParallel epsilonPerp
  mu := mu
  mu_ne_zero := hmu

/-- The scalar dispersion hypothesis for a transverse signed x-axis wave
vector.  It is stated over complex constitutive parameters because the
base anisotropic frequency-domain model does not assume losslessness. -/
def OpticAxisXDispersion (epsilonPerp mu : ℂ) (omega waveNumber : ℝ) : Prop :=
  (waveNumber : ℂ) ^ 2 = (omega : ℂ) ^ 2 * mu * epsilonPerp

/-- The wave vector in this slice is a signed complex multiple of the chosen
x-axis reference vector.  No sign condition on `waveNumber` is present here. -/
@[simp]
theorem opticAxisX_waveVector_signed (waveNumber : ℝ) :
    waveVector waveNumber positiveXPropagation =
      (waveNumber : ℂ) • complexify positiveXAxis := by
  rfl

/-! ## Tensor action and eigenmodes -/

/-- Along the optic axis, the uniaxial tensor acts as scalar multiplication
by `epsilonPerp` on every y/z transverse Jones phasor. -/
theorem opticAxisXPermittivity_mulVec_positiveXPhasor
    (epsilonParallel epsilonPerp : ℂ) (psi : JonesVec) :
    (opticAxisXPermittivity epsilonParallel epsilonPerp).mulVec
        (positiveXPhasor psi).field =
      epsilonPerp • (positiveXPhasor psi).field := by
  funext i
  fin_cases i <;>
    simp [opticAxisXPermittivity, positiveXPhasor,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Every transverse Jones amplitude is an anisotropic electric eigenmode
for a wave whose vector is a signed multiple of the optic axis, provided the
explicit optic-axis dispersion relation holds. -/
theorem opticAxisX_eigenmode_of_dispersion
    (epsilonParallel epsilonPerp mu : ℂ) (hmu : mu ≠ 0)
    (omega waveNumber : ℝ)
    (psi : JonesVec)
    (hdisp : OpticAxisXDispersion epsilonPerp mu omega waveNumber) :
    AnisotropicEigenEquation
      (opticAxisXMedium epsilonParallel epsilonPerp mu hmu)
      omega
      (waveVector waveNumber positiveXPropagation)
      (positiveXPhasor psi).field := by
  unfold AnisotropicEigenEquation
  change
    crossProduct (waveVector waveNumber positiveXPropagation)
        (crossProduct (waveVector waveNumber positiveXPropagation)
          (positiveXPhasor psi).field) =
      (-((omega : ℂ) ^ 2 * mu)) •
        ((opticAxisXPermittivity epsilonParallel epsilonPerp).mulVec
          (positiveXPhasor psi).field)
  rw [waveVector_cross_waveVector_cross waveNumber positiveXPropagation
      (positiveXPhasor psi).field (positiveXPhasor psi).transverse,
    opticAxisXPermittivity_mulVec_positiveXPhasor]
  rw [smul_smul]
  have hcoeff : -((waveNumber : ℂ) ^ 2) =
      -((omega : ℂ) ^ 2 * mu) * epsilonPerp := by
    calc
      -((waveNumber : ℂ) ^ 2) =
          -(((omega : ℂ) ^ 2 * mu) * epsilonPerp) := by rw [hdisp]
      _ = -((omega : ℂ) ^ 2 * mu) * epsilonPerp := by ring
  rw [hcoeff]

/-! ## Jones-to-Maxwell construction -/

/-- Construct a source-free homogeneous anisotropic plane wave from an
arbitrary transverse Jones amplitude for the signed optic-axis wave-vector
case. -/
noncomputable def opticAxisXWaveOfJones
    (epsilonParallel epsilonPerp mu : ℂ) (hmu : mu ≠ 0)
    (omega waveNumber : ℝ) (homega : omega ≠ 0)
    (psi : JonesVec)
    (hdisp : OpticAxisXDispersion epsilonPerp mu omega waveNumber) :
    AnisotropicPlaneWave
      (opticAxisXMedium epsilonParallel epsilonPerp mu hmu)
      omega (waveVector waveNumber positiveXPropagation) :=
  anisotropicPlaneWave_of_eigenmode
    (opticAxisXMedium epsilonParallel epsilonPerp mu hmu)
    omega (waveVector waveNumber positiveXPropagation)
    (positiveXPhasor psi).field homega
    (opticAxisX_eigenmode_of_dispersion epsilonParallel epsilonPerp mu hmu
      omega waveNumber psi hdisp)

/-- The optic-axis construction preserves the supplied electric phasor. -/
@[simp]
theorem opticAxisXWaveOfJones_electric
    (epsilonParallel epsilonPerp mu : ℂ) (hmu : mu ≠ 0)
    (omega waveNumber : ℝ) (homega : omega ≠ 0)
    (psi : JonesVec)
    (hdisp : OpticAxisXDispersion epsilonPerp mu omega waveNumber) :
    (opticAxisXWaveOfJones epsilonParallel epsilonPerp mu hmu omega waveNumber
      homega psi hdisp).electric = (positiveXPhasor psi).field := by
  rfl

/-- The electric field of an optic-axis Jones wave is ordinarily transverse
to the positive-x *reference axis*.  This is a frame statement; without a
sign hypothesis on `waveNumber`, it is not a physical direction-of-propagation
claim. -/
theorem opticAxisXWaveOfJones_transverse
    (epsilonParallel epsilonPerp mu : ℂ) (hmu : mu ≠ 0)
    (omega waveNumber : ℝ) (homega : omega ≠ 0)
    (psi : JonesVec)
    (hdisp : OpticAxisXDispersion epsilonPerp mu omega waveNumber) :
    MaxwellTransverse positiveXPropagation
      (opticAxisXWaveOfJones epsilonParallel epsilonPerp mu hmu omega waveNumber
        homega psi hdisp).electric := by
  rw [opticAxisXWaveOfJones_electric]
  exact (positiveXPhasor psi).transverse

/-- Jones-coordinate extraction from the constructed optic-axis wave
recovers the arbitrary input amplitude exactly. -/
@[simp]
theorem opticAxisXWaveOfJones_toJones
    (epsilonParallel epsilonPerp mu : ℂ) (hmu : mu ≠ 0)
    (omega waveNumber : ℝ) (homega : omega ≠ 0)
    (psi : JonesVec)
    (hdisp : OpticAxisXDispersion epsilonPerp mu omega waveNumber) :
    (opticAxisXWaveOfJones epsilonParallel epsilonPerp mu hmu omega waveNumber
      homega psi hdisp).toJones positiveXFrame
        (opticAxisXWaveOfJones_transverse epsilonParallel epsilonPerp mu hmu
          omega waveNumber homega psi hdisp) = psi := by
  change positiveXFrame.toJones (positiveXPhasor psi) = psi
  exact positiveXFrame_toJones_positiveXPhasor psi

/-- Jones intensity of the constructed optic-axis wave equals the intensity
of its input Jones amplitude.  This is an electric-phasor norm identity, not
a Poynting-flux or material-energy theorem. -/
@[simp]
theorem opticAxisXWaveOfJones_toJones_intensity
    (epsilonParallel epsilonPerp mu : ℂ) (hmu : mu ≠ 0)
    (omega waveNumber : ℝ) (homega : omega ≠ 0)
    (psi : JonesVec)
    (hdisp : OpticAxisXDispersion epsilonPerp mu omega waveNumber) :
    ((opticAxisXWaveOfJones epsilonParallel epsilonPerp mu hmu omega waveNumber
      homega psi hdisp).toJones positiveXFrame
        (opticAxisXWaveOfJones_transverse epsilonParallel epsilonPerp mu hmu
          omega waveNumber homega psi hdisp)).intensity = psi.intensity := by
  rw [opticAxisXWaveOfJones_toJones]

end
end MaxwellBridge
end LeanPolar
