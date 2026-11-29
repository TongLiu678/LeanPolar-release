module

public import LeanPolar.Maxwell.UniaxialOpticAxis
import Mathlib.Tactic.NormNum

/-!
# Regression checks for the uniaxial optic-axis slice

These checks intentionally exercise arbitrary Jones amplitudes under the
explicit optic-axis dispersion hypothesis.  They do not model a birefringent
retarder, a finite slab, loss/passivity, or an experiment.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

example (epsilonParallel epsilonPerp : ℂ) (psi : JonesVec) :
    (opticAxisXPermittivity epsilonParallel epsilonPerp).mulVec
        (positiveXPhasor psi).field =
      epsilonPerp • (positiveXPhasor psi).field :=
  opticAxisXPermittivity_mulVec_positiveXPhasor
    epsilonParallel epsilonPerp psi

example (epsilonParallel epsilonPerp mu : ℂ) (hmu : mu ≠ 0)
    (omega waveNumber : ℝ) (homega : omega ≠ 0) (psi : JonesVec)
    (hdisp : OpticAxisXDispersion epsilonPerp mu omega waveNumber) :
    (opticAxisXWaveOfJones epsilonParallel epsilonPerp mu hmu omega waveNumber
      homega psi hdisp).toJones positiveXFrame
        (opticAxisXWaveOfJones_transverse epsilonParallel epsilonPerp mu hmu
          omega waveNumber homega psi hdisp) = psi :=
  opticAxisXWaveOfJones_toJones epsilonParallel epsilonPerp mu hmu
    omega waveNumber homega psi hdisp

example (epsilonParallel epsilonPerp mu : ℂ) (hmu : mu ≠ 0)
    (omega waveNumber : ℝ) (homega : omega ≠ 0) (psi : JonesVec)
    (hdisp : OpticAxisXDispersion epsilonPerp mu omega waveNumber) :
    ((opticAxisXWaveOfJones epsilonParallel epsilonPerp mu hmu omega waveNumber
      homega psi hdisp).toJones positiveXFrame
        (opticAxisXWaveOfJones_transverse epsilonParallel epsilonPerp mu hmu
          omega waveNumber homega psi hdisp)).intensity = psi.intensity :=
  opticAxisXWaveOfJones_toJones_intensity epsilonParallel epsilonPerp mu hmu
    omega waveNumber homega psi hdisp

/-! ## A concrete non-isotropic instance -/

/-- A concrete uniaxial tensor whose optic-axis and transverse permittivities
are genuinely different. -/
def concreteNonIsotropicEpsilonParallel : ℂ := 2
def concreteNonIsotropicEpsilonPerp : ℂ := 4
def concreteNonIsotropicMu : ℂ := 1
def concreteNonIsotropicOmega : ℝ := 1
def concreteNonIsotropicWaveNumber : ℝ := 2
def concreteNonIsotropicJones : JonesVec := ![(1 : ℂ), Complex.I]

theorem concreteNonIsotropicEpsilon_distinct :
    concreteNonIsotropicEpsilonParallel ≠
      concreteNonIsotropicEpsilonPerp := by
  norm_num [concreteNonIsotropicEpsilonParallel,
    concreteNonIsotropicEpsilonPerp]

theorem concreteNonIsotropicMu_ne_zero : concreteNonIsotropicMu ≠ 0 := by
  norm_num [concreteNonIsotropicMu]

theorem concreteNonIsotropicOmega_ne_zero :
    concreteNonIsotropicOmega ≠ 0 := by
  norm_num [concreteNonIsotropicOmega]

/-- The explicit complex-valued dispersion equation holds for
`(epsilonParallel, epsilonPerp, mu, omega, waveNumber) = (2, 4, 1, 1, 2)`.
The unequal first two entries ensure this is not the isotropic specialization. -/
theorem concreteNonIsotropic_dispersion :
    OpticAxisXDispersion concreteNonIsotropicEpsilonPerp
      concreteNonIsotropicMu concreteNonIsotropicOmega
      concreteNonIsotropicWaveNumber := by
  norm_num [OpticAxisXDispersion, concreteNonIsotropicEpsilonPerp,
    concreteNonIsotropicMu, concreteNonIsotropicOmega,
    concreteNonIsotropicWaveNumber]

/-- A non-vacuous source-free anisotropic plane wave for the concrete
non-isotropic tensor. -/
noncomputable def concreteNonIsotropicWave :
    AnisotropicPlaneWave
      (opticAxisXMedium concreteNonIsotropicEpsilonParallel
        concreteNonIsotropicEpsilonPerp concreteNonIsotropicMu
        concreteNonIsotropicMu_ne_zero)
      concreteNonIsotropicOmega
      (waveVector concreteNonIsotropicWaveNumber positiveXPropagation) :=
  opticAxisXWaveOfJones concreteNonIsotropicEpsilonParallel
    concreteNonIsotropicEpsilonPerp concreteNonIsotropicMu
    concreteNonIsotropicMu_ne_zero concreteNonIsotropicOmega
    concreteNonIsotropicWaveNumber concreteNonIsotropicOmega_ne_zero
    concreteNonIsotropicJones concreteNonIsotropic_dispersion

theorem concreteNonIsotropicWave_electric :
    concreteNonIsotropicWave.electric =
      (positiveXPhasor concreteNonIsotropicJones).field := by
  simp [concreteNonIsotropicWave]

theorem concreteNonIsotropicWave_transverse :
    MaxwellTransverse positiveXPropagation concreteNonIsotropicWave.electric := by
  simpa [concreteNonIsotropicWave] using
    (opticAxisXWaveOfJones_transverse concreteNonIsotropicEpsilonParallel
      concreteNonIsotropicEpsilonPerp concreteNonIsotropicMu
      concreteNonIsotropicMu_ne_zero concreteNonIsotropicOmega
      concreteNonIsotropicWaveNumber concreteNonIsotropicOmega_ne_zero
      concreteNonIsotropicJones concreteNonIsotropic_dispersion)

theorem concreteNonIsotropicWave_toJones :
    concreteNonIsotropicWave.toJones positiveXFrame
      concreteNonIsotropicWave_transverse = concreteNonIsotropicJones := by
  simp [concreteNonIsotropicWave]

end
end MaxwellBridge
end LeanPolar
