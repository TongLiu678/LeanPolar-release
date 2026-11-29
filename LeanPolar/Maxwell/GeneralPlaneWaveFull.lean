module

public import LeanPolar.Maxwell.GeneralMedium

/-!
# Four-equation certificate for homogeneous anisotropic plane waves

`GeneralAnisotropicPlaneWave` stores the two frequency-domain curl equations.
For nonzero frequency, `GeneralMedium` derives the two constitutive divergence
equations.  This module packages all four equations into one explicit record.
It is a homogeneous, source-free plane-wave result; it is not a claim about
arbitrary spatially varying boundary-value Maxwell PDEs.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

structure GeneralAnisotropicPlaneWaveFull
    (medium : GeneralAnisotropicMedium) (omega : ℝ)
    (k : ComplexSpatialVector) where
  electric : ComplexSpatialVector
  magnetic : ComplexSpatialVector
  faraday :
    crossProduct k electric =
      (omega : ℂ) • (medium.mu.mulVec magnetic)
  ampere :
    crossProduct k magnetic =
      (-((omega : ℂ))) • (medium.epsilon.mulVec electric)
  electric_divergence :
    complexBilinearDot k (medium.epsilon.mulVec electric) = 0
  magnetic_divergence :
    complexBilinearDot k (medium.mu.mulVec magnetic) = 0

namespace GeneralAnisotropicPlaneWaveFull

/-- Forget the two divergence fields and recover the existing curl-equation
plane-wave structure. -/
def toPlaneWave
    {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWaveFull medium omega k) :
    GeneralAnisotropicPlaneWave medium omega k :=
  { electric := wave.electric
    magnetic := wave.magnetic
    faraday := wave.faraday
    ampere := wave.ampere }

@[simp]
theorem toPlaneWave_electric
    {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWaveFull medium omega k) :
    wave.toPlaneWave.electric = wave.electric := rfl

@[simp]
theorem toPlaneWave_magnetic
    {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWaveFull medium omega k) :
    wave.toPlaneWave.magnetic = wave.magnetic := rfl

/-- Every homogeneous anisotropic plane wave at nonzero frequency satisfies
all four source-free frequency-domain Maxwell equations. -/
def ofPlaneWave
    {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    GeneralAnisotropicPlaneWaveFull medium omega k :=
  { electric := wave.electric
    magnetic := wave.magnetic
    faraday := wave.faraday
    ampere := wave.ampere
    electric_divergence := wave.electric_displacement_divergence homega
    magnetic_divergence := wave.magnetic_induction_divergence homega }

@[simp]
theorem ofPlaneWave_toPlaneWave
    {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    (ofPlaneWave wave homega).toPlaneWave = wave := by
  cases wave
  rfl

end GeneralAnisotropicPlaneWaveFull

end
end MaxwellBridge
end LeanPolar
