module

public import LeanPolar.Maxwell.BianisotropicMedium

/-!
# Four-equation certificate for homogeneous bianisotropic plane waves

`GeneralBianisotropicPlaneWave` stores the two frequency-domain curl
equations for the constitutive law

`D = epsilon E + xi H` and `B = zeta E + mu H`.

This module packages the two divergence equations derived from those curl
equations at nonzero frequency.  It is still a homogeneous frequency-domain
plane-wave result: it does not assert existence of a nonzero eigenmode, a
spatially varying PDE solution, a boundary-value result, or a constitutive
passivity/causality theorem.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

structure GeneralBianisotropicPlaneWaveFull
    (medium : GeneralBianisotropicMedium) (omega : ℝ)
    (k : ComplexSpatialVector) where
  electric : ComplexSpatialVector
  magnetic : ComplexSpatialVector
  faraday :
    crossProduct k electric =
      (omega : ℂ) • magneticInduction medium electric magnetic
  ampere :
    crossProduct k magnetic =
      (-((omega : ℂ))) • electricDisplacement medium electric magnetic
  electric_divergence :
    complexBilinearDot k (electricDisplacement medium electric magnetic) = 0
  magnetic_divergence :
    complexBilinearDot k (magneticInduction medium electric magnetic) = 0

namespace GeneralBianisotropicPlaneWaveFull

/-- Forget the two divergence equations and recover the curl-equation wave. -/
def toPlaneWave
    {medium : GeneralBianisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralBianisotropicPlaneWaveFull medium omega k) :
    GeneralBianisotropicPlaneWave medium omega k :=
  { electric := wave.electric
    magnetic := wave.magnetic
    faraday := wave.faraday
    ampere := wave.ampere }

@[simp]
theorem toPlaneWave_electric
    {medium : GeneralBianisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralBianisotropicPlaneWaveFull medium omega k) :
    wave.toPlaneWave.electric = wave.electric := rfl

@[simp]
theorem toPlaneWave_magnetic
    {medium : GeneralBianisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralBianisotropicPlaneWaveFull medium omega k) :
    wave.toPlaneWave.magnetic = wave.magnetic := rfl

/-- Every homogeneous bianisotropic plane wave at nonzero frequency satisfies
all four source-free frequency-domain Maxwell equations. -/
def ofPlaneWave
    {medium : GeneralBianisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralBianisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    GeneralBianisotropicPlaneWaveFull medium omega k :=
  { electric := wave.electric
    magnetic := wave.magnetic
    faraday := wave.faraday
    ampere := wave.ampere
    electric_divergence := wave.electric_displacement_divergence homega
    magnetic_divergence := wave.magnetic_induction_divergence homega }

@[simp]
theorem ofPlaneWave_toPlaneWave
    {medium : GeneralBianisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralBianisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    (ofPlaneWave wave homega).toPlaneWave = wave := by
  cases wave
  rfl

end GeneralBianisotropicPlaneWaveFull

end
end MaxwellBridge
end LeanPolar
