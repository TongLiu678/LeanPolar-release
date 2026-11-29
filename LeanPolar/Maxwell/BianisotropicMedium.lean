module

public import LeanPolar.Maxwell.GeneralMedium
import Mathlib.Tactic.Ring

/-!
# Homogeneous frequency-domain Maxwell equations with magnetoelectric coupling

This layer extends the fully tensor-valued homogeneous Maxwell algebra to a
general local linear bianisotropic constitutive law.  The constitutive fields
are

`D = epsilon E + xi H` and `B = zeta E + mu H`.

The development is intentionally honest about scope: it is a homogeneous
frequency-domain plane-wave layer.  It does not yet formalize spatially
varying coefficients, dispersion, sources, boundary-value problems, or a
finite-element refinement.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Matrix

noncomputable section

structure GeneralBianisotropicMedium where
  epsilon : ConstitutiveTensor
  mu : ConstitutiveTensor
  xi : ConstitutiveTensor
  zeta : ConstitutiveTensor

def electricDisplacement (medium : GeneralBianisotropicMedium)
    (electric magnetic : ComplexSpatialVector) : ComplexSpatialVector :=
  medium.epsilon.mulVec electric + medium.xi.mulVec magnetic

def magneticInduction (medium : GeneralBianisotropicMedium)
    (electric magnetic : ComplexSpatialVector) : ComplexSpatialVector :=
  medium.zeta.mulVec electric + medium.mu.mulVec magnetic

structure GeneralBianisotropicPlaneWave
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

namespace GeneralBianisotropicPlaneWave

theorem electric_displacement_divergence
    {medium : GeneralBianisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralBianisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    complexBilinearDot k
        (electricDisplacement medium wave.electric wave.magnetic) = 0 := by
  have hcross : complexBilinearDot k (crossProduct k wave.magnetic) = 0 :=
    complexBilinearDot_cross_self_right k wave.magnetic
  rw [wave.ampere, complexBilinearDot_smul_right] at hcross
  have hω : (omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr homega
  exact (mul_eq_zero.mp hcross).resolve_left (neg_ne_zero.mpr hω)

theorem magnetic_induction_divergence
    {medium : GeneralBianisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralBianisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    complexBilinearDot k
        (magneticInduction medium wave.electric wave.magnetic) = 0 := by
  have hcross : complexBilinearDot k (crossProduct k wave.electric) = 0 :=
    complexBilinearDot_cross_self_right k wave.electric
  rw [wave.faraday, complexBilinearDot_smul_right] at hcross
  have hω : (omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr homega
  exact (mul_eq_zero.mp hcross).resolve_left hω

theorem doubleCurl_electric
    {medium : GeneralBianisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralBianisotropicPlaneWave medium omega k) :
    crossProduct k (crossProduct k wave.electric) =
      (omega : ℂ) • crossProduct k
        (magneticInduction medium wave.electric wave.magnetic) := by
  have h := congrArg (fun X => crossProduct k X) wave.faraday
  simpa only [crossProduct_smul_right] using h

theorem doubleCurl_magnetic
    {medium : GeneralBianisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralBianisotropicPlaneWave medium omega k) :
    crossProduct k (crossProduct k wave.magnetic) =
      (-((omega : ℂ))) • crossProduct k
        (electricDisplacement medium wave.electric wave.magnetic) := by
  have h := congrArg (fun X => crossProduct k X) wave.ampere
  simpa only [crossProduct_smul_right] using h

def toTransversePhasor
    {medium : GeneralBianisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralBianisotropicPlaneWave medium omega k)
    {n : PropagationDirection}
    (frame : OrientedTransverseFrame n)
    (helectric : MaxwellTransverse n wave.electric) :
    TransversePhasor n :=
  { field := wave.electric
    transverse := helectric }

def toJones
    {medium : GeneralBianisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralBianisotropicPlaneWave medium omega k)
    {n : PropagationDirection}
    (frame : OrientedTransverseFrame n)
    (helectric : MaxwellTransverse n wave.electric) :
    JonesVec :=
  frame.toJones (wave.toTransversePhasor frame helectric)

@[simp]
theorem ofJones_toJones
    {medium : GeneralBianisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralBianisotropicPlaneWave medium omega k)
    {n : PropagationDirection}
    (frame : OrientedTransverseFrame n)
    (helectric : MaxwellTransverse n wave.electric) :
    frame.ofJones (wave.toJones frame helectric) =
      wave.toTransversePhasor frame helectric := by
  exact frame.ofJones_toJones (wave.toTransversePhasor frame helectric)

end GeneralBianisotropicPlaneWave

end
end MaxwellBridge
end LeanPolar
