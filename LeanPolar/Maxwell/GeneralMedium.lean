module

public import LeanPolar.Maxwell.AnisotropicMedium
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Homogeneous frequency-domain Maxwell equations for a fully tensor-valued medium

`AnisotropicMedium` already supplies a constructive eigenmode layer for a
tensor permittivity and scalar permeability.  This file removes that scalar
restriction at the equation level: both `epsilon` and `mu` are arbitrary
complex `3 x 3` constitutive tensors.  A plane wave is represented by the two
frequency-domain curl equations, and the two source-free divergence equations
are derived from them rather than stored as extra assumptions.

This is the precise algebraic meaning of a homogeneous anisotropic Maxwell
plane wave used here.  It is not yet a spatially varying PDE, a boundary-value
problem, a dispersive constitutive law, or a numerical solver.  Those require
additional function-space and refinement layers.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Matrix

noncomputable section

/-! ## Fully tensor-valued constitutive data -/

structure GeneralAnisotropicMedium where
  epsilon : ConstitutiveTensor
  mu : ConstitutiveTensor

/-! ## Algebraic frequency-domain Maxwell fields -/

/-- A homogeneous source-free frequency-domain plane wave with arbitrary
complex permittivity and permeability tensors.

The signs match the existing LeanPolar time-harmonic convention.  The
constitutive vectors are `D = epsilon E` and `B = mu H`; no commutation of a
tensor with a cross product is assumed. -/
structure GeneralAnisotropicPlaneWave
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

namespace GeneralAnisotropicPlaneWave

/-! ## Maxwell compatibility and divergence consequences -/

/-- The double-curl compatibility identity obtained directly from Faraday's
law.  It is useful when an explicit inverse of `mu` is unavailable. -/
theorem doubleCurl_electric
    {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWave medium omega k) :
    crossProduct k (crossProduct k wave.electric) =
      (omega : ℂ) • crossProduct k (medium.mu.mulVec wave.magnetic) := by
  have h := congrArg (fun X => crossProduct k X) wave.faraday
  simpa only [crossProduct_smul_right] using h

/- The corresponding magnetic double-curl identity. -/
theorem doubleCurl_magnetic
    {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWave medium omega k) :
    crossProduct k (crossProduct k wave.magnetic) =
      (-((omega : ℂ))) • crossProduct k (medium.epsilon.mulVec wave.electric) := by
  have h := congrArg (fun X => crossProduct k X) wave.ampere
  simpa only [crossProduct_smul_right] using h

/-- The electric displacement divergence equation follows from Ampere's law
for every nonzero angular frequency. -/
theorem electric_displacement_divergence
    {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    complexBilinearDot k (medium.epsilon.mulVec wave.electric) = 0 := by
  have hcross : complexBilinearDot k (crossProduct k wave.magnetic) = 0 :=
    complexBilinearDot_cross_self_right k wave.magnetic
  rw [wave.ampere, complexBilinearDot_smul_right] at hcross
  have hω : (omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr homega
  exact (mul_eq_zero.mp hcross).resolve_left (neg_ne_zero.mpr hω)

/-- The magnetic induction divergence equation follows from Faraday's law for
every nonzero angular frequency. -/
theorem magnetic_induction_divergence
    {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    complexBilinearDot k (medium.mu.mulVec wave.magnetic) = 0 := by
  have hcross : complexBilinearDot k (crossProduct k wave.electric) = 0 :=
    complexBilinearDot_cross_self_right k wave.electric
  rw [wave.faraday, complexBilinearDot_smul_right] at hcross
  have hω : (omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr homega
  exact (mul_eq_zero.mp hcross).resolve_left hω

/-! ## Frame extraction -/

/-- An explicitly supplied ordinary-transversality proof turns a general
anisotropic Maxwell field into the common Jones/phasor interface.  In an
anisotropic medium Maxwell itself constrains `k · (epsilon E)`, not generally
`k · E`, so the distinction is kept in the type of this adapter. -/
def toTransversePhasor
    {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWave medium omega k)
    {n : PropagationDirection}
    (frame : OrientedTransverseFrame n)
    (helectric : MaxwellTransverse n wave.electric) :
    TransversePhasor n :=
  { field := wave.electric
    transverse := helectric }

def toJones
    {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWave medium omega k)
    {n : PropagationDirection}
    (frame : OrientedTransverseFrame n)
    (helectric : MaxwellTransverse n wave.electric) :
    JonesVec :=
  frame.toJones (wave.toTransversePhasor frame helectric)

@[simp]
theorem ofJones_toJones
    {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWave medium omega k)
    {n : PropagationDirection}
    (frame : OrientedTransverseFrame n)
    (helectric : MaxwellTransverse n wave.electric) :
    frame.ofJones (wave.toJones frame helectric) =
      wave.toTransversePhasor frame helectric := by
  exact frame.ofJones_toJones (wave.toTransversePhasor frame helectric)

@[simp]
theorem toJones_intensity
    {medium : GeneralAnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralAnisotropicPlaneWave medium omega k)
    {n : PropagationDirection}
    (frame : OrientedTransverseFrame n)
    (helectric : MaxwellTransverse n wave.electric) :
    (wave.toJones frame helectric).intensity =
      phasorIntensity wave.electric := by
  exact frame.toJones_intensity (wave.toTransversePhasor frame helectric)

end GeneralAnisotropicPlaneWave

end
end MaxwellBridge
end LeanPolar
