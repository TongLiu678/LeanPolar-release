module

public import LeanPolar.Maxwell.IsotropicMedium
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Homogeneous anisotropic frequency-domain Maxwell modes

This is the first genuinely tensor-valued constitutive layer of the Maxwell
bridge. A medium carries a complex `3 × 3` permittivity tensor and a scalar
magnetic permeability. For a plane-wave phasor with wave vector `k`, the
source-free curl equations are

`k × E = (ω μ) H` and `k × H = -ω (ε E)`.

The file proves the algebraic reduction from the two curl equations to the
electric eigenmode equation

`k × (k × E) = -(ω² μ) (ε E)`.

It also derives the two divergence constraints from the curl equations. This
is intentionally a frequency-domain homogeneous-medium layer: it does not
yet formalize spatially varying tensors, dispersion laws, sources, or a
finite-domain Maxwell PDE. Those are separate refinements rather than
implicit assumptions.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Matrix

noncomputable section

/-- A complex constitutive tensor in Cartesian coordinates. -/
abbrev ConstitutiveTensor := Matrix (Fin 3) (Fin 3) ℂ

/-! ## Medium and plane-wave equations -/

/-- A homogeneous medium with tensor permittivity and nonzero scalar
permeability. Positivity, passivity, and dispersion are intentionally not
bundled here; they are additional physical hypotheses. -/
structure AnisotropicMedium where
  epsilon : ConstitutiveTensor
  mu : ℂ
  mu_ne_zero : mu ≠ 0

namespace AnisotropicMedium

/-- The nonzero magnetic-frequency coefficient used in Faraday's law. -/
def omegaMu (medium : AnisotropicMedium) (omega : ℝ) : ℂ :=
  (omega : ℂ) * medium.mu

theorem omegaMu_ne_zero (medium : AnisotropicMedium) (omega : ℝ)
    (homega : omega ≠ 0) :
    medium.omegaMu omega ≠ 0 := by
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr homega) medium.mu_ne_zero

end AnisotropicMedium

/-- The electric eigenmode equation obtained after eliminating the magnetic
phasor from the two curl equations. -/
def AnisotropicEigenEquation (medium : AnisotropicMedium) (omega : ℝ)
    (k E : ComplexSpatialVector) : Prop :=
  crossProduct k (crossProduct k E) =
    (-((omega : ℂ) ^ 2 * medium.mu)) • (medium.epsilon.mulVec E)

/-- Source-free homogeneous anisotropic plane-wave Maxwell equations in
frequency-domain phasor form. -/
structure AnisotropicPlaneWave (medium : AnisotropicMedium) (omega : ℝ)
    (k : ComplexSpatialVector) where
  electric : ComplexSpatialVector
  magnetic : ComplexSpatialVector
  faraday :
    crossProduct k electric = medium.omegaMu omega • magnetic
  ampere :
    crossProduct k magnetic = (-((omega : ℂ))) • (medium.epsilon.mulVec electric)
  electric_divergence :
    complexBilinearDot k (medium.epsilon.mulVec electric) = 0
  magnetic_divergence :
    complexBilinearDot k (medium.mu • magnetic) = 0

/-! ## The cross-dot identity used for divergence -/

/-- A vector is bilinearly orthogonal to its cross product with any vector. -/
theorem complexBilinearDot_cross_self_right
    (k E : ComplexSpatialVector) :
    complexBilinearDot k (crossProduct k E) = 0 := by
  change k ⬝ᵥ k ⨯₃ E = 0
  exact dot_self_cross k E

/-! ## Eigenmode-to-Maxwell construction -/

/-- Construct both phasors from an electric eigenmode. The proof is the
anisotropic analogue of the isotropic `magneticFromElectric` construction,
but uses the full tensor action `epsilon.mulVec`. -/
noncomputable def anisotropicPlaneWave_of_eigenmode
    (medium : AnisotropicMedium) (omega : ℝ)
    (k E : ComplexSpatialVector)
    (homega : omega ≠ 0)
    (heigen : AnisotropicEigenEquation medium omega k E) :
    AnisotropicPlaneWave medium omega k := by
  let H : ComplexSpatialVector :=
    (1 / medium.omegaMu omega) • crossProduct k E
  have hωμ : medium.omegaMu omega ≠ 0 :=
    medium.omegaMu_ne_zero omega homega
  have hfaraday :
      crossProduct k E = medium.omegaMu omega • H := by
    unfold H
    rw [smul_smul]
    simp [one_div, hωμ]
  have hampere :
      crossProduct k H = (-((omega : ℂ))) • (medium.epsilon.mulVec E) := by
    unfold H
    rw [crossProduct_smul_right, heigen, smul_smul]
    have hω : (omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr homega
    have hμ : medium.mu ≠ 0 := medium.mu_ne_zero
    have hcoeff :
        (1 / medium.omegaMu omega) *
            (-((omega : ℂ) ^ 2 * medium.mu)) = -((omega : ℂ)) := by
      unfold AnisotropicMedium.omegaMu
      field_simp [hω, hμ]
    rw [hcoeff]
  have hediv :
      complexBilinearDot k (medium.epsilon.mulVec E) = 0 := by
    have hcross : complexBilinearDot k (crossProduct k H) = 0 :=
      complexBilinearDot_cross_self_right k H
    rw [hampere, complexBilinearDot_smul_right] at hcross
    have hω : (omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr homega
    exact (mul_eq_zero.mp hcross).resolve_left (neg_ne_zero.mpr hω)
  have hmdiv :
      complexBilinearDot k (medium.mu • H) = 0 := by
    have hcross : complexBilinearDot k (crossProduct k E) = 0 :=
      complexBilinearDot_cross_self_right k E
    rw [hfaraday, complexBilinearDot_smul_right] at hcross
    have hH : complexBilinearDot k H = 0 :=
      (mul_eq_zero.mp hcross).resolve_left hωμ
    rw [complexBilinearDot_smul_right, hH, mul_zero]
  exact {
    electric := E
    magnetic := H
    faraday := hfaraday
    ampere := hampere
    electric_divergence := hediv
    magnetic_divergence := hmdiv }

/-! ## The converse eigenmode reduction -/

/-- The two curl equations imply the electric eigenmode equation whenever the
magnetic-frequency coefficient is nonzero. -/
theorem anisotropicPlaneWave_eigenEquation
    (medium : AnisotropicMedium) (omega : ℝ)
    (k : ComplexSpatialVector) (wave : AnisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    AnisotropicEigenEquation medium omega k wave.electric := by
  have hωμ : medium.omegaMu omega ≠ 0 :=
    medium.omegaMu_ne_zero omega homega
  have h := congrArg (fun X => crossProduct k X) wave.faraday
  rw [crossProduct_smul_right, wave.ampere, smul_smul] at h
  unfold AnisotropicEigenEquation
  have hω : (omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr homega
  have hμ : medium.mu ≠ 0 := medium.mu_ne_zero
  have hcoeff :
      medium.omegaMu omega * (-((omega : ℂ))) =
        -((omega : ℂ) ^ 2 * medium.mu) := by
    unfold AnisotropicMedium.omegaMu
    ring
  rw [h, hcoeff]

/-! ## Jones extraction for transverse electric modes -/

namespace AnisotropicPlaneWave

/-- Regard the electric field of an anisotropic Maxwell wave as a transverse
phasor when a supplied propagation frame certifies `k`-transversality.

The anisotropic Maxwell equations naturally constrain `k · (ε E)`, not
necessarily `k · E`.  Consequently this adapter takes the ordinary
transversality proof explicitly instead of silently strengthening the
constitutive model. -/
def toTransversePhasor
    {medium : AnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : AnisotropicPlaneWave medium omega k)
    {n : PropagationDirection}
    (frame : OrientedTransverseFrame n)
    (helectric : MaxwellTransverse n wave.electric) :
    TransversePhasor n :=
  { field := wave.electric
    transverse := helectric }

/-- Extract Jones coordinates from a transverse anisotropic Maxwell mode. -/
def toJones
    {medium : AnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : AnisotropicPlaneWave medium omega k)
    {n : PropagationDirection}
    (frame : OrientedTransverseFrame n)
    (helectric : MaxwellTransverse n wave.electric) :
    JonesVec :=
  frame.toJones (wave.toTransversePhasor frame helectric)

@[simp]
theorem ofJones_toJones
    {medium : AnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : AnisotropicPlaneWave medium omega k)
    {n : PropagationDirection}
    (frame : OrientedTransverseFrame n)
    (helectric : MaxwellTransverse n wave.electric) :
    frame.ofJones (wave.toJones frame helectric) =
      wave.toTransversePhasor frame helectric := by
  exact frame.ofJones_toJones (wave.toTransversePhasor frame helectric)

@[simp]
theorem toJones_intensity
    {medium : AnisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : AnisotropicPlaneWave medium omega k)
    {n : PropagationDirection}
    (frame : OrientedTransverseFrame n)
    (helectric : MaxwellTransverse n wave.electric) :
    (wave.toJones frame helectric).intensity =
      phasorIntensity wave.electric := by
  exact frame.toJones_intensity (wave.toTransversePhasor frame helectric)

end AnisotropicPlaneWave

end
end MaxwellBridge
end LeanPolar
