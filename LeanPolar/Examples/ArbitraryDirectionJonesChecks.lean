module

public import LeanPolar.Maxwell.TransverseJones

/-!
# Arbitrary-direction Jones geometry regression checks

These examples specify the exact two-way equivalence between a Jones vector and
a complex electric phasor transverse to an oriented propagation frame.  The
Maxwell complex-bilinear constraint and Hermitian intensity pairing remain
separate definitions.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Matrix
open OrientedTransverseFrame

/-- Every unit propagation direction has at least one oriented transverse
frame, without selecting a global continuous frame. -/
theorem orientedTransverseFrame_exists_regression (n : PropagationDirection) :
    Nonempty (OrientedTransverseFrame n) :=
  exists_orientedTransverseFrame n

/-- The three oriented frame axes reconstruct every complex spatial vector. -/
theorem reconstructInFrame_regression
    (n : PropagationDirection) (frame : OrientedTransverseFrame n)
    (E : ComplexSpatialVector) :
    reconstructInFrame frame.e1 frame.e2 n.unit E = E :=
  frame.reconstructInFrame_eq E

/-- Jones extraction after frame reconstruction is exactly the identity. -/
theorem toJones_ofJones_regression
    (n : PropagationDirection) (frame : OrientedTransverseFrame n)
    (ψ : JonesVec) :
    frame.toJones (frame.ofJones ψ) = ψ :=
  frame.toJones_ofJones ψ

/-- Frame reconstruction after Jones extraction is exactly the identity on
Maxwell-transverse phasors. -/
theorem ofJones_toJones_regression
    (n : PropagationDirection) (frame : OrientedTransverseFrame n)
    (E : TransversePhasor n) :
    frame.ofJones (frame.toJones E) = E :=
  frame.ofJones_toJones E

/-- The fixed positive-x y/z frame extracts the supplied Jones coordinates. -/
theorem positiveXFrame_coordinates_regression (ψ : JonesVec) :
    positiveXFrame.toJones (positiveXPhasor ψ) = ψ :=
  positiveXFrame_toJones_positiveXPhasor ψ

/-- The fixed positive-x harmonic phasor retains its amplitude/phase Jones
coordinates. -/
theorem harmonicWaveXPhasor_coordinates_regression (E₀ φ : Fin 2 → ℝ) :
    positiveXFrame.toJones (harmonicWaveXPhasor E₀ φ) =
      JonesVec.ofAmplitudePhase E₀ φ :=
  positiveXFrame_toJones_harmonicWaveXPhasor E₀ φ

/-- The Physlib positive-x transverse electric field uses the same frame Jones
coordinates. -/
theorem harmonicWaveX_frame_field_regression
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (hk : k ≠ 0)
    (E₀ φ : Fin 2 → ℝ) (t : Time) (x : Space 3) (i : Fin 2) :
    Electromagnetism.ElectromagneticPotential.electricField 𝓕.c
      (Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ)
      t x i.succ =
      Complex.re
        (carrier 𝓕 k t x *
          positiveXFrame.toJones (harmonicWaveXPhasor E₀ φ) i) :=
  harmonicWaveX_transverse_eq_re_carrier_mul_frameJones
    𝓕 k hk E₀ φ t x i

/-- Hermitian electric-phasor intensity is nonnegative.  This is not a
Poynting power or power-flux statement. -/
theorem phasorIntensity_nonnegative_regression (E : ComplexSpatialVector) :
    0 ≤ phasorIntensity E :=
  phasorIntensity_nonneg E

/-- Reconstructing a Jones vector in any chosen oriented transverse frame
preserves Hermitian electric-phasor intensity. -/
theorem ofJones_intensity_regression
    (n : PropagationDirection) (frame : OrientedTransverseFrame n)
    (ψ : JonesVec) :
    phasorIntensity (frame.ofJones ψ).field = ψ.intensity :=
  frame.phasorIntensity_ofJones ψ

/-- Extracting Jones coordinates from any transverse electric phasor preserves
the same Hermitian intensity in the reverse direction. -/
theorem toJones_intensity_regression
    (n : PropagationDirection) (frame : OrientedTransverseFrame n)
    (E : TransversePhasor n) :
    (frame.toJones E).intensity = phasorIntensity E.field :=
  frame.toJones_intensity E

/-- The coordinate-level and Physlib propagation-direction adapters roundtrip. -/
theorem propagationDirection_physlib_roundtrip_regression
    (n : PropagationDirection) :
    PropagationDirection.ofPhyslib n.toPhyslib = n :=
  PropagationDirection.ofPhyslib_toPhyslib n

/-- The Physlib and coordinate-level propagation-direction adapters roundtrip. -/
theorem physlibDirection_propagation_roundtrip_regression
    (direction : Space.Direction 3) :
    (PropagationDirection.ofPhyslib direction).toPhyslib = direction :=
  PropagationDirection.toPhyslib_ofPhyslib direction

/-- Changing Jones coordinates between two oriented frames for one direction
reconstructs the same transverse electric phasor. -/
theorem changeCoordinates_same_phasor_regression
    (n : PropagationDirection)
    (source target : OrientedTransverseFrame n) (ψ : JonesVec) :
    target.ofJones (changeCoordinates source target ψ) =
      source.ofJones ψ :=
  ofJones_changeCoordinates source target ψ

/-- Frame-coordinate changes are invertible for each fixed propagation
direction. -/
theorem changeCoordinates_roundtrip_regression
    (n : PropagationDirection)
    (source target : OrientedTransverseFrame n) (ψ : JonesVec) :
    changeCoordinates target source
        (changeCoordinates source target ψ) = ψ :=
  changeCoordinates_symm source target ψ

/-- Hermitian Jones intensity is independent of which oriented transverse
frame is used for the same propagation direction. -/
theorem changeCoordinates_intensity_regression
    (n : PropagationDirection)
    (source target : OrientedTransverseFrame n) (ψ : JonesVec) :
    (changeCoordinates source target ψ).intensity = ψ.intensity :=
  changeCoordinates_intensity source target ψ

end MaxwellBridge
end LeanPolar
