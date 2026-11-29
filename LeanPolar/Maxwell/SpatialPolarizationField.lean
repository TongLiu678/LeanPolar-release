module

public import LeanPolar.Maxwell.SpatialJones

/-!
# Spatial coherency and Stokes fields

The spatial Maxwell/Jones bridge extracts a Jones phasor pointwise.  This
module packages the two downstream fields used by measurement and certificate
clients: the pointwise coherency field and its Stokes field.  The theorems
below make the physicality and intensity interfaces explicit without adding a
second polarization convention.

This remains a semantic field-level bridge.  It does not provide existence or
regularity of a Maxwell solution for arbitrary material coefficients.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

open scoped ComplexOrder

namespace SpatialBianisotropicSystem

/-! ## Downstream polarization fields -/

/-- The coherency field extracted from a spatial Maxwell electric field. -/
noncomputable def coherencyField
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) :
    Point → Coherency :=
  fun x => (system.jonesField frame htrans x).toCoherency

/-- The Stokes field extracted from a spatial Maxwell electric field. -/
noncomputable def stokesField
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) :
    Point → Stokes :=
  fun x => JonesVec.toStokes (system.jonesField frame htrans x)

theorem coherencyField_isHermitian
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    (system.coherencyField frame htrans x).IsHermitian := by
  exact JonesVec.toCoherency_isHermitian (system.jonesField frame htrans x)

theorem coherencyField_posSemidef
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    (system.coherencyField frame htrans x).PosSemidef := by
  exact JonesVec.toCoherency_posSemidef (system.jonesField frame htrans x)

theorem stokesField_physical
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    (system.stokesField frame htrans x).Physical := by
  exact JonesVec.toStokes_physical (system.jonesField frame htrans x)

/-- Converting the spatial Stokes field back to coherency recovers the
pointwise Jones coherency field exactly. -/
theorem stokesField_toCoherency
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    (system.stokesField frame htrans x).toCoherency =
      system.coherencyField frame htrans x := by
  unfold stokesField coherencyField
  exact Coherency.toCoherency_toStokes
    (system.jonesField frame htrans x).toCoherency
    (JonesVec.toCoherency_isHermitian _)

/-- The total-intensity Stokes coordinate agrees with the local Jones and
Maxwell phasor intensities. -/
theorem stokesField_s0_eq_phasorIntensity
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    (system.stokesField frame htrans x).s0 =
      phasorIntensity (system.electric x) := by
  calc
    (system.stokesField frame htrans x).s0 =
        (system.jonesField frame htrans x).intensity :=
      JonesVec.toStokes_s0_eq_intensity _
    _ = phasorIntensity (system.electric x) :=
      system.jonesField_intensity frame htrans x

end SpatialBianisotropicSystem

end
end MaxwellBridge
end LeanPolar
