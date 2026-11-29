module

public import LeanPolar.Maxwell.SpatialSpecification
import LeanPolar.Maxwell.TransverseJones

/-!
# Spatial Maxwell fields to Jones/Stokes fields

This module makes the field-level bridge explicit.  A spatial Maxwell system
provides a three-component electric field at every point; a fixed oriented
transverse frame and a pointwise ordinary-transversality proof turn those
fields into Jones vectors.  The bridge reuses the existing exact frame
reconstruction theorem, so it does not introduce a second polarization
convention or silently replace anisotropic displacement transversality by
ordinary electric-field transversality.

The `htrans` argument is intentional: in a general anisotropic or
bianisotropic medium Maxwell's equations constrain `k · D` and `k · B`, not
necessarily `k · E`.  A Jones/Stokes field is therefore exposed only when the
ordinary electric transversality required by the chosen frame is supplied.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

namespace SpatialBianisotropicSystem

/-! ## Pointwise Jones and Stokes extraction -/

/- Extract a Jones vector from the electric field at each spatial point. -/
def jonesField
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) :
    Point → JonesVec :=
  fun x => frame.toJones {
    field := system.electric x
    transverse := htrans x
  }

@[simp]
theorem jonesField_apply
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    system.jonesField frame htrans x =
      frame.toJones {
        field := system.electric x
        transverse := htrans x
      } := rfl

/- Reconstruct the full transverse electric phasor at every point. -/
@[simp]
theorem ofJones_jonesField
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    frame.ofJones (system.jonesField frame htrans x) =
      ({
        field := system.electric x
        transverse := htrans x
      } : TransversePhasor n) := by
  exact frame.ofJones_toJones {
    field := system.electric x
    transverse := htrans x
  }

/- The reconstructed Jones field has exactly the original electric field. -/
theorem ofJones_jonesField_field
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    (frame.ofJones (system.jonesField frame htrans x)).field =
      system.electric x := by
  exact congrArg TransversePhasor.field
    (system.ofJones_jonesField frame htrans x)

/- Jones intensity agrees pointwise with the Hermitian electric-phasor
intensity of the spatial Maxwell field. -/
@[simp]
theorem jonesField_intensity
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    (system.jonesField frame htrans x).intensity =
      phasorIntensity (system.electric x) := by
  exact frame.toJones_intensity {
    field := system.electric x
    transverse := htrans x
  }

/- Every pointwise extracted Jones vector has a physically admissible Stokes
state under LeanPolar's fixed coherency convention. -/
theorem jonesField_stokes_physical
    {Point : Type} (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    (JonesVec.toStokes (system.jonesField frame htrans x)).Physical :=
  JonesVec.toStokes_physical (system.jonesField frame htrans x)

end SpatialBianisotropicSystem

end
end MaxwellBridge
end LeanPolar
