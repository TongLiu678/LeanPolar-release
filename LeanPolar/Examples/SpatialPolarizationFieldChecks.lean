module

public import LeanPolar.Maxwell.SpatialPolarizationField

/-! Regression examples for spatial coherency and Stokes fields. -/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

example (system : SpatialBianisotropicSystem PUnit)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : PUnit) :
    (system.stokesField frame htrans x).Physical := by
  exact system.stokesField_physical frame htrans x

example (system : SpatialBianisotropicSystem PUnit)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : PUnit) :
    (system.stokesField frame htrans x).toCoherency =
      system.coherencyField frame htrans x := by
  exact system.stokesField_toCoherency frame htrans x

example (system : SpatialBianisotropicSystem PUnit)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : PUnit) :
    (system.stokesField frame htrans x).s0 =
      phasorIntensity (system.electric x) := by
  exact system.stokesField_s0_eq_phasorIntensity frame htrans x

end
end Examples
end LeanPolar

