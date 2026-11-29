module

public import LeanPolar.Maxwell.SpatialDeviceRealization

/-! Regression examples for the pointwise spatial Jones device bridge. -/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

example {Point : Type} (theta : Point → ℝ) (x : Point) :
    (spatialLinearProjectorDevice theta).muellerField x |>.CovarianceAdmissible := by
  exact (spatialLinearProjectorDevice theta).muellerField_covarianceAdmissible x

example {Point : Type} (device : SpatialJonesDevice Point)
    (stokes : Point → Stokes)
    (hphysical : ∀ x, (stokes x).Physical) (x : Point) :
    (device.actStokesField stokes x).Physical := by
  exact device.actStokesField_physical stokes hphysical x

example {Point : Type} (device : SpatialJonesDevice Point)
    (stokes : Point → Stokes)
    (hphysical : ∀ x, (stokes x).Physical) (x : Point) :
    (device.actStokesField stokes x).s0 ≤ (stokes x).s0 := by
  exact device.actStokesField_s0_le stokes hphysical x

example {Point : Type} (device : SpatialJonesDevice Point)
    (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    (device.actStokesField
      (system.stokesField frame htrans) x).Physical := by
  exact device.actStokesField_on_spatialSystem_physical
    system frame htrans x

example {Point : Type} (device : SpatialJonesDevice Point)
    (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    (device.actStokesField
      (system.stokesField frame htrans) x).s0 ≤
      phasorIntensity (system.electric x) := by
  exact device.actStokesField_on_spatialSystem_s0_le
    system frame htrans x

end
end Examples
end LeanPolar
