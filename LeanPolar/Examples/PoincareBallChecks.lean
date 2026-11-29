module

public import LeanPolar.Stokes.PoincareBall
import Mathlib.Tactic.NormNum

/-!
# Named Poincare-ball regression theorems

These checks keep both the set-level equivalence and its boundary/interior
classification visible to theorem-inventory and trust-audit tooling.
-/

@[expose] public section

namespace LeanPolar

namespace Stokes

/-- Unit-intensity horizontal polarization as a normalized physical state. -/
def normalizedHorizontal : NormalizedPhysicalStokes :=
  ⟨horizontal, by norm_num [horizontal, Physical]⟩

/-- Unit-intensity unpolarized light as a normalized physical state. -/
def normalizedUnpolarized : NormalizedPhysicalStokes :=
  ⟨unpolarized, by norm_num [unpolarized, Physical]⟩

theorem normalizedHorizontal_maps_to_boundary :
    (NormalizedPhysicalStokes.toPoincareClosedBall normalizedHorizontal).1.OnSphere := by
  norm_num [normalizedHorizontal, NormalizedPhysicalStokes.toPoincareClosedBall,
    PoincareCoordinates.OnSphere, PoincareCoordinates.normSq, horizontal]

theorem normalizedHorizontal_is_fullyPolarized :
    normalizedHorizontal.1.FullyPolarized := by
  exact (NormalizedPhysicalStokes.fullyPolarized_iff_onSphere
    normalizedHorizontal).2 normalizedHorizontal_maps_to_boundary

theorem normalizedUnpolarized_maps_to_interior :
    (NormalizedPhysicalStokes.toPoincareClosedBall normalizedUnpolarized).1.InInterior := by
  norm_num [normalizedUnpolarized, NormalizedPhysicalStokes.toPoincareClosedBall,
    PoincareCoordinates.InInterior, PoincareCoordinates.normSq, unpolarized]

theorem normalizedUnpolarized_is_not_fullyPolarized :
    ¬normalizedUnpolarized.1.FullyPolarized := by
  exact (NormalizedPhysicalStokes.not_fullyPolarized_iff_inInterior
    normalizedUnpolarized).2 normalizedUnpolarized_maps_to_interior

theorem normalizedHorizontal_roundTrip :
    NormalizedPhysicalStokes.equivPoincareClosedBall.symm
      (NormalizedPhysicalStokes.equivPoincareClosedBall normalizedHorizontal) =
        normalizedHorizontal := by
  simp

theorem normalizedUnpolarized_roundTrip :
    NormalizedPhysicalStokes.equivPoincareClosedBall
      (NormalizedPhysicalStokes.equivPoincareClosedBall.symm
        (NormalizedPhysicalStokes.equivPoincareClosedBall normalizedUnpolarized)) =
      NormalizedPhysicalStokes.equivPoincareClosedBall normalizedUnpolarized := by
  simp

end Stokes

end LeanPolar
