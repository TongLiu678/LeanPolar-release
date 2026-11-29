module

public import LeanPolar.Jones.PurePoincareSphere

/-!
# Regression checks for normalized pure Jones phase rays

These checks exercise the quotient/sphere interface without adding a new
physical convention or treating the algebraic sphere as a laboratory
handedness statement.
-/

@[expose] public section

namespace LeanPolar

namespace Examples.PurePoincareSphereChecks

open JonesVec

/-- Every algebraic Poincare-sphere point has a unit-intensity Jones factor. -/
theorem sphere_has_unit_jones_factor (p : Stokes.PoincareSphere) :
    ∃ psi : UnitIntensityState, unitStateToPoincareSphere psi = p :=
  exists_unitState_toPoincareSphere_eq p

/-- The chosen inverse is a right inverse of the quotient-to-sphere map. -/
theorem sphere_to_phase_ray_round_trip (p : Stokes.PoincareSphere) :
    unitPhaseRayToPoincareSphere (poincareSphereToUnitPhaseRay p) = p :=
  unitPhaseRayToPoincareSphere_poincareSphereToUnitPhaseRay p

/-- The exposed equivalence packages the same map as a bijection. -/
theorem normalized_phase_ray_map_bijective :
    Function.Bijective unitPhaseRayToPoincareSphere :=
  ⟨unitPhaseRayToPoincareSphere_injective,
    unitPhaseRayToPoincareSphere_surjective⟩

end Examples.PurePoincareSphereChecks

end LeanPolar
