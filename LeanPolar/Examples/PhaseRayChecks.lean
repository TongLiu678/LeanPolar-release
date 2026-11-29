module

public import LeanPolar.Jones.PhaseRay

/-!
# Phase-ray regression checks

These checks exercise the quotient-level API rather than re-proving the
componentwise Jones/coherency identities that it packages.
-/

@[expose] public section

namespace LeanPolar

namespace Examples.PhaseRayChecks

open JonesVec

theorem ray_to_rank_one_round_trip (ray : PhaseRay) :
    phaseRayOfRankOne (phaseRayToRankOneCoherency ray) = ray :=
  phaseRayOfRankOne_phaseRayToRankOneCoherency ray

theorem rank_one_to_ray_round_trip (C : RankOneCoherency) :
    phaseRayToRankOneCoherency (phaseRayOfRankOne C) = C :=
  phaseRayToRankOneCoherency_phaseRayOfRankOne C

theorem quotient_characterizes_pure_coherency
    (phi psi : NonzeroState) :
    phaseRayOf phi = phaseRayOf psi ↔
      phi.1.toCoherency = psi.1.toCoherency :=
  phaseRayOf_eq_iff_toCoherency_eq phi psi

end Examples.PhaseRayChecks

end LeanPolar
