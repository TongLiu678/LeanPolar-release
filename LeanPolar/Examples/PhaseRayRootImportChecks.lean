module

public import LeanPolar

/-!
# Root-import checks for the phase-ray extension

This module intentionally imports the public project root rather than the
new phase-ray module directly.  It is compiled only after the root export has
been emitted to the output-local development overlay, so it detects a missing
root import without creating an import cycle in `LeanPolar.lean`.
-/

@[expose] public section

namespace LeanPolar

namespace Examples.PhaseRayRootImportChecks

open JonesVec

/-- A consumer importing only `LeanPolar` can access the phase-ray equivalence. -/
theorem root_import_exports_phase_ray_equivalence :
    Nonempty (PhaseRay ≃ RankOneCoherency) :=
  ⟨phaseRayEquivRankOneCoherency⟩

/-- The public root also exports the quotient-level round-trip theorem. -/
theorem root_import_exports_phase_ray_round_trip (ray : PhaseRay) :
    phaseRayOfRankOne (phaseRayToRankOneCoherency ray) = ray :=
  phaseRayOfRankOne_phaseRayToRankOneCoherency ray

end Examples.PhaseRayRootImportChecks

end LeanPolar
