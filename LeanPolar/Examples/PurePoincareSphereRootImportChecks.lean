module

public import LeanPolar

/-!
# Root-import checks for normalized pure Jones phase rays

This file intentionally imports the public root only. It is compiled after
the root module into an output-local overlay, preventing an import cycle while
testing the actual public export surface.
-/

@[expose] public section

namespace LeanPolar

namespace Examples.PurePoincareSphereRootImportChecks

open JonesVec

/-- A consumer importing only `LeanPolar` can access the normalized quotient
and the algebraic Poincare sphere equivalence. -/
theorem root_import_exports_pure_poincare_equivalence :
    Nonempty (UnitPhaseRay ≃ Stokes.PoincareSphere) :=
  ⟨unitPhaseRayEquivPoincareSphere⟩

/-- The public root also exposes the factorization-backed sphere round trip. -/
theorem root_import_exports_pure_poincare_round_trip (p : Stokes.PoincareSphere) :
    unitPhaseRayToPoincareSphere (poincareSphereToUnitPhaseRay p) = p :=
  unitPhaseRayToPoincareSphere_poincareSphereToUnitPhaseRay p

end Examples.PurePoincareSphereRootImportChecks

end LeanPolar
