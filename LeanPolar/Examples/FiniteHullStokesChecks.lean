module

public import LeanPolar.Examples.ConeAlignedFullStokesCertificateChecks
public import LeanPolar.Verification.FiniteHullConeAdapters
public meta import LeanPolar.Examples.ConeAlignedFullStokesCertificateChecks
public meta import LeanPolar.Verification.FiniteHullConeAdapters

/-!
# Finite-hull checks for the Stokes Lorentz cone

The two existing convention-sensitive circular certificates instantiate the
same finite-hull kernel later used by Mueller covariance certificates.  The
selected vertices are explicit lower-endpoint witnesses from the checked
Stokes boxes; no existential witness is chosen noncomputably.
-/

@[expose] public section

namespace LeanPolar

namespace Examples

open Verification

def circularStokesHull :
    FiniteHullCertificate ConeAlignedFullStokesCertificate :=
  ⟨[rightCircularConeAlignedCertificate,
    leftCircularConeAlignedCertificate]⟩

example :
    FiniteHullCertificateChecker.check
      coneAlignedFullStokesCertificateDecision circularStokesHull = true := by
  native_decide

theorem circularStokesHull_nonempty_and_physical :
    (convexHull ℝ
      (circularStokesHull.vertexSet
        coneAlignedFullStokesCertificatePointSpec)).Nonempty ∧
      convexHull ℝ
        (circularStokesHull.vertexSet
          coneAlignedFullStokesCertificatePointSpec) ⊆
        stokesPhysicalCone := by
  apply FiniteHullCertificateChecker.check_nonempty_and_all_mem_cone
    coneAlignedFullStokesCertificatePointSpec
  native_decide

end Examples

end LeanPolar
