module

public import LeanPolar.Maxwell.ObliqueInterfaceCertificate
public import LeanPolar.Examples.ObliqueIncidenceChecks

/-! Exact regression checks for the oblique-interface-to-certificate bridge. -/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge.ObliqueInterface
open LeanPolar.Verification

example :
    jonesFiniteHullCertificateCheck
      (obliqueInterfaceJonesHull sampleData) = true := by
  exact obliqueInterfaceJonesHull_check sampleData

example :
    (obliqueInterfaceEnsembleMueller sampleData).CovarianceAdmissible := by
  exact obliqueInterfaceEnsembleMueller_covarianceAdmissible sampleData

example :
    (convexHull ℝ
        ((obliqueInterfaceJonesHull sampleData).vertexSet
          LeanPolar.Verification.jonesVertexPointSpec)).Nonempty := by
  exact (obliqueInterfaceJonesHull_nonempty_and_covariance sampleData).1

example :
    convexHull ℝ
          ((obliqueInterfaceJonesHull sampleData).vertexSet
            LeanPolar.Verification.jonesVertexPointSpec) ⊆
        muellerCovarianceAdmissibleCone := by
  exact (obliqueInterfaceJonesHull_nonempty_and_covariance sampleData).2

end Examples
end LeanPolar
